-- Prove2me | solution 1 for KunenZF.ulam_stationary_split_succ
-- status  : ACCEPTED   (prove)
-- author  : @teargosling
-- created : 2026-11-27T09:04:53.524056+00:00
-- url     : https://prove2.me/submissions/c55c429e-29d1-4709-ad39-9a69378ea4bb

import Mathlib.ModelTheory.Semantics
import Definitions.hex_6d.hex_3c.Def_CH_SetTheoryLanguage
import Definitions.hex_4d.hex_bb.Def_CH_ZFC
import Definitions.hex_af.hex_5a.Def_KunenZF_stationary

universe u

open FirstOrder FirstOrder.Language ContinuumHypothesis ContinuumHypothesis.SFormula
open KunenZF

namespace KunenZFUlamProof

/-! ### Part 1: Generic `freeVarFinset`, `Safe`, and realization helpers -/

private lemma realize_congr_freeVar {L : FirstOrder.Language} {M : Type u} [L.Structure M]
    {α : Type*} [DecidableEq α] {φ : L.Formula α} {v₁ v₂ : α → M}
    (h : ∀ a ∈ φ.freeVarFinset, v₁ a = v₂ a) :
    φ.Realize v₁ ↔ φ.Realize v₂ := by
  have h1 := BoundedFormula.realize_restrictFreeVar (φ := φ) (f := id)
    (v := fun a : φ.freeVarFinset => v₁ a.1) (xs := default) v₁ (fun _ => rfl)
  have h2 := BoundedFormula.realize_restrictFreeVar (φ := φ) (f := id)
    (v := fun a : φ.freeVarFinset => v₁ a.1) (xs := default) v₂ (fun a => h a.1 a.2)
  exact h1.symm.trans h2

private lemma varFinsetLeft_relabel_sumMap_id {L : FirstOrder.Language} {α : Type*}
    [DecidableEq α] {m n : ℕ} (f : Fin m → Fin n) (t : L.Term (α ⊕ Fin m)) :
    (t.relabel (Sum.map id f)).varFinsetLeft = t.varFinsetLeft := by
  induction t with
  | var x => cases x <;> simp [Term.relabel, Term.varFinsetLeft]
  | func g ts ih =>
    simp only [Term.relabel, Term.varFinsetLeft]
    exact Finset.biUnion_congr rfl fun i _ => ih i

private lemma freeVarFinset_castLE {L : FirstOrder.Language} {α : Type*} [DecidableEq α]
    {m n : ℕ} (h : m ≤ n) (φ : L.BoundedFormula α m) :
    (φ.castLE h).freeVarFinset = φ.freeVarFinset := by
  induction φ generalizing n with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp [BoundedFormula.castLE, BoundedFormula.freeVarFinset, varFinsetLeft_relabel_sumMap_id]
  | rel R ts =>
    simp only [BoundedFormula.castLE, BoundedFormula.freeVarFinset, Function.comp_apply]
    exact Finset.biUnion_congr rfl fun i _ => varFinsetLeft_relabel_sumMap_id _ (ts i)
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp [BoundedFormula.castLE, BoundedFormula.freeVarFinset, ih₁ h, ih₂ h]
  | all φ ih =>
    simp [BoundedFormula.castLE, BoundedFormula.freeVarFinset, ih (Nat.succ_le_succ h)]

private lemma mem_varFinsetLeft_relabelAux {L : FirstOrder.Language} {α β : Type*}
    [DecidableEq α] [DecidableEq β] {k l : ℕ} (g : α → β ⊕ Fin k) (t : L.Term (α ⊕ Fin l))
    {v : β} (hv : v ∈ (t.relabel (BoundedFormula.relabelAux g l)).varFinsetLeft) :
    ∃ a ∈ t.varFinsetLeft, g a = Sum.inl v := by
  induction t with
  | var x =>
    cases x with
    | inl a =>
      simp only [Term.relabel, BoundedFormula.relabelAux, Function.comp_apply, Sum.map_inl] at hv
      cases hga : g a with
      | inl b =>
        rw [hga] at hv
        simp only [Equiv.sumAssoc_apply_inl_inl, Sum.map_inl, id_eq, Term.varFinsetLeft,
          Finset.mem_singleton] at hv
        exact ⟨a, by simp [Term.varFinsetLeft], by rw [hga, hv]⟩
      | inr i =>
        rw [hga] at hv
        simp [Term.varFinsetLeft] at hv
    | inr j =>
      simp [Term.relabel, BoundedFormula.relabelAux, Term.varFinsetLeft] at hv
  | func f ts ih =>
    simp only [Term.relabel, Term.varFinsetLeft, Finset.mem_biUnion, Finset.mem_univ,
      true_and] at hv ⊢
    obtain ⟨i, hi⟩ := hv
    obtain ⟨a, ha, hga⟩ := ih i hi
    exact ⟨a, ⟨i, ha⟩, hga⟩

private lemma mem_freeVarFinset_relabel {L : FirstOrder.Language} {α β : Type*}
    [DecidableEq α] [DecidableEq β] {k n : ℕ} (g : α → β ⊕ Fin k) (φ : L.BoundedFormula α n)
    {v : β} (hv : v ∈ (φ.relabel g).freeVarFinset) :
    ∃ a ∈ φ.freeVarFinset, g a = Sum.inl v := by
  induction φ with
  | falsum => simp [BoundedFormula.relabel, BoundedFormula.mapTermRel] at hv
  | equal t₁ t₂ =>
    simp only [BoundedFormula.relabel, BoundedFormula.mapTermRel, BoundedFormula.freeVarFinset,
      Finset.mem_union] at hv ⊢
    rcases hv with h₁ | h₂
    · obtain ⟨a, ha, hga⟩ := mem_varFinsetLeft_relabelAux g t₁ h₁
      exact ⟨a, Or.inl ha, hga⟩
    · obtain ⟨a, ha, hga⟩ := mem_varFinsetLeft_relabelAux g t₂ h₂
      exact ⟨a, Or.inr ha, hga⟩
  | rel R ts =>
    simp only [BoundedFormula.relabel, BoundedFormula.mapTermRel, BoundedFormula.freeVarFinset,
      Finset.mem_biUnion, Finset.mem_univ, true_and] at hv ⊢
    obtain ⟨i, hi⟩ := hv
    obtain ⟨a, ha, hga⟩ := mem_varFinsetLeft_relabelAux g (ts i) hi
    exact ⟨a, ⟨i, ha⟩, hga⟩
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp only [BoundedFormula.relabel, BoundedFormula.mapTermRel, BoundedFormula.freeVarFinset,
      Finset.mem_union] at hv ⊢
    rcases hv with h₁ | h₂
    · obtain ⟨a, ha, hga⟩ := ih₁ h₁
      exact ⟨a, Or.inl ha, hga⟩
    · obtain ⟨a, ha, hga⟩ := ih₂ h₂
      exact ⟨a, Or.inr ha, hga⟩
  | all φ ih =>
    simp only [BoundedFormula.relabel, BoundedFormula.mapTermRel, BoundedFormula.freeVarFinset,
      freeVarFinset_castLE] at hv ⊢
    exact ih hv

private lemma freeVarFinset_alls {L : FirstOrder.Language} {α : Type*} [DecidableEq α]
    {n : ℕ} (φ : L.BoundedFormula α n) : φ.alls.freeVarFinset = φ.freeVarFinset := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih φ.all

private lemma freeVarFinset_exs {L : FirstOrder.Language} {α : Type*} [DecidableEq α]
    {n : ℕ} (φ : L.BoundedFormula α n) : φ.exs.freeVarFinset = φ.freeVarFinset := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (BoundedFormula.exs (∼(∀' ∼φ))).freeVarFinset = φ.freeVarFinset
    rw [ih]
    simp

private lemma mem_freeVarFinset_iAlls {L : FirstOrder.Language} {α β : Type*}
    [DecidableEq α] [DecidableEq β] [Finite β] (φ : L.Formula (α ⊕ β))
    {v : α} (hv : v ∈ (Formula.iAlls β φ).freeVarFinset) :
    Sum.inl v ∈ φ.freeVarFinset := by
  simp only [Formula.iAlls, freeVarFinset_alls] at hv
  obtain ⟨a, ha, hga⟩ := mem_freeVarFinset_relabel _ φ hv
  cases a with
  | inl x =>
    simp only [Sum.map_inl, id_eq, Sum.inl.injEq] at hga
    rwa [hga] at ha
  | inr y => simp at hga

private lemma mem_freeVarFinset_iExs {L : FirstOrder.Language} {α β : Type*}
    [DecidableEq α] [DecidableEq β] [Finite β] (φ : L.Formula (α ⊕ β))
    {v : α} (hv : v ∈ (Formula.iExs β φ).freeVarFinset) :
    Sum.inl v ∈ φ.freeVarFinset := by
  simp only [Formula.iExs, freeVarFinset_exs] at hv
  obtain ⟨a, ha, hga⟩ := mem_freeVarFinset_relabel _ φ hv
  cases a with
  | inl x =>
    simp only [Sum.map_inl, id_eq, Sum.inl.injEq] at hga
    rwa [hga] at ha
  | inr y => simp at hga

private lemma mem_freeVarFinset_formula_relabel {L : FirstOrder.Language} {α β : Type*}
    [DecidableEq α] [DecidableEq β] (g : α → β) (φ : L.Formula α)
    {v : β} (hv : v ∈ (Formula.relabel g φ).freeVarFinset) :
    ∃ a ∈ φ.freeVarFinset, g a = v := by
  obtain ⟨a, ha, hga⟩ := mem_freeVarFinset_relabel (Sum.inl ∘ g) φ hv
  exact ⟨a, ha, Sum.inl.inj hga⟩

private lemma mem_freeVarFinset_all {x : ℕ} {φ : SFormula} {v : ℕ}
    (hv : v ∈ (all x φ).freeVarFinset) : v ∈ φ.freeVarFinset ∧ v ≠ x := by
  have h1 := mem_freeVarFinset_iAlls _ hv
  obtain ⟨a, ha, hga⟩ := mem_freeVarFinset_formula_relabel _ φ h1
  by_cases hax : a = x
  · simp [hax] at hga
  · simp only [hax, ↓reduceIte, Sum.inl.injEq] at hga
    subst hga
    exact ⟨ha, hax⟩

private lemma mem_freeVarFinset_ex {x : ℕ} {φ : SFormula} {v : ℕ}
    (hv : v ∈ (ex x φ).freeVarFinset) : v ∈ φ.freeVarFinset ∧ v ≠ x := by
  have h1 := mem_freeVarFinset_iExs _ hv
  obtain ⟨a, ha, hga⟩ := mem_freeVarFinset_formula_relabel _ φ h1
  by_cases hax : a = x
  · simp [hax] at hga
  · simp only [hax, ↓reduceIte, Sum.inl.injEq] at hga
    subst hga
    exact ⟨ha, hax⟩

private lemma mem_freeVarFinset_mem {x y v : ℕ} (hv : v ∈ (mem x y).freeVarFinset) :
    v = x ∨ v = y := by
  simp only [mem, Relations.formula₂, Relations.formula, Relations.boundedFormula,
    BoundedFormula.freeVarFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hv
  obtain ⟨⟨i, hi⟩, hmem⟩ := hv
  match i with
  | 0 => simp [Term.relabel, Term.varFinsetLeft] at hmem; exact Or.inl hmem
  | 1 => simp [Term.relabel, Term.varFinsetLeft] at hmem; exact Or.inr hmem
  | _ + 2 => omega

private lemma mem_freeVarFinset_eq {x y v : ℕ} (hv : v ∈ (eq x y).freeVarFinset) :
    v = x ∨ v = y := by
  simp only [eq, Term.equal, Term.bdEqual, Term.relabel, BoundedFormula.freeVarFinset,
    Finset.mem_union, Term.varFinsetLeft, Finset.mem_singleton] at hv
  exact hv

private lemma mem_freeVarFinset_not {L : FirstOrder.Language} {α : Type*} [DecidableEq α]
    {n : ℕ} {φ : L.BoundedFormula α n} {v : α} (hv : v ∈ (∼φ).freeVarFinset) :
    v ∈ φ.freeVarFinset := by
  simpa [BoundedFormula.not] using hv

private lemma mem_freeVarFinset_inf {L : FirstOrder.Language} {α : Type*} [DecidableEq α]
    {n : ℕ} {φ ψ : L.BoundedFormula α n} {v : α} (hv : v ∈ (φ ⊓ ψ).freeVarFinset) :
    v ∈ φ.freeVarFinset ∨ v ∈ ψ.freeVarFinset := by
  change v ∈ (φ.imp ψ.not).not.freeVarFinset at hv
  simpa [BoundedFormula.not] using hv

private lemma mem_freeVarFinset_sup {L : FirstOrder.Language} {α : Type*} [DecidableEq α]
    {n : ℕ} {φ ψ : L.BoundedFormula α n} {v : α} (hv : v ∈ (φ ⊔ ψ).freeVarFinset) :
    v ∈ φ.freeVarFinset ∨ v ∈ ψ.freeVarFinset := by
  change v ∈ (φ.not.imp ψ).freeVarFinset at hv
  simpa [BoundedFormula.not] using hv

private lemma mem_freeVarFinset_imp {L : FirstOrder.Language} {α : Type*} [DecidableEq α]
    {n : ℕ} {φ ψ : L.BoundedFormula α n} {v : α} (hv : v ∈ (φ ⟹ ψ).freeVarFinset) :
    v ∈ φ.freeVarFinset ∨ v ∈ ψ.freeVarFinset := by
  simpa [BoundedFormula.freeVarFinset] using hv

private lemma mem_freeVarFinset_iff {L : FirstOrder.Language} {α : Type*} [DecidableEq α]
    {n : ℕ} {φ ψ : L.BoundedFormula α n} {v : α} (hv : v ∈ (φ ⇔ ψ).freeVarFinset) :
    v ∈ φ.freeVarFinset ∨ v ∈ ψ.freeVarFinset := by
  rcases mem_freeVarFinset_inf hv with h | h
  · exact mem_freeVarFinset_imp h
  · exact (mem_freeVarFinset_imp h).symm

/-- A variable index is safe if it lies outside the reserved scratch band `[500, 999]`. -/
def SafeVar (n : ℕ) : Prop := n < 500 ∨ 1000 ≤ n

/-- A formula is `Safe` if none of its free variables lie in `[500, 999]`. -/
def Safe (φ : SFormula) : Prop := ∀ v ∈ φ.freeVarFinset, SafeVar v

private lemma safe_mem {x y : ℕ} (hx : SafeVar x) (hy : SafeVar y) : Safe (mem x y) := by
  intro v hv; rcases mem_freeVarFinset_mem hv with rfl | rfl <;> assumption

private lemma safe_eq {x y : ℕ} (hx : SafeVar x) (hy : SafeVar y) : Safe (eq x y) := by
  intro v hv; rcases mem_freeVarFinset_eq hv with rfl | rfl <;> assumption

private lemma safe_not {φ : SFormula} (h : Safe φ) : Safe (∼φ) :=
  fun _ hv => h _ (mem_freeVarFinset_not hv)

private lemma safe_inf {φ ψ : SFormula} (h1 : Safe φ) (h2 : Safe ψ) : Safe (φ ⊓ ψ) := fun _ hv =>
  (mem_freeVarFinset_inf hv).elim (h1 _) (h2 _)

private lemma safe_sup {φ ψ : SFormula} (h1 : Safe φ) (h2 : Safe ψ) : Safe (φ ⊔ ψ) := fun _ hv =>
  (mem_freeVarFinset_sup hv).elim (h1 _) (h2 _)

private lemma safe_imp {φ ψ : SFormula} (h1 : Safe φ) (h2 : Safe ψ) : Safe (φ ⟹ ψ) := fun _ hv =>
  (mem_freeVarFinset_imp hv).elim (h1 _) (h2 _)

private lemma safe_iff {φ ψ : SFormula} (h1 : Safe φ) (h2 : Safe ψ) : Safe (φ ⇔ ψ) := fun _ hv =>
  (mem_freeVarFinset_iff hv).elim (h1 _) (h2 _)

private lemma safe_all {x : ℕ} {φ : SFormula} (h : Safe φ) : Safe (all x φ) :=
  fun _ hv => h _ (mem_freeVarFinset_all hv).1

private lemma safe_ex {x : ℕ} {φ : SFormula} (h : Safe φ) : Safe (ex x φ) :=
  fun _ hv => h _ (mem_freeVarFinset_ex hv).1

private lemma safe_relabel {g : ℕ → ℕ} {φ : SFormula} (h : Safe φ)
    (hg : ∀ a, SafeVar a → SafeVar (g a)) : Safe (Formula.relabel g φ) := by
  intro v hv
  obtain ⟨a, ha, rfl⟩ := mem_freeVarFinset_formula_relabel g φ hv
  exact hg a (h a ha)

private lemma safe_not_mem {φ : SFormula} (h : Safe φ) {k : ℕ} (hk1 : 500 ≤ k) (hk2 : k < 1000) :
    k ∉ φ.freeVarFinset := fun hmem => by
  rcases h k hmem with h1 | h2 <;> omega

private lemma safe_subset {x y : ℕ} (hx : SafeVar x) (hy : SafeVar y) : Safe (subset x y) :=
  safe_all (safe_imp (safe_mem (Or.inr (by omega)) hx) (safe_mem (Or.inr (by omega)) hy))

private lemma safe_isEmpty {x : ℕ} (hx : SafeVar x) : Safe (isEmpty x) :=
  safe_all (safe_not (safe_mem (Or.inr (by omega)) hx))

private lemma safe_isSucc {s z : ℕ} (hs : SafeVar s) (hz : SafeVar z) : Safe (isSucc s z) :=
  safe_all (safe_iff (safe_mem (Or.inr (by omega)) hs)
    (safe_sup (safe_mem (Or.inr (by omega)) hz) (safe_eq (Or.inr (by omega)) hz)))

private lemma safe_isInductive {w : ℕ} (hw : SafeVar w) : Safe (isInductive w) :=
  safe_inf
    (safe_ex (safe_inf (safe_isEmpty (Or.inr (by omega))) (safe_mem (Or.inr (by omega)) hw)))
    (safe_all (safe_imp (safe_mem (Or.inr (by omega)) hw)
      (safe_ex (safe_inf (safe_isSucc (Or.inr (by omega)) (Or.inr (by omega)))
        (safe_mem (Or.inr (by omega)) hw)))))

private lemma safe_isOmega {w : ℕ} (hw : SafeVar w) : Safe (isOmega w) :=
  safe_inf (safe_isInductive hw)
    (safe_all (safe_imp (safe_isInductive (Or.inr (by omega)))
      (safe_subset hw (Or.inr (by omega)))))

private lemma safe_isPowerset {p x : ℕ} (hp : SafeVar p) (hx : SafeVar x) : Safe (isPowerset p x) :=
  safe_all (safe_iff (safe_mem (Or.inr (by omega)) hp) (safe_subset (Or.inr (by omega)) hx))

private lemma safe_isSingleton {t a : ℕ} (ht : SafeVar t) (ha : SafeVar a) : Safe (isSingleton t a) :=
  safe_all (safe_iff (safe_mem (Or.inr (by omega)) ht) (safe_eq (Or.inr (by omega)) ha))

private lemma safe_isDoubleton {t a b : ℕ} (ht : SafeVar t) (ha : SafeVar a) (hb : SafeVar b) :
    Safe (isDoubleton t a b) :=
  safe_all (safe_iff (safe_mem (Or.inr (by omega)) ht)
    (safe_sup (safe_eq (Or.inr (by omega)) ha) (safe_eq (Or.inr (by omega)) hb)))

private lemma safe_isPair {z a b : ℕ} (hz : SafeVar z) (ha : SafeVar a) (hb : SafeVar b) :
    Safe (isPair z a b) :=
  safe_all (safe_iff (safe_mem (Or.inr (by omega)) hz)
    (safe_sup (safe_isSingleton (Or.inr (by omega)) ha)
      (safe_isDoubleton (Or.inr (by omega)) ha hb)))

private lemma safe_pairIn {f a b : ℕ} (hf : SafeVar f) (ha : SafeVar a) (hb : SafeVar b) :
    Safe (pairIn f a b) :=
  safe_ex (safe_inf (safe_isPair (Or.inr (by omega)) ha hb) (safe_mem (Or.inr (by omega)) hf))

private lemma safe_isInjection {f x y : ℕ} (hf : SafeVar f) (hx : SafeVar x) (hy : SafeVar y) :
    Safe (isInjection f x y) :=
  safe_inf
    (safe_inf
      (safe_all (safe_imp (safe_mem (Or.inr (by omega)) hx)
        (safe_ex (safe_inf (safe_mem (Or.inr (by omega)) hy)
          (safe_pairIn hf (Or.inr (by omega)) (Or.inr (by omega)))))))
      (safe_all (safe_all (safe_all (safe_imp
        (safe_inf (safe_inf (safe_mem (Or.inr (by omega)) hx)
          (safe_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))
          (safe_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))
        (safe_eq (Or.inr (by omega)) (Or.inr (by omega))))))))
    (safe_all (safe_all (safe_all (safe_imp
      (safe_inf (safe_inf (safe_inf (safe_mem (Or.inr (by omega)) hx)
        (safe_mem (Or.inr (by omega)) hx))
        (safe_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))
        (safe_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))
      (safe_eq (Or.inr (by omega)) (Or.inr (by omega)))))))

private lemma safe_injects {x y : ℕ} (hx : SafeVar x) (hy : SafeVar y) : Safe (injects x y) :=
  safe_ex (safe_isInjection (Or.inr (by omega)) hx hy)

/-! ### Part 2: Custom pure `SFormula`s -/

noncomputable section Formulas

def isTransF (t : ℕ) : SFormula := all 2000 (mem 2000 t ⟹ subset 2000 t)
def isOrdF (α : ℕ) : SFormula := isTransF α ⊓ all 2001 (mem 2001 α ⟹ isTransF 2001)
def isUnionF (u x : ℕ) : SFormula :=
  all 2002 (mem 2002 u ⇔ ex 2003 (mem 2003 x ⊓ mem 2002 2003))

def isFunF (f A B : ℕ) : SFormula :=
  all 2010 (mem 2010 A ⟹ ex 2011 (mem 2011 B ⊓ pairIn f 2010 2011)) ⊓
  all 2010 (all 2011 (all 2012
    ((mem 2010 A ⊓ pairIn f 2010 2011 ⊓ pairIn f 2010 2012) ⟹ eq 2011 2012)))

def isClubF (E μ : ℕ) : SFormula :=
  subset E μ ⊓
  all 2060 (mem 2060 μ ⟹ ex 2061 (mem 2061 E ⊓ mem 2060 2061)) ⊓
  all 2062 (all 2063 ((subset 2062 E ⊓ ex 2064 (mem 2064 2062) ⊓
    isUnionF 2063 2062 ⊓ mem 2063 μ) ⟹ mem 2063 E))

def isStationaryF (A μ : ℕ) : SFormula :=
  subset A μ ⊓ all 2070 (isClubF 2070 μ ⟹ ex 2071 (mem 2071 A ⊓ mem 2071 2070))

def isCofOmegaF (β : ℕ) : SFormula :=
  ex 2080 (mem 2080 β) ⊓
  ex 2081 (ex 2082 (isOmega 2081 ⊓ isFunF 2082 2081 β ⊓
    all 2083 (mem 2083 β ⟹ ex 2084 (ex 2085 (mem 2084 2081 ⊓ pairIn 2082 2084 2085 ⊓ mem 2083 2085)))))

private lemma safe_isTransF {t : ℕ} (ht : SafeVar t) : Safe (isTransF t) :=
  safe_all (safe_imp (safe_mem (Or.inr (by omega)) ht) (safe_subset (Or.inr (by omega)) ht))

private lemma safe_isOrdF {α : ℕ} (hα : SafeVar α) : Safe (isOrdF α) :=
  safe_inf (safe_isTransF hα)
    (safe_all (safe_imp (safe_mem (Or.inr (by omega)) hα) (safe_isTransF (Or.inr (by omega)))))

private lemma safe_isUnionF {u x : ℕ} (hu : SafeVar u) (hx : SafeVar x) : Safe (isUnionF u x) :=
  safe_all (safe_iff (safe_mem (Or.inr (by omega)) hu)
    (safe_ex (safe_inf (safe_mem (Or.inr (by omega)) hx)
      (safe_mem (Or.inr (by omega)) (Or.inr (by omega))))))

private lemma safe_isFunF {f A B : ℕ} (hf : SafeVar f) (hA : SafeVar A) (hB : SafeVar B) :
    Safe (isFunF f A B) :=
  safe_inf
    (safe_all (safe_imp (safe_mem (Or.inr (by omega)) hA)
      (safe_ex (safe_inf (safe_mem (Or.inr (by omega)) hB)
        (safe_pairIn hf (Or.inr (by omega)) (Or.inr (by omega)))))))
    (safe_all (safe_all (safe_all (safe_imp
      (safe_inf (safe_inf (safe_mem (Or.inr (by omega)) hA)
        (safe_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))
        (safe_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))
      (safe_eq (Or.inr (by omega)) (Or.inr (by omega)))))))

private lemma safe_isClubF {E μ : ℕ} (hE : SafeVar E) (hμ : SafeVar μ) : Safe (isClubF E μ) :=
  safe_inf
    (safe_inf (safe_subset hE hμ)
      (safe_all (safe_imp (safe_mem (Or.inr (by omega)) hμ)
        (safe_ex (safe_inf (safe_mem (Or.inr (by omega)) hE)
          (safe_mem (Or.inr (by omega)) (Or.inr (by omega))))))))
    (safe_all (safe_all (safe_imp
      (safe_inf (safe_inf (safe_inf (safe_subset (Or.inr (by omega)) hE)
        (safe_ex (safe_mem (Or.inr (by omega)) (Or.inr (by omega)))))
        (safe_isUnionF (Or.inr (by omega)) (Or.inr (by omega))))
        (safe_mem (Or.inr (by omega)) hμ))
      (safe_mem (Or.inr (by omega)) hE))))

private lemma safe_isStationaryF {A μ : ℕ} (hA : SafeVar A) (hμ : SafeVar μ) :
    Safe (isStationaryF A μ) :=
  safe_inf (safe_subset hA hμ)
    (safe_all (safe_imp (safe_isClubF (Or.inr (by omega)) hμ)
      (safe_ex (safe_inf (safe_mem (Or.inr (by omega)) hA)
        (safe_mem (Or.inr (by omega)) (Or.inr (by omega)))))))

private lemma safe_isCofOmegaF {β : ℕ} (hβ : SafeVar β) : Safe (isCofOmegaF β) :=
  safe_inf (safe_ex (safe_mem (Or.inr (by omega)) hβ))
    (safe_ex (safe_ex (safe_inf
      (safe_inf (safe_isOmega (Or.inr (by omega)))
        (safe_isFunF (Or.inr (by omega)) (Or.inr (by omega)) hβ))
      (safe_all (safe_imp (safe_mem (Or.inr (by omega)) hβ)
        (safe_ex (safe_ex (safe_inf
          (safe_inf (safe_mem (Or.inr (by omega)) (Or.inr (by omega)))
            (safe_pairIn (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))
          (safe_mem (Or.inr (by omega)) (Or.inr (by omega)))))))))))

end Formulas

/-! ### Part 3: Semantics, ZFC axioms, basic sets, ordinals, `ω`, and `ω`-recursion -/

section Semantics

variable {M : Type u} [setLang.Structure M]

private lemma realize_mem (v : ℕ → M) (x y : ℕ) :
    Formula.Realize (mem x y) v ↔ MemZ (v x) (v y) := by
  rw [mem, Formula.realize_rel₂]; rfl

private lemma realize_eq (v : ℕ → M) (x y : ℕ) :
    Formula.Realize (eq x y) v ↔ v x = v y := by
  rw [eq, Formula.realize_equal]; rfl

private lemma realize_all (v : ℕ → M) (x : ℕ) (φ : SFormula) :
    Formula.Realize (all x φ) v ↔ ∀ a : M, Formula.Realize φ (Function.update v x a) := by
  simp only [all, Formula.realize_iAlls, Formula.realize_relabel]
  constructor
  · intro h a
    convert h (fun _ => a) using 2
    ext n; by_cases hn : n = x <;> simp [hn, Function.update]
  · intro h i
    convert h (i ()) using 2
    ext n; by_cases hn : n = x <;> simp [hn, Function.update]

private lemma realize_ex (v : ℕ → M) (x : ℕ) (φ : SFormula) :
    Formula.Realize (ex x φ) v ↔ ∃ a : M, Formula.Realize φ (Function.update v x a) := by
  simp only [ex, Formula.realize_iExs, Formula.realize_relabel]
  constructor
  · rintro ⟨i, h⟩
    refine ⟨i (), ?_⟩
    convert h using 2
    ext n; by_cases hn : n = x <;> simp [hn, Function.update]
  · rintro ⟨a, h⟩
    refine ⟨fun _ => a, ?_⟩
    convert h using 2
    ext n; by_cases hn : n = x <;> simp [hn, Function.update]

private lemma realize_of_close {φ : SFormula} (h : M ⊨ close φ) (v : ℕ → M) :
    Formula.Realize φ v := by
  simp only [Sentence.Realize, close, Formula.realize_iAlls, Formula.realize_relabel] at h
  have h1 := h (fun i => v i.1)
  refine (realize_congr_freeVar ?_).mp h1
  intro a ha
  have hlt : a < varBound φ + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) ha)
  simp [Function.comp, Nat.mod_eq_of_lt hlt]

private lemma r_subset (v : ℕ → M) {x y : ℕ} (hx : x ≠ 1000) (hy : y ≠ 1000) :
    Formula.Realize (subset x y) v ↔ SubZ (v x) (v y) := by
  simp [subset, SubZ, realize_all, realize_mem, Function.update_of_ne hx, Function.update_of_ne hy]

private lemma r_isEmpty (v : ℕ → M) {x : ℕ} (hx : x ≠ 1001) :
    Formula.Realize (isEmpty x) v ↔ IsEmpZ (v x) := by
  simp [isEmpty, IsEmpZ, realize_all, realize_mem, Function.update_of_ne hx]

private lemma r_isSucc (v : ℕ → M) {s z : ℕ} (hs : s ≠ 1002) (hz : z ≠ 1002) :
    Formula.Realize (isSucc s z) v ↔ IsSuccZ (v s) (v z) := by
  simp [isSucc, IsSuccZ, realize_all, realize_mem, realize_eq,
    Function.update_of_ne hs, Function.update_of_ne hz]

private lemma r_isInductive (v : ℕ → M) {w : ℕ} (hw : w < 1000 ∨ 1006 ≤ w) :
    Formula.Realize (isInductive w) v ↔ IsIndZ (v w) := by
  simp only [isInductive, IsIndZ, Formula.realize_inf, realize_ex, realize_all,
    Formula.realize_imp, realize_mem,
    r_isEmpty _ (by omega : (1003 : ℕ) ≠ 1001),
    r_isSucc _ (by omega : (1005 : ℕ) ≠ 1002) (by omega : (1004 : ℕ) ≠ 1002)]
  simp [Function.update_of_ne (by omega : w ≠ 1003),
    Function.update_of_ne (by omega : w ≠ 1004),
    Function.update_of_ne (by omega : w ≠ 1005)]

private lemma r_isOmega (v : ℕ → M) {w : ℕ} (hw : w < 1000 ∨ 1007 ≤ w) :
    Formula.Realize (isOmega w) v ↔ IsOmegaZ (v w) := by
  simp only [isOmega, IsOmegaZ, Formula.realize_inf, realize_all, Formula.realize_imp,
    r_isInductive _ (by omega : w < 1000 ∨ 1006 ≤ w),
    r_isInductive _ (Or.inr (by omega) : (1006 : ℕ) < 1000 ∨ 1006 ≤ 1006),
    r_subset _ (by omega : w ≠ 1000) (by omega : (1006 : ℕ) ≠ 1000)]
  simp [Function.update_of_ne (by omega : w ≠ 1006)]

private lemma r_isPowerset (v : ℕ → M) {p x : ℕ} (hp : p ≠ 1007) (hx : x ≠ 1007) (hx0 : x ≠ 1000) :
    Formula.Realize (isPowerset p x) v ↔ (∀ z : M, MemZ z (v p) ↔ SubZ z (v x)) := by
  simp [isPowerset, realize_all, realize_mem, r_subset _ (by omega : (1007 : ℕ) ≠ 1000) hx0,
    Function.update_of_ne hp, Function.update_of_ne hx]

private lemma r_isSingleton (v : ℕ → M) {t a : ℕ} (ht : t ≠ 1008) (ha : a ≠ 1008) :
    Formula.Realize (isSingleton t a) v ↔ IsSingZ (v t) (v a) := by
  simp [isSingleton, IsSingZ, realize_all, realize_mem, realize_eq,
    Function.update_of_ne ht, Function.update_of_ne ha]

private lemma r_isDoubleton (v : ℕ → M) {t a b : ℕ} (ht : t ≠ 1009) (ha : a ≠ 1009) (hb : b ≠ 1009) :
    Formula.Realize (isDoubleton t a b) v ↔ IsDblZ (v t) (v a) (v b) := by
  simp [isDoubleton, IsDblZ, realize_all, realize_mem, realize_eq,
    Function.update_of_ne ht, Function.update_of_ne ha, Function.update_of_ne hb]

private lemma r_isPair (v : ℕ → M) {z a b : ℕ}
    (hz : z ≠ 1010) (ha : a ≠ 1008 ∧ a ≠ 1009 ∧ a ≠ 1010) (hb : b ≠ 1009 ∧ b ≠ 1010) :
    Formula.Realize (isPair z a b) v ↔ IsPairZ (v z) (v a) (v b) := by
  simp only [isPair, IsPairZ, realize_all, Formula.realize_iff, realize_mem,
    Formula.realize_sup,
    r_isSingleton _ (by omega : (1010 : ℕ) ≠ 1008) ha.1,
    r_isDoubleton _ (by omega : (1010 : ℕ) ≠ 1009) ha.2.1 hb.1]
  simp [Function.update_of_ne hz, Function.update_of_ne ha.2.2, Function.update_of_ne hb.2]

private lemma r_pairIn (v : ℕ → M) {f a b : ℕ}
    (hf : f ≠ 1011)
    (ha : a ≠ 1008 ∧ a ≠ 1009 ∧ a ≠ 1010 ∧ a ≠ 1011)
    (hb : b ≠ 1009 ∧ b ≠ 1010 ∧ b ≠ 1011) :
    Formula.Realize (pairIn f a b) v ↔ PairInZ (v f) (v a) (v b) := by
  simp only [pairIn, PairInZ, realize_ex, Formula.realize_inf, realize_mem,
    r_isPair _ (by omega : (1011 : ℕ) ≠ 1010) ⟨ha.1, ha.2.1, ha.2.2.1⟩ ⟨hb.1, hb.2.1⟩]
  simp [Function.update_of_ne hf, Function.update_of_ne ha.2.2.2, Function.update_of_ne hb.2.2]

private lemma r_isInjection (v : ℕ → M) {f x y : ℕ}
    (hf : f < 1000 ∨ 1016 ≤ f) (hx : x < 1000 ∨ 1016 ≤ x) (hy : y < 1000 ∨ 1016 ≤ y) :
    Formula.Realize (isInjection f x y) v ↔ IsInjZ (v f) (v x) (v y) := by
  simp only [isInjection, IsInjZ, IsFunZ, Formula.realize_inf, realize_all, realize_ex,
    Formula.realize_imp, realize_mem, realize_eq,
    r_pairIn (f := f) (a := 1012) (b := 1013) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := f) (a := 1012) (b := 1014) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := f) (a := 1015) (b := 1013) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : f ≠ 1012),
    Function.update_of_ne (by omega : f ≠ 1013),
    Function.update_of_ne (by omega : f ≠ 1014),
    Function.update_of_ne (by omega : f ≠ 1015),
    Function.update_of_ne (by omega : x ≠ 1012),
    Function.update_of_ne (by omega : x ≠ 1013),
    Function.update_of_ne (by omega : x ≠ 1014),
    Function.update_of_ne (by omega : x ≠ 1015),
    Function.update_of_ne (by omega : y ≠ 1012),
    Function.update_of_ne (by omega : y ≠ 1013),
    Function.update_of_ne (by omega : (1012 : ℕ) ≠ 1013),
    Function.update_of_ne (by omega : (1012 : ℕ) ≠ 1014),
    Function.update_of_ne (by omega : (1012 : ℕ) ≠ 1015),
    Function.update_of_ne (by omega : (1013 : ℕ) ≠ 1014),
    Function.update_of_ne (by omega : (1015 : ℕ) ≠ 1013)]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, fun a b₁ b₂ ha p1 p2 => h2 a b₁ b₂ ⟨⟨ha, p1⟩, p2⟩⟩,
      fun a₁ a₂ b h1' h2' p1 p2 => h3 a₁ a₂ b ⟨⟨⟨h1', h2'⟩, p1⟩, p2⟩⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, fun a b₁ b₂ ⟨⟨ha, p1⟩, p2⟩ => h2 a b₁ b₂ ha p1 p2⟩,
      fun a₁ a₂ b ⟨⟨⟨h1', h2'⟩, p1⟩, p2⟩ => h3 a₁ a₂ b h1' h2' p1 p2⟩

private lemma r_injects (v : ℕ → M) {x y : ℕ}
    (hx : x < 1000 ∨ 1017 ≤ x) (hy : y < 1000 ∨ 1017 ≤ y) :
    Formula.Realize (injects x y) v ↔ InjectsZ (v x) (v y) := by
  simp only [injects, InjectsZ, realize_ex,
    r_isInjection (f := 1016) (x := x) (y := y) _ (Or.inr (by omega)) (by omega) (by omega)]
  simp [Function.update_of_ne (by omega : x ≠ 1016), Function.update_of_ne (by omega : y ≠ 1016)]

private lemma r_isTransF (v : ℕ → M) {t : ℕ} (ht : t < 1000 ∨ 2001 ≤ t) :
    Formula.Realize (isTransF t) v ↔ IsTransZ (v t) := by
  simp [isTransF, IsTransZ, realize_all, realize_mem,
    r_subset _ (by omega : (2000 : ℕ) ≠ 1000) (by omega : t ≠ 1000),
    Function.update_of_ne (by omega : t ≠ 2000)]

private lemma r_isOrdF (v : ℕ → M) {α : ℕ} (hα : α < 1000 ∨ 2002 ≤ α) :
    Formula.Realize (isOrdF α) v ↔ IsOrdZ (v α) := by
  simp [isOrdF, IsOrdZ, realize_all, realize_mem,
    r_isTransF (t := α) _ (by omega),
    r_isTransF (t := 2001) _ (Or.inr (by omega)),
    Function.update_of_ne (by omega : α ≠ 2001)]

private lemma r_isUnionF (v : ℕ → M) {u x : ℕ}
    (hu : u < 1000 ∨ 2004 ≤ u) (hx : x < 1000 ∨ 2004 ≤ x) :
    Formula.Realize (isUnionF u x) v ↔ IsUnionZ (v u) (v x) := by
  simp only [isUnionF, IsUnionZ, realize_all, realize_ex, Formula.realize_iff,
    Formula.realize_inf, realize_mem]
  simp [Function.update_of_ne (by omega : u ≠ 2002),
    Function.update_of_ne (by omega : x ≠ 2002),
    Function.update_of_ne (by omega : x ≠ 2003)]

private lemma r_isFunF (v : ℕ → M) {f A B : ℕ}
    (hf : f < 1000 ∨ 2013 ≤ f) (hA : A < 1000 ∨ 2013 ≤ A) (hB : B < 1000 ∨ 2013 ≤ B) :
    Formula.Realize (isFunF f A B) v ↔ IsFunZ (v f) (v A) (v B) := by
  simp only [isFunF, IsFunZ, Formula.realize_inf, realize_all, realize_ex,
    Formula.realize_imp, realize_mem, realize_eq,
    r_pairIn (f := f) (a := 2010) (b := 2011) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := f) (a := 2010) (b := 2012) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : f ≠ 2010),
    Function.update_of_ne (by omega : f ≠ 2011),
    Function.update_of_ne (by omega : f ≠ 2012),
    Function.update_of_ne (by omega : A ≠ 2010),
    Function.update_of_ne (by omega : A ≠ 2011),
    Function.update_of_ne (by omega : A ≠ 2012),
    Function.update_of_ne (by omega : B ≠ 2010),
    Function.update_of_ne (by omega : B ≠ 2011),
    Function.update_of_ne (by omega : (2010 : ℕ) ≠ 2011),
    Function.update_of_ne (by omega : (2010 : ℕ) ≠ 2012),
    Function.update_of_ne (by omega : (2011 : ℕ) ≠ 2012)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun a b₁ b₂ ha p1 p2 => h2 a b₁ b₂ ⟨⟨ha, p1⟩, p2⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun a b₁ b₂ ⟨⟨ha, p1⟩, p2⟩ => h2 a b₁ b₂ ha p1 p2⟩

private lemma r_isClubF (v : ℕ → M) {E μ : ℕ}
    (hE : E < 1000 ∨ 2065 ≤ E) (hμ : μ < 1000 ∨ 2065 ≤ μ) :
    Formula.Realize (isClubF E μ) v ↔ IsClubZ (v E) (v μ) := by
  simp only [isClubF, IsClubZ, Formula.realize_inf, realize_all, realize_ex,
    Formula.realize_imp, realize_mem,
    r_subset (x := E) (y := μ) _ (by omega) (by omega),
    r_subset (x := 2062) (y := E) _ (by omega) (by omega),
    r_isUnionF (u := 2063) (x := 2062) _ (Or.inr (by omega)) (Or.inr (by omega))]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : E ≠ 2060),
    Function.update_of_ne (by omega : E ≠ 2061),
    Function.update_of_ne (by omega : E ≠ 2062),
    Function.update_of_ne (by omega : E ≠ 2063),
    Function.update_of_ne (by omega : μ ≠ 2060),
    Function.update_of_ne (by omega : μ ≠ 2062),
    Function.update_of_ne (by omega : μ ≠ 2063),
    Function.update_of_ne (by omega : (2060 : ℕ) ≠ 2061),
    Function.update_of_ne (by omega : (2062 : ℕ) ≠ 2063),
    Function.update_of_ne (by omega : (2062 : ℕ) ≠ 2064)]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, fun x u hsub hne hu huμ => h3 x u ⟨⟨⟨hsub, hne⟩, hu⟩, huμ⟩⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, fun x u ⟨⟨⟨hsub, hne⟩, hu⟩, huμ⟩ => h3 x u hsub hne hu huμ⟩

private lemma r_isStationaryF (v : ℕ → M) {A μ : ℕ}
    (hA : A < 1000 ∨ 2072 ≤ A) (hμ : μ < 1000 ∨ 2072 ≤ μ) :
    Formula.Realize (isStationaryF A μ) v ↔ IsStationaryZ (v A) (v μ) := by
  simp only [isStationaryF, IsStationaryZ, Formula.realize_inf, realize_all, realize_ex,
    Formula.realize_imp, realize_mem,
    r_subset (x := A) (y := μ) _ (by omega) (by omega),
    r_isClubF (E := 2070) (μ := μ) _ (Or.inr (by omega)) (by omega)]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : A ≠ 2070),
    Function.update_of_ne (by omega : A ≠ 2071),
    Function.update_of_ne (by omega : μ ≠ 2070),
    Function.update_of_ne (by omega : (2070 : ℕ) ≠ 2071)]

private lemma r_isCofOmegaF (v : ℕ → M) {β : ℕ} (hβ : β < 1000 ∨ 2086 ≤ β) :
    Formula.Realize (isCofOmegaF β) v ↔ IsCofOmegaZ (v β) := by
  simp only [isCofOmegaF, IsCofOmegaZ, Formula.realize_inf, realize_ex, realize_all,
    Formula.realize_imp, realize_mem,
    r_isOmega (w := 2081) _ (Or.inr (by omega)),
    r_isFunF (f := 2082) (A := 2081) (B := β) _ (Or.inr (by omega)) (Or.inr (by omega)) (by omega),
    r_pairIn (f := 2082) (a := 2084) (b := 2085) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : β ≠ 2080),
    Function.update_of_ne (by omega : β ≠ 2081),
    Function.update_of_ne (by omega : β ≠ 2082),
    Function.update_of_ne (by omega : β ≠ 2083),
    Function.update_of_ne (by omega : (2081 : ℕ) ≠ 2082),
    Function.update_of_ne (by omega : (2081 : ℕ) ≠ 2083),
    Function.update_of_ne (by omega : (2081 : ℕ) ≠ 2084),
    Function.update_of_ne (by omega : (2081 : ℕ) ≠ 2085),
    Function.update_of_ne (by omega : (2082 : ℕ) ≠ 2083),
    Function.update_of_ne (by omega : (2082 : ℕ) ≠ 2084),
    Function.update_of_ne (by omega : (2082 : ℕ) ≠ 2085),
    Function.update_of_ne (by omega : (2083 : ℕ) ≠ 2084),
    Function.update_of_ne (by omega : (2083 : ℕ) ≠ 2085),
    Function.update_of_ne (by omega : (2084 : ℕ) ≠ 2085)]
  refine and_congr_right fun _ => exists_congr fun w => exists_congr fun f => ?_
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, fun ξ hξ => by
      obtain ⟨n, y, ⟨hn, hp⟩, hξy⟩ := h3 ξ hξ
      exact ⟨n, y, hn, hp, hξy⟩⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, fun ξ hξ => by
      obtain ⟨n, y, hn, hp, hξy⟩ := h3 ξ hξ
      exact ⟨n, y, ⟨hn, hp⟩, hξy⟩⟩

private lemma ord_emp {e : M} (he : IsEmpZ e) : IsOrdZ e :=
  ⟨fun x hx => absurd hx (he x), fun β hβ => absurd hβ (he β)⟩

private lemma ord_mem {α β : M} (hα : IsOrdZ α) (hβα : MemZ β α) : IsOrdZ β :=
  ⟨hα.2 β hβα, fun γ hγβ => hα.2 γ (hα.1 β hβα γ hγβ)⟩

private lemma ord_succ {α s : M} (hα : IsOrdZ α) (hs : IsSuccZ s α) : IsOrdZ s := by
  refine ⟨fun x hx z hzx => ?_, fun β hβ => ?_⟩
  · rcases (hs x).mp hx with hxα | rfl
    · exact (hs z).mpr (Or.inl (hα.1 x hxα z hzx))
    · exact (hs z).mpr (Or.inl hzx)
  · rcases (hs β).mp hβ with hβα | rfl
    · exact hα.2 β hβα
    · exact hα.1

private lemma ord_union {A u : M} (hA : ∀ α : M, MemZ α A → IsOrdZ α) (hu : IsUnionZ u A) :
    IsOrdZ u := by
  refine ⟨fun x hx z hzx => ?_, fun β hβ => ?_⟩
  · obtain ⟨α, hαA, hxα⟩ := (hu x).mp hx
    exact (hu z).mpr ⟨α, hαA, (hA α hαA).1 x hxα z hzx⟩
  · obtain ⟨α, hαA, hβα⟩ := (hu β).mp hβ
    exact (hA α hαA).2 β hβα

private lemma injects_sub_left {A B C : M} (hAB : SubZ A B) (hBC : InjectsZ B C) : InjectsZ A C := by
  obtain ⟨f, ⟨hf1, hf2⟩, hf3⟩ := hBC
  exact ⟨f, ⟨fun a ha => hf1 a (hAB a ha), fun a b1 b2 ha => hf2 a b1 b2 (hAB a ha)⟩,
    fun a1 a2 b h1 h2 => hf3 a1 a2 b (hAB a1 h1) (hAB a2 h2)⟩

private lemma injects_sub_right {A B C : M} (hAB : InjectsZ A B) (hBC : SubZ B C) : InjectsZ A C := by
  obtain ⟨f, ⟨hf1, hf2⟩, hf3⟩ := hAB
  exact ⟨f, ⟨fun a ha => by obtain ⟨b, hbB, hp⟩ := hf1 a ha; exact ⟨b, hBC b hbB, hp⟩, hf2⟩, hf3⟩

/-! #### Extracting ZFC axioms from `hM : M ⊨ ZFC` -/

variable (hM : M ⊨ ZFC)
include hM

private lemma model_zf_axiom {φ : SFormula} (hφ : φ ∈ ZFAxioms) :
    ∀ v : ℕ → M, Formula.Realize φ v := fun v =>
  realize_of_close (hM.realize_of_mem _ (Or.inl ⟨φ, hφ, rfl⟩)) v

private lemma ax_ext (x y : M) (h : ∀ z : M, MemZ z x ↔ MemZ z y) : x = y := by
  have h0 := model_zf_axiom (φ := extensionality) hM (Or.inl (Or.inl (by simp))) (fun _ => x)
  simp only [extensionality, realize_all, Formula.realize_imp, Formula.realize_iff,
    realize_mem, realize_eq] at h0
  exact h0 x y (by simpa using h)

private lemma ax_found (x : M) (hne : ∃ y : M, MemZ y x) :
    ∃ y : M, MemZ y x ∧ ∀ z : M, ¬ (MemZ z y ∧ MemZ z x) := by
  have h0 := model_zf_axiom (φ := foundation) hM (Or.inl (Or.inl (by simp))) (fun _ => x)
  simp only [foundation, realize_all, realize_ex, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_not, realize_mem] at h0
  simpa using h0 x hne

private lemma ax_pair (a b : M) : ∃ p : M, IsDblZ p a b := by
  have h0 := model_zf_axiom (φ := pairing) hM (Or.inl (Or.inl (by simp))) (fun _ => a)
  simp only [pairing, realize_all, realize_ex,
    r_isDoubleton _ (by omega : (2 : ℕ) ≠ 1009) (by omega : (0 : ℕ) ≠ 1009)
      (by omega : (1 : ℕ) ≠ 1009)] at h0
  simpa using h0 a b

private lemma ax_union (x : M) : ∃ u : M, IsUnionZ u x := by
  have h0 := model_zf_axiom (φ := union) hM (Or.inl (Or.inl (by simp))) (fun _ => x)
  simp only [union, realize_all, realize_ex, Formula.realize_iff,
    Formula.realize_inf, realize_mem] at h0
  simpa [IsUnionZ] using h0 x

private lemma ax_powerset (x : M) : ∃ p : M, ∀ z : M, MemZ z p ↔ SubZ z x := by
  have h0 := model_zf_axiom (φ := powerset) hM (Or.inl (Or.inl (by simp))) (fun _ => x)
  simp only [powerset, realize_all, realize_ex,
    r_isPowerset _ (by omega : (1 : ℕ) ≠ 1007) (by omega : (0 : ℕ) ≠ 1007)
      (by omega : (0 : ℕ) ≠ 1000)] at h0
  simpa using h0 x

private lemma ax_sep (φ : SFormula) (x : ℕ) (hx : x < 500) (hSafe : Safe φ)
    (A : M) (v : ℕ → M) :
    ∃ B : M, ∀ z : M, MemZ z B ↔ MemZ z A ∧ Formula.Realize φ (Function.update v x z) := by
  let a : ℕ := 500
  let b : ℕ := 501
  have hxa : x ≠ a := by omega
  have hxb : x ≠ b := by omega
  have hab : a ≠ b := by omega
  have hb : b ∉ φ.freeVarFinset := safe_not_mem hSafe (by omega) (by omega)
  let σ : SFormula := all a (ex b (all x (mem x b ⇔ (mem x a ⊓ φ))))
  have hσ : IsSeparation σ := ⟨φ, x, a, b, hxa, hxb, hab, hb, rfl⟩
  have hreal := model_zf_axiom hM (Or.inl (Or.inr hσ)) v
  simp only [σ, realize_all, realize_ex, Formula.realize_iff, Formula.realize_inf,
    realize_mem] at hreal
  obtain ⟨B, hB⟩ := hreal A
  refine ⟨B, fun z => ?_⟩
  have hz := hB z
  simp only [Function.update_self, Function.update_of_ne hxb.symm, Function.update_of_ne hxa.symm,
    Function.update_of_ne hab] at hz
  rw [hz]
  refine and_congr_right fun _ => realize_congr_freeVar fun n hn => ?_
  have hnb : n ≠ b := fun h => hb (h ▸ hn)
  have hna : n ≠ a := fun h => safe_not_mem hSafe (by omega) (by omega) (h ▸ hn)
  by_cases hnx : n = x
  · subst hnx; simp
  · simp [hnx, hnb, hna]

private lemma ax_repl (φ : SFormula) (x y : ℕ) (hxy : x ≠ y)
    (hx : x < 500) (hy : y < 500) (hSafe : Safe φ)
    (A : M) (v : ℕ → M)
    (huniq : ∀ u : M, MemZ u A →
      ∃ w : M, Formula.Realize φ (Function.update (Function.update v x u) y w) ∧
        ∀ w' : M, Formula.Realize φ (Function.update (Function.update v x u) y w') → w' = w) :
    ∃ B : M, ∀ u : M, MemZ u A →
      ∃ w : M, MemZ w B ∧ Formula.Realize φ (Function.update (Function.update v x u) y w) := by
  let a : ℕ := 500
  let b : ℕ := 501
  let y' : ℕ := 502
  have hnodup : [x, y, y', a, b].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, a, b, y']
    exact ⟨⟨hxy, by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩,
      ⟨by omega, by omega⟩, ⟨by omega, ⟨not_false, List.nodup_nil⟩⟩⟩
  have hb : b ∉ φ.freeVarFinset := safe_not_mem hSafe (by omega) (by omega)
  have hy' : y' ∉ φ.freeVarFinset := safe_not_mem hSafe (by omega) (by omega)
  have ha : a ∉ φ.freeVarFinset := safe_not_mem hSafe (by omega) (by omega)
  let σ : SFormula := all a
    (all x (mem x a ⟹
        ex y (φ ⊓ all y' (φ.subst (fun n => if n = y then Term.var y' else Term.var n) ⟹
          eq y' y))) ⟹
      ex b (all x (mem x a ⟹ ex y (mem y b ⊓ φ))))
  have hσ : IsReplacement σ := ⟨φ, x, y, y', a, b, hnodup, hb, hy', rfl⟩
  have hreal := model_zf_axiom hM (Or.inr hσ) v
  simp only [σ, realize_all, realize_ex, Formula.realize_imp, Formula.realize_inf,
    realize_mem, realize_eq] at hreal
  have hpre : ∀ u : M, MemZ (Function.update (Function.update v a A) x u x)
        (Function.update (Function.update v a A) x u a) →
      ∃ w : M,
        Formula.Realize φ (Function.update (Function.update (Function.update v a A) x u) y w) ∧
        ∀ w' : M,
          Formula.Realize (φ.subst (fun n => if n = y then Term.var y' else Term.var n))
            (Function.update (Function.update (Function.update (Function.update v a A) x u) y w) y' w') →
          Function.update (Function.update (Function.update (Function.update v a A) x u) y w) y' w' y' =
          Function.update (Function.update (Function.update (Function.update v a A) x u) y w) y' w' y := by
    intro u hu
    have huA : MemZ u A := by
      simpa [Function.update_self, Function.update_of_ne (by omega : a ≠ x)] using hu
    obtain ⟨w, hw, hwu⟩ := huniq u huA
    refine ⟨w, ?_, ?_⟩
    · refine (realize_congr_freeVar ?_).mp hw
      intro n hn
      have hna : n ≠ a := fun h => ha (h ▸ hn)
      by_cases hny : n = y
      · subst hny; simp
      · by_cases hnx : n = x
        · subst hnx; simp [hxy]
        · simp [hnx, hny, hna]
    · intro w' hw'
      have hw's : Formula.Realize φ (fun n => (if n = y then Term.var y' else Term.var n).realize
          (Function.update (Function.update (Function.update (Function.update v a A) x u) y w) y' w')) :=
        (BoundedFormula.realize_subst (φ := φ)).mp hw'
      have hw'' : Formula.Realize φ (Function.update (Function.update v x u) y w') := by
        refine (realize_congr_freeVar ?_).mp hw's
        intro n hn
        have hna : n ≠ a := fun h => ha (h ▸ hn)
        have hny' : n ≠ y' := fun h => hy' (h ▸ hn)
        by_cases hny : n = y
        · subst hny; simp
        · by_cases hnx : n = x
          · subst hnx; simp [hxy, hny']
          · simp [hnx, hny, hna, hny']
      have heq := hwu w' hw''
      simpa [Function.update_self, Function.update_of_ne (by omega : y ≠ y')] using heq
  obtain ⟨B, hB⟩ := hreal A hpre
  refine ⟨B, fun u hu => ?_⟩
  have hu' : MemZ (Function.update (Function.update (Function.update v a A) b B) x u x)
      (Function.update (Function.update (Function.update v a A) b B) x u a) := by
    simpa [Function.update_self, Function.update_of_ne (by omega : a ≠ x),
      Function.update_of_ne (by omega : a ≠ b)] using hu
  obtain ⟨w, hwB, hwφ⟩ := hB u hu'
  refine ⟨w, ?_, ?_⟩
  · simpa [Function.update_of_ne (by omega : b ≠ y), Function.update_of_ne (by omega : b ≠ x),
      Function.update_self] using hwB
  · refine (realize_congr_freeVar ?_).mp hwφ
    intro n hn
    have hna : n ≠ a := fun h => ha (h ▸ hn)
    have hnb : n ≠ b := fun h => hb (h ▸ hn)
    by_cases hny : n = y
    · subst hny; simp
    · by_cases hnx : n = x
      · subst hnx; simp [hxy]
      · simp [hnx, hny, hna, hnb]

private lemma ax_choice (X : M)
    (hne : ∀ A : M, MemZ A X → ∃ a : M, MemZ a A)
    (hdisj : ∀ A B : M, MemZ A X → MemZ B X → A ≠ B → ∀ z : M, ¬ (MemZ z A ∧ MemZ z B)) :
    ∃ c : M, ∀ A : M, MemZ A X →
      ∃ a : M, MemZ a A ∧ MemZ a c ∧ ∀ z : M, MemZ z A → MemZ z c → z = a := by
  have hreal := realize_of_close (hM.realize_of_mem _ (Or.inr rfl)) (fun _ => X)
  simp only [choice, realize_all, realize_ex, Formula.realize_imp, Formula.realize_inf,
    Formula.realize_not, realize_mem, realize_eq] at hreal
  have h1 : ∀ A : M, MemZ A X → ∃ a : M, MemZ a A := hne
  have h2 : ∀ A B : M, (MemZ A X ∧ MemZ B X) ∧ A ≠ B → ¬ ∃ z : M, MemZ z A ∧ MemZ z B := by
    rintro A B ⟨⟨hAX, hBX⟩, hne'⟩ ⟨z, hz⟩
    exact hdisj A B hAX hBX hne' z hz
  obtain ⟨c, hc⟩ := hreal X ⟨by simpa using h1, by simpa using h2⟩
  refine ⟨c, fun A hAX => ?_⟩
  have hcA := hc A hAX
  simp only [Function.update_self,
    Function.update_of_ne (by omega : (1 : ℕ) ≠ 2),
    Function.update_of_ne (by omega : (1 : ℕ) ≠ 3),
    Function.update_of_ne (by omega : (4 : ℕ) ≠ 2),
    Function.update_of_ne (by omega : (4 : ℕ) ≠ 3)] at hcA
  obtain ⟨a, ⟨haA, hac⟩, huniq⟩ := hcA
  exact ⟨a, haA, hac, fun z hzA hzc => huniq z ⟨hzA, hzc⟩⟩

/-! #### Basic set constructors and Kuratowski pairs -/

private lemma exists_emp [Nonempty M] : ∃ e : M, IsEmpZ e := by
  let a : M := Classical.arbitrary M
  obtain ⟨e, he⟩ := ax_sep hM (∼(eq 0 0)) 0 (by omega)
    (safe_not (safe_eq (Or.inl (by omega)) (Or.inl (by omega)))) a (fun _ => a)
  exact ⟨e, fun z hz => by
    have := (he z).mp hz
    simp [realize_eq] at this⟩

private lemma emp_unique {e₁ e₂ : M} (h1 : IsEmpZ e₁) (h2 : IsEmpZ e₂) : e₁ = e₂ :=
  ax_ext hM e₁ e₂ fun z => ⟨fun hz => absurd hz (h1 z), fun hz => absurd hz (h2 z)⟩

private lemma exists_sing (a : M) : ∃ s : M, IsSingZ s a := by
  obtain ⟨s, hs⟩ := ax_pair hM a a
  exact ⟨s, fun z => by simp [hs z]⟩

private lemma exists_bunion (a b : M) : ∃ u : M, ∀ z : M, MemZ z u ↔ MemZ z a ∨ MemZ z b := by
  obtain ⟨p, hp⟩ := ax_pair hM a b
  obtain ⟨u, hu⟩ := ax_union hM p
  refine ⟨u, fun z => ?_⟩
  rw [hu z]
  constructor
  · rintro ⟨y, hyp, hzy⟩
    rcases (hp y).mp hyp with rfl | rfl
    · exact Or.inl hzy
    · exact Or.inr hzy
  · rintro (hza | hzb)
    · exact ⟨a, (hp a).mpr (Or.inl rfl), hza⟩
    · exact ⟨b, (hp b).mpr (Or.inr rfl), hzb⟩

private lemma exists_succ (a : M) : ∃ s : M, IsSuccZ s a := by
  obtain ⟨sa, hsa⟩ := exists_sing hM a
  obtain ⟨u, hu⟩ := exists_bunion hM a sa
  exact ⟨u, fun z => by rw [hu z, hsa z]⟩

private lemma exists_kpair (a b : M) : ∃ p : M, IsPairZ p a b := by
  obtain ⟨s, hs⟩ := exists_sing hM a
  obtain ⟨d, hd⟩ := ax_pair hM a b
  obtain ⟨p, hp⟩ := ax_pair hM s d
  refine ⟨p, fun w => ?_⟩
  rw [hp w]
  constructor
  · rintro (rfl | rfl)
    · exact Or.inl hs
    · exact Or.inr hd
  · rintro (hw | hw)
    · exact Or.inl (ax_ext hM w s fun z => by rw [hw z, hs z])
    · exact Or.inr (ax_ext hM w d fun z => by rw [hw z, hd z])

private lemma kpair_unique {p₁ p₂ a b : M} (h1 : IsPairZ p₁ a b) (h2 : IsPairZ p₂ a b) :
    p₁ = p₂ :=
  ax_ext hM p₁ p₂ fun w => by rw [h1 w, h2 w]

private lemma kpair_inj {p a₁ b₁ a₂ b₂ : M}
    (h1 : IsPairZ p a₁ b₁) (h2 : IsPairZ p a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  obtain ⟨s₁, hs₁⟩ := exists_sing hM a₁
  obtain ⟨d₁, hd₁⟩ := ax_pair hM a₁ b₁
  obtain ⟨s₂, hs₂⟩ := exists_sing hM a₂
  obtain ⟨d₂, hd₂⟩ := ax_pair hM a₂ b₂
  have hs₁p : MemZ s₁ p := (h1 s₁).mpr (Or.inl hs₁)
  have hd₁p : MemZ d₁ p := (h1 d₁).mpr (Or.inr hd₁)
  have hs₂p : MemZ s₂ p := (h2 s₂).mpr (Or.inl hs₂)
  have hd₂p : MemZ d₂ p := (h2 d₂).mpr (Or.inr hd₂)
  have ha : a₁ = a₂ := by
    rcases (h2 s₁).mp hs₁p with hs | hd
    · exact (hs a₁).mp ((hs₁ a₁).mpr rfl)
    · have ha1 := (hd a₁).mp ((hs₁ a₁).mpr rfl)
      have ha2 : MemZ a₂ s₁ := (hd a₂).mpr (Or.inl rfl)
      exact ((hs₁ a₂).mp ha2).symm
  subst ha
  refine ⟨rfl, ?_⟩
  rcases (h2 d₁).mp hd₁p with hs | hd
  · have hb1 : b₁ = a₁ := (hs b₁).mp ((hd₁ b₁).mpr (Or.inr rfl))
    subst hb1
    rcases (h1 d₂).mp hd₂p with hs' | hd'
    · exact ((hs' b₂).mp ((hd₂ b₂).mpr (Or.inr rfl))).symm
    · rcases (hd' b₂).mp ((hd₂ b₂).mpr (Or.inr rfl)) with h | h <;> exact h.symm
  · rcases (hd b₁).mp ((hd₁ b₁).mpr (Or.inr rfl)) with hba | hbb
    · subst hba
      rcases (h1 d₂).mp hd₂p with hs' | hd'
      · exact ((hs' b₂).mp ((hd₂ b₂).mpr (Or.inr rfl))).symm
      · rcases (hd' b₂).mp ((hd₂ b₂).mpr (Or.inr rfl)) with h | h <;> exact h.symm
    · exact hbb

private lemma exists_sdiff (A B : M) : ∃ D : M, ∀ z : M, MemZ z D ↔ MemZ z A ∧ ¬ MemZ z B := by
  let v : ℕ → M := Function.update (fun _ => A) 1 B
  obtain ⟨D, hD⟩ := ax_sep hM (∼(mem 0 1)) 0 (by omega)
    (safe_not (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))) A v
  exact ⟨D, fun z => by simpa [v, realize_mem] using hD z⟩

private lemma exists_cartProd (A B : M) :
    ∃ P : M, ∀ p : M, MemZ p P ↔ ∃ a b : M, MemZ a A ∧ MemZ b B ∧ IsPairZ p a b := by
  obtain ⟨U, hU⟩ := exists_bunion hM A B
  obtain ⟨P1, hP1⟩ := ax_powerset hM U
  obtain ⟨P2, hP2⟩ := ax_powerset hM P1
  let φ : SFormula := ex 20 (ex 21 (mem 20 1 ⊓ mem 21 2 ⊓ isPair 0 20 21))
  have hSafe : Safe φ :=
    safe_ex (safe_ex (safe_inf (safe_inf (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))
      (safe_mem (Or.inl (by omega)) (Or.inl (by omega))))
      (safe_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
  let v : ℕ → M := Function.update (Function.update (fun _ => A) 1 A) 2 B
  obtain ⟨P, hP⟩ := ax_sep hM φ 0 (by omega) hSafe P2 v
  refine ⟨P, fun p => ?_⟩
  rw [hP p]
  have hφp : Formula.Realize φ (Function.update v 0 p) ↔
      ∃ a b : M, MemZ a A ∧ MemZ b B ∧ IsPairZ p a b := by
    simp only [φ, realize_ex, Formula.realize_inf, realize_mem,
      r_isPair (z := 0) (a := 20) (b := 21) _ (by omega)
        ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩]
    simp [v, and_assoc]
  rw [hφp]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨a, b, haA, hbB, hp⟩ := h
  refine (hP2 p).mpr fun w hwp => (hP1 w).mpr fun z hzw => (hU z).mpr ?_
  rcases (hp w).mp hwp with hs | hd
  · rw [(hs z).mp hzw]; exact Or.inl haA
  · rcases (hd z).mp hzw with rfl | rfl
    · exact Or.inl haA
    · exact Or.inr hbB

/-- Exact image of `A` under a `Safe` definable functional relation `φ(0, 1)`. -/
private lemma ax_repl_exact (φ : SFormula) (hSafe : Safe φ)
    (A : M) (v : ℕ → M)
    (huniq : ∀ u : M, MemZ u A →
      ∃ w : M, Formula.Realize φ (Function.update (Function.update v 0 u) 1 w) ∧
        ∀ w' : M, Formula.Realize φ (Function.update (Function.update v 0 u) 1 w') → w' = w) :
    ∃ R : M, ∀ w : M, MemZ w R ↔
      ∃ u : M, MemZ u A ∧ Formula.Realize φ (Function.update (Function.update v 0 u) 1 w) := by
  obtain ⟨B, hB⟩ := ax_repl hM φ 0 1 (by omega) (by omega) (by omega) hSafe A v huniq
  -- Separate out the exact image using `ψ(1) := ∃ u ∈ A, φ(u, 1)` with fresh bound var 3000 and param 499 = A.
  let g : ℕ → ℕ := fun n => if n = 0 then 3000 else if n = 1 then 3001 else n
  have hgSafe : ∀ a, SafeVar a → SafeVar (g a) := fun a ha => by
    dsimp [g]; split_ifs <;> [exact Or.inr (by omega); exact Or.inr (by omega); exact ha]
  let ψ : SFormula := ex 3000 (mem 3000 499 ⊓ Formula.relabel g φ)
  have hSafeψ : Safe ψ :=
    safe_ex (safe_inf (safe_mem (Or.inr (by omega)) (Or.inl (by omega)))
      (safe_relabel hSafe hgSafe))
  -- Make sure param 499 doesn't overwrite any free var of φ: wait, φ could use 499!
  -- Better: use `a_param = 499`? Wait: let's just pass `a_param` or assume free vars < 400!
  -- Actually even simpler: instead of `499`, put `A` at `3002` (free var `3002` IS `SafeVar`!!)!
  let g' : ℕ → ℕ := fun n => if n = 0 then 3000 else if n = 1 then 3001 else if n = 3002 then 3003 else n
  -- Wait: φ could have free vars ≥ 1000 only if it wasn't bound, but any free var of φ might be 3002.
  -- Cleanest: shift ALL vars ≥ 2 of φ up by 1000? No! We can pick `a_param` with `a_param ∉ φ.freeVarFinset`!
  let k := max 1000 (φ.freeVarFinset.sup id + 1)
  have hk_not_fv : k ∉ φ.freeVarFinset := fun hm => by
    have := Finset.le_sup (f := id) hm
    dsimp [id] at this
    omega
  have hk1_not_fv : (k + 1) ∉ φ.freeVarFinset := fun hm => by
    have := Finset.le_sup (f := id) hm
    dsimp [id] at this
    omega
  have hk2_not_fv : (k + 2) ∉ φ.freeVarFinset := fun hm => by
    have := Finset.le_sup (f := id) hm
    dsimp [id] at this
    omega
  let g2 : ℕ → ℕ := fun n => if n = 0 then k + 1 else if n = 1 then k + 2 else n
  have hg2Safe : ∀ a, SafeVar a → SafeVar (g2 a) := fun a ha => by
    dsimp [g2]; split_ifs <;> [exact Or.inr (by omega); exact Or.inr (by omega); exact ha]
  let ψ2 : SFormula := ex (k + 1) (mem (k + 1) k ⊓ Formula.relabel g2 φ)
  have hSafeψ2 : Safe ψ2 :=
    safe_ex (safe_inf (safe_mem (Or.inr (by omega)) (Or.inr (by omega)))
      (safe_relabel hSafe hg2Safe))
  -- Note `ax_sep` needs `x < 500`, so bind output var `k+2` via `eq 0 (k+2)`? Even simpler: keep output var at `1`!
  let g3 : ℕ → ℕ := fun n => if n = 0 then k + 1 else n
  have hg3Safe : ∀ a, SafeVar a → SafeVar (g3 a) := fun a ha => by
    dsimp [g3]; split_ifs <;> [exact Or.inr (by omega); exact ha]
  let ψ3 : SFormula := ex (k + 1) (mem (k + 1) k ⊓ Formula.relabel g3 φ)
  have hSafeψ3 : Safe ψ3 :=
    safe_ex (safe_inf (safe_mem (Or.inr (by omega)) (Or.inr (by omega)))
      (safe_relabel hSafe hg3Safe))
  let v' : ℕ → M := Function.update v k A
  obtain ⟨R, hR⟩ := ax_sep hM ψ3 1 (by omega) hSafeψ3 B v'
  refine ⟨R, fun w => ?_⟩
  rw [hR w]
  have hψ3 : Formula.Realize ψ3 (Function.update v' 1 w) ↔
      ∃ u : M, MemZ u A ∧ Formula.Realize φ (Function.update (Function.update v 0 u) 1 w) := by
    simp only [ψ3, realize_ex, Formula.realize_inf, realize_mem, Formula.realize_relabel]
    refine exists_congr fun u => ?_
    have hmem : MemZ (Function.update (Function.update v' 1 w) (k + 1) u (k + 1))
        (Function.update (Function.update v' 1 w) (k + 1) u k) ↔ MemZ u A := by
      simp [v', Function.update_self, Function.update_of_ne (by omega : k ≠ 1)]
    rw [hmem]
    refine and_congr_right fun _ => realize_congr_freeVar fun n hn => ?_
    have hnk : n ≠ k := fun h => hk_not_fv (h ▸ hn)
    have hnk1 : n ≠ k + 1 := fun h => hk1_not_fv (h ▸ hn)
    dsimp [Function.comp, g3, v']
    by_cases hn0 : n = 0
    · subst hn0; simp
    · by_cases hn1 : n = 1
      · subst hn1; simp [Function.update_of_ne (by omega : (1 : ℕ) ≠ k + 1)]
      · simp [hn0, hn1, hnk, hnk1]
  rw [hψ3]
  refine ⟨fun h => h.2, fun ⟨u, huA, hφ⟩ => ⟨?_, u, huA, hφ⟩⟩
  obtain ⟨w₀, hw₀B, hφ₀⟩ := hB u huA
  obtain ⟨w₁, hw₁, hwu⟩ := huniq u huA
  have h1 := hwu w hφ
  have h2 := hwu w₀ hφ₀
  rw [h1, ← h2]
  exact hw₀B

/-- Exact function graph `f = {⟨u, w⟩ | u ∈ A ∧ φ(u, w)}` for a `Safe` functional formula `φ(0, 1)`. -/
private lemma ax_graph (φ : SFormula) (hSafe : Safe φ)
    (A : M) (v : ℕ → M)
    (huniq : ∀ u : M, MemZ u A →
      ∃ w : M, Formula.Realize φ (Function.update (Function.update v 0 u) 1 w) ∧
        ∀ w' : M, Formula.Realize φ (Function.update (Function.update v 0 u) 1 w') → w' = w) :
    ∃ f : M, (∀ p : M, MemZ p f ↔ ∃ u w : M, MemZ u A ∧ IsPairZ p u w ∧
        Formula.Realize φ (Function.update (Function.update v 0 u) 1 w)) ∧
      (∀ u w : M, PairInZ f u w ↔ MemZ u A ∧
        Formula.Realize φ (Function.update (Function.update v 0 u) 1 w)) := by
  let k := max 1020 (φ.freeVarFinset.sup id + 1)
  have hk_not_fv : k ∉ φ.freeVarFinset := fun hm => by
    have := Finset.le_sup (f := id) hm; dsimp [id] at this; omega
  let g : ℕ → ℕ := fun n => if n = 1 then k else n
  have hgSafe : ∀ a, SafeVar a → SafeVar (g a) := fun a ha => by
    dsimp [g]; split_ifs <;> [exact Or.inr (by omega); exact ha]
  let ψ : SFormula := ex k (isPair 1 0 k ⊓ Formula.relabel g φ)
  have hSafeψ : Safe ψ :=
    safe_ex (safe_inf (safe_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inr (by omega)))
      (safe_relabel hSafe hgSafe))
  have hψ : ∀ u p : M, Formula.Realize ψ (Function.update (Function.update v 0 u) 1 p) ↔
      ∃ w : M, IsPairZ p u w ∧ Formula.Realize φ (Function.update (Function.update v 0 u) 1 w) := by
    intro u p
    simp only [ψ, realize_ex, Formula.realize_inf, Formula.realize_relabel,
      r_isPair (z := 1) (a := 0) (b := k) _ (by omega)
        ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩]
    refine exists_congr fun w => ?_
    have hp : IsPairZ (Function.update (Function.update (Function.update v 0 u) 1 p) k w 1)
        (Function.update (Function.update (Function.update v 0 u) 1 p) k w 0)
        (Function.update (Function.update (Function.update v 0 u) 1 p) k w k) ↔
        IsPairZ p u w := by
      simp [Function.update_self, Function.update_of_ne (by omega : (1 : ℕ) ≠ k),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ k)]
    rw [hp]
    refine and_congr_right fun _ => realize_congr_freeVar fun n hn => ?_
    have hnk : n ≠ k := fun h => hk_not_fv (h ▸ hn)
    dsimp [Function.comp, g]
    by_cases hn1 : n = 1
    · subst hn1; simp
    · by_cases hn0 : n = 0
      · subst hn0; simp [Function.update_of_ne (by omega : (0 : ℕ) ≠ k)]
      · simp [hn0, hn1, hnk]
  have huniqψ : ∀ u : M, MemZ u A →
      ∃ p : M, Formula.Realize ψ (Function.update (Function.update v 0 u) 1 p) ∧
        ∀ p' : M, Formula.Realize ψ (Function.update (Function.update v 0 u) 1 p') → p' = p := by
    intro u huA
    obtain ⟨w, hw, hwu⟩ := huniq u huA
    obtain ⟨p, hp⟩ := exists_kpair hM u w
    refine ⟨p, (hψ u p).mpr ⟨w, hp, hw⟩, fun p' hp' => ?_⟩
    obtain ⟨w', hp', hw'⟩ := (hψ u p').mp hp'
    have heq := hwu w' hw'
    subst heq
    exact kpair_unique hM hp' hp
  obtain ⟨f, hf⟩ := ax_repl_exact hM ψ hSafeψ A v huniqψ
  have hf' : ∀ p : M, MemZ p f ↔ ∃ u w : M, MemZ u A ∧ IsPairZ p u w ∧
      Formula.Realize φ (Function.update (Function.update v 0 u) 1 w) := by
    intro p
    rw [hf p]
    constructor
    · rintro ⟨u, huA, hup⟩
      obtain ⟨w, hp, hw⟩ := (hψ u p).mp hup
      exact ⟨u, w, huA, hp, hw⟩
    · rintro ⟨u, w, huA, hp, hw⟩
      exact ⟨u, huA, (hψ u p).mpr ⟨w, hp, hw⟩⟩
  refine ⟨f, hf', fun u w => ?_⟩
  constructor
  · rintro ⟨p, hp, hpf⟩
    obtain ⟨u', w', hu'A, hp', hφ'⟩ := (hf' p).mp hpf
    obtain ⟨rfl, rfl⟩ := kpair_inj hM hp hp'
    exact ⟨hu'A, hφ'⟩
  · rintro ⟨huA, hφ⟩
    obtain ⟨p, hp⟩ := exists_kpair hM u w
    exact ⟨p, hp, (hf' p).mpr ⟨u, w, huA, hp, hφ⟩⟩

/-- Choice function from AC: given `I`, bounding set `U`, and `Safe` formula `φ(0, 1)` such that
every `i ∈ I` has some `a ∈ U` satisfying `φ(i, a)`, there exists a function `g : I → U`
selecting a witness `g(i) ∈ U` with `φ(i, g(i))` for each `i ∈ I`. -/
private lemma ax_choice_fun (φ : SFormula) (hSafe : Safe φ)
    (I U : M) (v : ℕ → M)
    (htot : ∀ i : M, MemZ i I →
      ∃ a : M, MemZ a U ∧ Formula.Realize φ (Function.update (Function.update v 0 i) 1 a)) :
    ∃ g : M, IsFunZ g I U ∧
      ∀ i a : M, MemZ i I → PairInZ g i a →
        MemZ a U ∧ Formula.Realize φ (Function.update (Function.update v 0 i) 1 a) := by
  -- For each i ∈ I, form B_i = {⟨i, a⟩ | a ∈ U ∧ φ(i, a)} ⊆ I × U.
  obtain ⟨IU, hIU⟩ := exists_cartProd hM I U
  let k := max 1020 (φ.freeVarFinset.sup id + 1)
  have hk_not_fv : ∀ m, k ≤ m → m ∉ φ.freeVarFinset := fun m hm hmem => by
    have := Finset.le_sup (f := id) hmem; dsimp [id] at this; omega
  -- Formula `isB(0=i, 1=B)` with param `k = U`: `∀ p, p ∈ B ↔ ∃ a ∈ U, isPair p i a ∧ φ(i, a)`.
  let g1 : ℕ → ℕ := fun n => if n = 1 then k + 2 else n
  have hg1Safe : ∀ a, SafeVar a → SafeVar (g1 a) := fun a ha => by
    dsimp [g1]; split_ifs <;> [exact Or.inr (by omega); exact ha]
  let isBF : SFormula := all (k + 1) (mem (k + 1) 1 ⇔
    ex (k + 2) (mem (k + 2) k ⊓ isPair (k + 1) 0 (k + 2) ⊓ Formula.relabel g1 φ))
  have hSafeB : Safe isBF :=
    safe_all (safe_iff (safe_mem (Or.inr (by omega)) (Or.inl (by omega)))
      (safe_ex (safe_inf (safe_inf (safe_mem (Or.inr (by omega)) (Or.inr (by omega)))
        (safe_isPair (Or.inr (by omega)) (Or.inl (by omega)) (Or.inr (by omega))))
        (safe_relabel hSafe hg1Safe))))
  let vU : ℕ → M := Function.update v k U
  have hisBF : ∀ i B : M, Formula.Realize isBF (Function.update (Function.update vU 0 i) 1 B) ↔
      ∀ p : M, MemZ p B ↔ ∃ a : M, MemZ a U ∧ IsPairZ p i a ∧
        Formula.Realize φ (Function.update (Function.update v 0 i) 1 a) := by
    intro i B
    simp only [isBF, realize_all, realize_ex, Formula.realize_iff, Formula.realize_inf,
      realize_mem, Formula.realize_relabel,
      r_isPair (z := k + 1) (a := 0) (b := k + 2) _ (by omega)
        ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩]
    refine forall_congr' fun p => ?_
    have hL : MemZ (Function.update (Function.update (Function.update vU 0 i) 1 B) (k + 1) p (k + 1))
        (Function.update (Function.update (Function.update vU 0 i) 1 B) (k + 1) p 1) ↔ MemZ p B := by
      simp [Function.update_self, Function.update_of_ne (by omega : (1 : ℕ) ≠ k + 1)]
    rw [hL]
    refine iff_congr Iff.rfl (exists_congr fun a => ?_)
    have hA : MemZ (Function.update (Function.update (Function.update (Function.update vU 0 i) 1 B) (k + 1) p) (k + 2) a (k + 2))
        (Function.update (Function.update (Function.update (Function.update vU 0 i) 1 B) (k + 1) p) (k + 2) a k) ↔ MemZ a U := by
      simp [vU, Function.update_self, Function.update_of_ne (by omega : k ≠ 1),
        Function.update_of_ne (by omega : k ≠ 0)]
    have hP : IsPairZ (Function.update (Function.update (Function.update (Function.update vU 0 i) 1 B) (k + 1) p) (k + 2) a (k + 1))
        (Function.update (Function.update (Function.update (Function.update vU 0 i) 1 B) (k + 1) p) (k + 2) a 0)
        (Function.update (Function.update (Function.update (Function.update vU 0 i) 1 B) (k + 1) p) (k + 2) a (k + 2)) ↔
        IsPairZ p i a := by
      simp [Function.update_self]
    have hΦ : Formula.Realize φ
        (Function.update (Function.update (Function.update (Function.update vU 0 i) 1 B) (k + 1) p) (k + 2) a ∘ g1) ↔
        Formula.Realize φ (Function.update (Function.update v 0 i) 1 a) := by
      refine realize_congr_freeVar fun n hn => ?_
      have hnk : n ≠ k := fun h => hk_not_fv k (le_refl _) (h ▸ hn)
      have hnk1 : n ≠ k + 1 := fun h => hk_not_fv (k + 1) (by omega) (h ▸ hn)
      have hnk2 : n ≠ k + 2 := fun h => hk_not_fv (k + 2) (by omega) (h ▸ hn)
      dsimp [Function.comp, g1, vU]
      by_cases hn1 : n = 1
      · subst hn1; simp
      · by_cases hn0 : n = 0
        · subst hn0; simp
        · simp [hn0, hn1, hnk, hnk1, hnk2]
    rw [hA, hP, hΦ, and_assoc]
  -- Existence and uniqueness of B_i for each i ∈ I:
  have huniqB : ∀ i : M, MemZ i I →
      ∃ B : M, Formula.Realize isBF (Function.update (Function.update vU 0 i) 1 B) ∧
        ∀ B' : M, Formula.Realize isBF (Function.update (Function.update vU 0 i) 1 B') → B' = B := by
    intro i hiI
    let sepF : SFormula := ex (k + 2) (mem (k + 2) k ⊓ isPair 0 (k + 3) (k + 2) ⊓
      Formula.relabel (fun n => if n = 0 then k + 3 else if n = 1 then k + 2 else n) φ)
    have hSafeSep : Safe sepF :=
      safe_ex (safe_inf (safe_inf (safe_mem (Or.inr (by omega)) (Or.inr (by omega)))
        (safe_isPair (Or.inl (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))
        (safe_relabel hSafe (fun a ha => by
          split_ifs <;> [exact Or.inr (by omega); exact Or.inr (by omega); exact ha])))
    let vSep : ℕ → M := Function.update vU (k + 3) i
    obtain ⟨B, hB⟩ := ax_sep hM sepF 0 (by omega) hSafeSep IU vSep
    have hBspec : ∀ p : M, MemZ p B ↔ ∃ a : M, MemZ a U ∧ IsPairZ p i a ∧
        Formula.Realize φ (Function.update (Function.update v 0 i) 1 a) := by
      intro p
      rw [hB p]
      have hsep : Formula.Realize sepF (Function.update vSep 0 p) ↔
          ∃ a : M, MemZ a U ∧ IsPairZ p i a ∧
            Formula.Realize φ (Function.update (Function.update v 0 i) 1 a) := by
        simp only [sepF, realize_ex, Formula.realize_inf, realize_mem, Formula.realize_relabel,
          r_isPair (z := 0) (a := k + 3) (b := k + 2) _ (by omega)
            ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩]
        refine exists_congr fun a => ?_
        have h1 : MemZ (Function.update (Function.update vSep 0 p) (k + 2) a (k + 2))
            (Function.update (Function.update vSep 0 p) (k + 2) a k) ↔ MemZ a U := by
          simp [vSep, vU, Function.update_self, Function.update_of_ne (by omega : k ≠ 0)]
        have h2 : IsPairZ (Function.update (Function.update vSep 0 p) (k + 2) a 0)
            (Function.update (Function.update vSep 0 p) (k + 2) a (k + 3))
            (Function.update (Function.update vSep 0 p) (k + 2) a (k + 2)) ↔ IsPairZ p i a := by
          simp [vSep, Function.update_self]
        have h3 : Formula.Realize φ (Function.update (Function.update vSep 0 p) (k + 2) a ∘
              fun n => if n = 0 then k + 3 else if n = 1 then k + 2 else n) ↔
            Formula.Realize φ (Function.update (Function.update v 0 i) 1 a) := by
          refine realize_congr_freeVar fun n hn => ?_
          have hnk : n ≠ k := fun h => hk_not_fv k (le_refl _) (h ▸ hn)
          have hnk2 : n ≠ k + 2 := fun h => hk_not_fv (k + 2) (by omega) (h ▸ hn)
          have hnk3 : n ≠ k + 3 := fun h => hk_not_fv (k + 3) (by omega) (h ▸ hn)
          dsimp [Function.comp, vSep, vU]
          by_cases hn0 : n = 0
          · subst hn0; simp
          · by_cases hn1 : n = 1
            · subst hn1; simp
            · simp [hn0, hn1, hnk, hnk2, hnk3]
        rw [h1, h2, h3, and_assoc]
      rw [hsep]
      refine ⟨fun h => h.2, fun ⟨a, haU, hp, hφ⟩ => ⟨(hIU p).mpr ⟨i, a, hiI, haU, hp⟩, a, haU, hp, hφ⟩⟩
    refine ⟨B, (hisBF i B).mpr hBspec, fun B' hB' => ax_ext hM B' B fun p => ?_⟩
    rw [(hisBF i B').mp hB' p, hBspec p]
  -- Collect X = {B_i | i ∈ I} via ax_repl_exact.
  obtain ⟨X, hX⟩ := ax_repl_exact hM isBF hSafeB I vU huniqB
  -- Verify X consists of nonempty pairwise disjoint sets.
  have hXne : ∀ B : M, MemZ B X → ∃ p : M, MemZ p B := by
    intro B hBX
    obtain ⟨i, hiI, hiB⟩ := (hX B).mp hBX
    obtain ⟨a, haU, hφ⟩ := htot i hiI
    obtain ⟨p, hp⟩ := exists_kpair hM i a
    exact ⟨p, ((hisBF i B).mp hiB p).mpr ⟨a, haU, hp, hφ⟩⟩
  have hXdisj : ∀ B₁ B₂ : M, MemZ B₁ X → MemZ B₂ X → B₁ ≠ B₂ →
      ∀ p : M, ¬ (MemZ p B₁ ∧ MemZ p B₂) := by
    intro B₁ B₂ hB₁ hB₂ hne p ⟨hp1, hp2⟩
    obtain ⟨i₁, hi₁, h1⟩ := (hX B₁).mp hB₁
    obtain ⟨i₂, hi₂, h2⟩ := (hX B₂).mp hB₂
    obtain ⟨a₁, _, hpair1, _⟩ := ((hisBF i₁ B₁).mp h1 p).mp hp1
    obtain ⟨a₂, _, hpair2, _⟩ := ((hisBF i₂ B₂).mp h2 p).mp hp2
    obtain ⟨rfl, _⟩ := kpair_inj hM hpair1 hpair2
    exact hne (ax_ext hM B₁ B₂ fun q => by rw [(hisBF i₁ B₁).mp h1 q, (hisBF i₁ B₂).mp h2 q])
  obtain ⟨c, hc⟩ := ax_choice hM X hXne hXdisj
  -- Intersect c with ⋃ X so g contains ONLY pairs from the B_i's.
  obtain ⟨UX, hUX⟩ := ax_union hM X
  let vUX : ℕ → M := Function.update (fun _ => c) 1 UX
  obtain ⟨g, hg⟩ := ax_sep hM (mem 0 1) 0 (by omega)
    (safe_mem (Or.inl (by omega)) (Or.inl (by omega))) c vUX
  have hg_mem : ∀ p : M, MemZ p g ↔ MemZ p c ∧ ∃ B : M, MemZ B X ∧ MemZ p B := fun p => by
    rw [hg p, realize_mem]
    simp [vUX, hUX p]
  refine ⟨g, ⟨?_, ?_⟩, ?_⟩
  · intro i hiI
    obtain ⟨B, hB, _⟩ := huniqB i hiI
    have hBX : MemZ B X := (hX B).mpr ⟨i, hiI, hB⟩
    obtain ⟨p, hpB, hpc, _⟩ := hc B hBX
    obtain ⟨a, haU, hpair, _⟩ := ((hisBF i B).mp hB p).mp hpB
    exact ⟨a, haU, p, hpair, (hg_mem p).mpr ⟨hpc, B, hBX, hpB⟩⟩
  · intro i a₁ a₂ hiI ⟨p₁, hp₁, hpg₁⟩ ⟨p₂, hp₂, hpg₂⟩
    obtain ⟨hpc₁, B₁, hB₁X, hp₁B₁⟩ := (hg_mem p₁).mp hpg₁
    obtain ⟨hpc₂, B₂, hB₂X, hp₂B₂⟩ := (hg_mem p₂).mp hpg₂
    obtain ⟨i₁, hi₁, h1⟩ := (hX B₁).mp hB₁X
    obtain ⟨a₁', _, hpair1, _⟩ := ((hisBF i₁ B₁).mp h1 p₁).mp hp₁B₁
    obtain ⟨rfl, _⟩ := kpair_inj hM hp₁ hpair1
    obtain ⟨i₂, hi₂, h2⟩ := (hX B₂).mp hB₂X
    obtain ⟨a₂', _, hpair2, _⟩ := ((hisBF i₂ B₂).mp h2 p₂).mp hp₂B₂
    obtain ⟨rfl, _⟩ := kpair_inj hM hp₂ hpair2
    have hBeq : B₁ = B₂ := ax_ext hM B₁ B₂ fun q => by
      rw [(hisBF i B₁).mp h1 q, (hisBF i B₂).mp h2 q]
    subst hBeq
    obtain ⟨p₀, _, _, huniq0⟩ := hc B₁ hB₁X
    have heq : p₁ = p₂ := (huniq0 p₁ hp₁B₁ hpc₁).trans (huniq0 p₂ hp₂B₂ hpc₂).symm
    subst heq
    exact (kpair_inj hM hp₁ hp₂).2
  · intro i a hiI ⟨p, hp, hpg⟩
    obtain ⟨_, B, hBX, hpB⟩ := (hg_mem p).mp hpg
    obtain ⟨i', _, hB⟩ := (hX B).mp hBX
    obtain ⟨a', ha'U, hp', hφ'⟩ := ((hisBF i' B).mp hB p).mp hpB
    obtain ⟨rfl, rfl⟩ := kpair_inj hM hp hp'
    exact ⟨ha'U, hφ'⟩

/-! #### Ordinals and `ω` -/

private lemma mem_irrefl (x : M) : ¬ MemZ x x := by
  intro hxx
  obtain ⟨s, hs⟩ := exists_sing hM x
  obtain ⟨y, hys, hdisj⟩ := ax_found hM s ⟨x, (hs x).mpr rfl⟩
  have hyx : y = x := (hs y).mp hys
  rw [hyx] at hdisj
  exact hdisj x ⟨hxx, (hs x).mpr rfl⟩

private lemma mem_asymm {x y : M} (h1 : MemZ x y) (h2 : MemZ y x) : False := by
  obtain ⟨d, hd⟩ := ax_pair hM x y
  obtain ⟨z, hzd, hdisj⟩ := ax_found hM d ⟨x, (hd x).mpr (Or.inl rfl)⟩
  rcases (hd z).mp hzd with hzx | hzy
  · rw [hzx] at hdisj; exact hdisj y ⟨h2, (hd y).mpr (Or.inr rfl)⟩
  · rw [hzy] at hdisj; exact hdisj x ⟨h1, (hd x).mpr (Or.inl rfl)⟩

/-- Every nonempty set of ordinals has a `∈`-least element. -/
private lemma ord_min_set (A : M) (_hA : ∀ α : M, MemZ α A → IsOrdZ α) (hne : ∃ α : M, MemZ α A) :
    ∃ α : M, MemZ α A ∧ ∀ β : M, MemZ β A → ¬ MemZ β α := by
  obtain ⟨α, hαA, hdisj⟩ := ax_found hM A hne
  exact ⟨α, hαA, fun β hβA hβα => hdisj β ⟨hβα, hβA⟩⟩

/-- Ordinal trichotomy: for any two ordinals `α, β`, either `α ∈ β`, `α = β`, or `β ∈ α`. -/
private lemma ord_trichotomy {α β : M} (hα : IsOrdZ α) (hβ : IsOrdZ β) :
    MemZ α β ∨ α = β ∨ MemZ β α := by
  obtain ⟨sα, hsα⟩ := exists_succ hM α
  obtain ⟨sβ, hsβ⟩ := exists_succ hM β
  have hsα_ord : IsOrdZ sα := ord_succ hα hsα
  have hsβ_ord : IsOrdZ sβ := ord_succ hβ hsβ
  let badF : SFormula := ex 20 (mem 20 1 ⊓ ∼(mem 0 20 ⊔ eq 0 20 ⊔ mem 20 0))
  have hSafeBad : Safe badF :=
    safe_ex (safe_inf (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))
      (safe_not (safe_sup (safe_sup (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))
        (safe_eq (Or.inl (by omega)) (Or.inl (by omega))))
        (safe_mem (Or.inl (by omega)) (Or.inl (by omega))))))
  let v1 : ℕ → M := Function.update (fun _ => sα) 1 sβ
  obtain ⟨B, hB⟩ := ax_sep hM badF 0 (by omega) hSafeBad sα v1
  have hBspec : ∀ x : M, MemZ x B ↔
      MemZ x sα ∧ ∃ y : M, MemZ y sβ ∧ ¬ (MemZ x y ∨ x = y ∨ MemZ y x) := fun x => by
    rw [hB x]
    simp [badF, v1, realize_ex, realize_mem, realize_eq, not_or, and_assoc]
  by_cases hBne : ∃ x : M, MemZ x B
  · exfalso
    obtain ⟨x, hxB, hxdisj⟩ := ax_found hM B hBne
    obtain ⟨hxsα, y₀, hy₀sβ, hnc₀⟩ := (hBspec x).mp hxB
    let badYF : SFormula := ∼(mem 1 0 ⊔ eq 1 0 ⊔ mem 0 1)
    have hSafeBadY : Safe badYF :=
      safe_not (safe_sup (safe_sup (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))
        (safe_eq (Or.inl (by omega)) (Or.inl (by omega))))
        (safe_mem (Or.inl (by omega)) (Or.inl (by omega))))
    let v2 : ℕ → M := Function.update (fun _ => x) 1 x
    obtain ⟨C, hC⟩ := ax_sep hM badYF 0 (by omega) hSafeBadY sβ v2
    have hCspec : ∀ y : M, MemZ y C ↔ MemZ y sβ ∧ ¬ (MemZ x y ∨ x = y ∨ MemZ y x) := fun y => by
      rw [hC y]; simp [badYF, v2, realize_mem, realize_eq, not_or, and_assoc]
    obtain ⟨y, hyC, hydisj⟩ := ax_found hM C ⟨y₀, (hCspec y₀).mpr ⟨hy₀sβ, hnc₀⟩⟩
    obtain ⟨hysβ, hnc⟩ := (hCspec y).mp hyC
    have hx_ord : IsOrdZ x := ord_mem hsα_ord hxsα
    have hy_ord : IsOrdZ y := ord_mem hsβ_ord hysβ
    -- Show `x = y` by extensionality!
    have hxy : x = y := ax_ext hM x y fun z => by
      constructor
      · intro hzx
        have hzsα : MemZ z sα := hsα_ord.1 x hxsα z hzx
        have hz_not_B : ¬ MemZ z B := fun hzB => hxdisj z ⟨hzx, hzB⟩
        have hcomp : MemZ z y ∨ z = y ∨ MemZ y z := by
          by_contra h
          exact hz_not_B ((hBspec z).mpr ⟨hzsα, y, hysβ, h⟩)
        rcases hcomp with hzy | rfl | hyz
        · exact hzy
        · exact absurd (Or.inr (Or.inr hzx)) hnc
        · exact absurd (Or.inr (Or.inr (hx_ord.1 z hzx y hyz))) hnc
      · intro hzy
        have hzsβ : MemZ z sβ := hsβ_ord.1 y hysβ z hzy
        have hz_not_C : ¬ MemZ z C := fun hzC => hydisj z ⟨hzy, hzC⟩
        have hcomp : MemZ x z ∨ x = z ∨ MemZ z x := by
          by_contra h
          exact hz_not_C ((hCspec z).mpr ⟨hzsβ, h⟩)
        rcases hcomp with hxz | rfl | hzx
        · exact absurd (Or.inl (hy_ord.1 z hzy x hxz)) hnc
        · exact absurd (Or.inl hzy) hnc
        · exact hzx
    exact hnc (Or.inr (Or.inl hxy))
  · by_contra h
    exact hBne ⟨α, (hBspec α).mpr ⟨(hsα α).mpr (Or.inr rfl), β, (hsβ β).mpr (Or.inr rfl), h⟩⟩

/-- For ordinals `α, β`, `SubZ α β ↔ α = β ∨ MemZ α β`. -/
private lemma ord_sub_iff {α β : M} (hα : IsOrdZ α) (hβ : IsOrdZ β) :
    SubZ α β ↔ α = β ∨ MemZ α β := by
  constructor
  · intro hsub
    rcases ord_trichotomy hM hα hβ with h | h | h
    · exact Or.inr h
    · exact Or.inl h
    · exact absurd (hsub β h) (mem_irrefl hM β)
  · rintro (rfl | h)
    · exact fun _ hx => hx
    · exact hβ.1 α h

/-- Every nonempty definable class of ordinals has a least element (using Separation on `α + 1`). -/
private lemma ord_min_def (φ : SFormula) (hSafe : Safe φ) (v : ℕ → M)
    (α₀ : M) (hα₀ : IsOrdZ α₀) (hφ₀ : Formula.Realize φ (Function.update v 0 α₀)) :
    ∃ α : M, IsOrdZ α ∧ Formula.Realize φ (Function.update v 0 α) ∧
      ∀ β : M, IsOrdZ β → MemZ β α → ¬ Formula.Realize φ (Function.update v 0 β) := by
  obtain ⟨s, hs⟩ := exists_succ hM α₀
  obtain ⟨B, hB⟩ := ax_sep hM φ 0 (by omega) hSafe s v
  have hBne : ∃ x : M, MemZ x B := ⟨α₀, (hB α₀).mpr ⟨(hs α₀).mpr (Or.inr rfl), hφ₀⟩⟩
  obtain ⟨α, hαB, hdisj⟩ := ax_found hM B hBne
  obtain ⟨hαs, hφα⟩ := (hB α).mp hαB
  have hα_ord : IsOrdZ α := ord_mem (ord_succ hα₀ hs) hαs
  refine ⟨α, hα_ord, hφα, fun β _ hβα hφβ => ?_⟩
  have hβs : MemZ β s := (ord_succ hα₀ hs).1 α hαs β hβα
  exact hdisj β ⟨hβα, (hB β).mpr ⟨hβs, hφβ⟩⟩

/-- Every element of `ω` is an ordinal, and `ω` is an ordinal. -/
private lemma omega_mem_ord {w : M} (hw : IsOmegaZ w) :
    ∀ n : M, MemZ n w → IsOrdZ n := by
  obtain ⟨B, hB⟩ := ax_sep hM (isOrdF 0) 0 (by omega)
    (safe_isOrdF (Or.inl (by omega))) w (fun _ => w)
  have hBspec : ∀ x : M, MemZ x B ↔ MemZ x w ∧ IsOrdZ x := fun x => by
    rw [hB x, r_isOrdF _ (Or.inl (by omega))]; simp
  have hBind : IsIndZ B := by
    refine ⟨?_, ?_⟩
    · obtain ⟨e, he, hew⟩ := hw.1.1
      exact ⟨e, he, (hBspec e).mpr ⟨hew, ord_emp he⟩⟩
    · intro a haB
      obtain ⟨haw, ha_ord⟩ := (hBspec a).mp haB
      obtain ⟨s, hs, hsw⟩ := hw.1.2 a haw
      exact ⟨s, hs, (hBspec s).mpr ⟨hsw, ord_succ ha_ord hs⟩⟩
  intro n hnw
  exact ((hBspec n).mp (hw.2 B hBind n hnw)).2

private lemma omega_ord {w : M} (hw : IsOmegaZ w) : IsOrdZ w := by
  -- Show `B = {n ∈ w | SubZ n w}` is inductive, so `w` is transitive; elements are ordinals hence transitive.
  let v : ℕ → M := Function.update (fun _ => w) 1 w
  obtain ⟨B, hB⟩ := ax_sep hM (subset 0 1) 0 (by omega)
    (safe_subset (Or.inl (by omega)) (Or.inl (by omega))) w v
  have hBspec : ∀ x : M, MemZ x B ↔ MemZ x w ∧ SubZ x w := fun x => by
    rw [hB x, r_subset _ (by omega) (by omega)]; simp [v]
  have hBind : IsIndZ B := by
    refine ⟨?_, ?_⟩
    · obtain ⟨e, he, hew⟩ := hw.1.1
      exact ⟨e, he, (hBspec e).mpr ⟨hew, fun z hz => absurd hz (he z)⟩⟩
    · intro a haB
      obtain ⟨haw, hasub⟩ := (hBspec a).mp haB
      obtain ⟨s, hs, hsw⟩ := hw.1.2 a haw
      refine ⟨s, hs, (hBspec s).mpr ⟨hsw, fun z hzs => ?_⟩⟩
      rcases (hs z).mp hzs with hza | rfl
      · exact hasub z hza
      · exact haw
  exact ⟨fun n hnw => ((hBspec n).mp (hw.2 B hBind n hnw)).2,
    fun n hnw => (omega_mem_ord hM hw n hnw).1⟩

/-- Induction on `ω` for any `Safe` formula `φ(0)`. -/
private lemma omega_ind {w : M} (hw : IsOmegaZ w) (φ : SFormula) (hSafe : Safe φ) (v : ℕ → M)
    (h0 : ∀ e : M, IsEmpZ e → Formula.Realize φ (Function.update v 0 e))
    (hstep : ∀ n s : M, MemZ n w → IsSuccZ s n →
      Formula.Realize φ (Function.update v 0 n) → Formula.Realize φ (Function.update v 0 s)) :
    ∀ n : M, MemZ n w → Formula.Realize φ (Function.update v 0 n) := by
  obtain ⟨B, hB⟩ := ax_sep hM φ 0 (by omega) hSafe w v
  have hBind : IsIndZ B := by
    refine ⟨?_, ?_⟩
    · obtain ⟨e, he, hew⟩ := hw.1.1
      exact ⟨e, he, (hB e).mpr ⟨hew, h0 e he⟩⟩
    · intro a haB
      obtain ⟨haw, hφa⟩ := (hB a).mp haB
      obtain ⟨s, hs, hsw⟩ := hw.1.2 a haw
      exact ⟨s, hs, (hB s).mpr ⟨hsw, hstep a s haw hs hφa⟩⟩
  intro n hnw
  exact ((hB n).mp (hw.2 B hBind n hnw)).2

/-- Helper: every nonempty ordinal contains `∅`. -/
private lemma emp_mem_of_ord_ne {α e : M} (hα : IsOrdZ α) (he : IsEmpZ e) (hne : ∃ z : M, MemZ z α) :
    MemZ e α := by
  rcases ord_trichotomy hM (ord_emp he) hα with h | heq | h
  · exact h
  · obtain ⟨z, hz⟩ := hne; rw [← heq] at hz; exact absurd hz (he z)
  · exact absurd h (he α)

private lemma injects_refl (A : M) : InjectsZ A A := by
  let idF : SFormula := eq 0 1
  have hSafe : Safe idF := safe_eq (Or.inl (by omega)) (Or.inl (by omega))
  have hid : ∀ u w : M, Formula.Realize idF (Function.update (Function.update (fun _ => A) 0 u) 1 w) ↔ u = w :=
    fun u w => by
      simp only [idF, realize_eq, Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 1)]
  obtain ⟨f, _, hf⟩ := ax_graph hM idF hSafe A (fun _ => A) fun u _ =>
    ⟨u, (hid u u).mpr rfl, fun w' hw' => ((hid u w').mp hw').symm⟩
  refine ⟨f, ⟨fun a ha => ⟨a, ha, (hf a a).mpr ⟨ha, (hid a a).mpr rfl⟩⟩,
    fun a b1 b2 _ h1 h2 => ?_⟩, fun a1 a2 b _ _ h1 h2 => ?_⟩
  · exact ((hid a b1).mp ((hf a b1).mp h1).2).symm.trans ((hid a b2).mp ((hf a b2).mp h2).2)
  · exact ((hid a1 b).mp ((hf a1 b).mp h1).2).trans ((hid a2 b).mp ((hf a2 b).mp h2).2).symm

private lemma injects_trans {A B C : M} (h1 : InjectsZ A B) (h2 : InjectsZ B C) : InjectsZ A C := by
  obtain ⟨f, hf⟩ := h1
  obtain ⟨g, hg⟩ := h2
  let φ : SFormula := ex 20 (mem 20 2 ⊓ pairIn 3 0 20 ⊓ pairIn 4 20 1)
  have hSafe : Safe φ :=
    safe_ex (safe_inf (safe_inf (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))
      (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
  let v : ℕ → M := Function.update (Function.update (Function.update (fun _ => A) 2 B) 3 f) 4 g
  have hφ : ∀ a c : M, Formula.Realize φ (Function.update (Function.update v 0 a) 1 c) ↔
      ∃ b : M, MemZ b B ∧ PairInZ f a b ∧ PairInZ g b c := fun a c => by
    simp only [φ, realize_ex, Formula.realize_inf, realize_mem,
      r_pairIn (f := 3) (a := 0) (b := 20) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_pairIn (f := 4) (a := 20) (b := 1) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
    simp [v, and_assoc]
  obtain ⟨h, _, hh⟩ := ax_graph hM φ hSafe A v fun a ha => by
    obtain ⟨b, hbB, hfab⟩ := hf.1.1 a ha
    obtain ⟨c, _, hgbc⟩ := hg.1.1 b hbB
    refine ⟨c, (hφ a c).mpr ⟨b, hbB, hfab, hgbc⟩, fun c' hc' => ?_⟩
    obtain ⟨b', _, hfab', hgb'c'⟩ := (hφ a c').mp hc'
    have hbb : b' = b := hf.1.2 a b' b ha hfab' hfab
    rw [hbb] at hgb'c'
    exact hg.1.2 b c' c hbB hgb'c' hgbc
  refine ⟨h, ⟨fun a ha => ?_, fun a c1 c2 ha p1 p2 => ?_⟩, fun a1 a2 c ha1 ha2 p1 p2 => ?_⟩
  · obtain ⟨b, hbB, hfab⟩ := hf.1.1 a ha
    obtain ⟨c, hcC, hgbc⟩ := hg.1.1 b hbB
    exact ⟨c, hcC, (hh a c).mpr ⟨ha, (hφ a c).mpr ⟨b, hbB, hfab, hgbc⟩⟩⟩
  · obtain ⟨b1, hb1, h1', g1'⟩ := (hφ a c1).mp ((hh a c1).mp p1).2
    obtain ⟨b2, _, h2', g2'⟩ := (hφ a c2).mp ((hh a c2).mp p2).2
    have hbb := hf.1.2 a b1 b2 ha h1' h2'
    subst hbb
    exact hg.1.2 b1 c1 c2 hb1 g1' g2'
  · obtain ⟨b1, hb1, h1', g1'⟩ := (hφ a1 c).mp ((hh a1 c).mp p1).2
    obtain ⟨b2, hb2, h2', g2'⟩ := (hφ a2 c).mp ((hh a2 c).mp p2).2
    have hbb := hg.2 b1 b2 c hb1 hb2 g1' g2'
    subst hbb
    exact hf.2 a1 a2 b1 ha1 ha2 h1' h2'

/-- Pigeonhole principle on `ω`: for every `k ∈ ω`, `k + 1` does not inject into `k`. -/
private lemma omega_pigeonhole {w : M} (hw : IsOmegaZ w) :
    ∀ k : M, MemZ k w → ∀ s : M, IsSuccZ s k → ¬ InjectsZ s k := by
  let φ : SFormula := all 20 (isSucc 20 0 ⟹ ∼(injects 20 0))
  have hSafe : Safe φ :=
    safe_all (safe_imp (safe_isSucc (Or.inl (by omega)) (Or.inl (by omega)))
      (safe_not (safe_injects (Or.inl (by omega)) (Or.inl (by omega)))))
  have hφ : ∀ k : M, Formula.Realize φ (Function.update (fun _ => w) 0 k) ↔
      ∀ s : M, IsSuccZ s k → ¬ InjectsZ s k := fun k => by
    simp only [φ, realize_all, Formula.realize_imp, Formula.realize_not,
      r_isSucc (s := 20) (z := 0) _ (by omega) (by omega),
      r_injects (x := 20) (y := 0) _ (Or.inl (by omega)) (Or.inl (by omega))]
    simp
  intro k hkw
  refine (hφ k).mp (omega_ind hM hw φ hSafe (fun _ => w) ?_ ?_ k hkw)
  · intro e he
    refine (hφ e).mpr fun s hs ⟨f, ⟨hf1, _⟩, _⟩ => ?_
    obtain ⟨b, hbe, _⟩ := hf1 e ((hs e).mpr (Or.inr rfl))
    exact he b hbe
  · intro n s hnw hs ih
    have ih' := (hφ n).mp ih
    refine (hφ s).mpr fun t ht ⟨f, hf⟩ => ?_
    -- `f : t ↪ s`, where `t = s ∪ {s}` and `s = n ∪ {n}`.
    -- Let `b = f(s) ∈ s`. Construct `g : s ↪ n` by swapping `n` with `b` if `n` is hit!
    obtain ⟨b, hbs, hf_sb⟩ := hf.1.1 s ((ht s).mpr (Or.inr rfl))
    by_cases hbn : b = n
    · -- `f(s) = n`, so for every `a ∈ s`, `f(a) ≠ n`, hence `f(a) ∈ n`!
      refine ih' s hs ⟨f, ⟨fun a has => ?_, fun a b1 b2 has =>
        hf.1.2 a b1 b2 ((ht a).mpr (Or.inl has))⟩,
        fun a1 a2 c h1 h2 => hf.2 a1 a2 c ((ht a1).mpr (Or.inl h1)) ((ht a2).mpr (Or.inl h2))⟩
      obtain ⟨y, hys, hfay⟩ := hf.1.1 a ((ht a).mpr (Or.inl has))
      rcases (hs y).mp hys with hyn | hyn_eq
      · exact ⟨y, hyn, hfay⟩
      · exfalso
        rw [hyn_eq] at hfay
        have h_as : a = s := hf.2 a s n ((ht a).mpr (Or.inl has))
          ((ht s).mpr (Or.inr rfl)) hfay (hbn ▸ hf_sb)
        rw [h_as] at has
        exact mem_irrefl hM s has
    · -- `b ∈ n` (since `b ∈ s = n ∪ {n}` and `b ≠ n`).
      have hbn_mem : MemZ b n := ((hs b).mp hbs).resolve_right hbn
      -- Build `g : s → n` sending `a` to `b` if `f(a) = n`, else `f(a)`.
      let stepF : SFormula := (pairIn 2 0 3 ⊓ eq 1 4) ⊔ (∼(pairIn 2 0 3) ⊓ pairIn 2 0 1)
      have hSafeStep : Safe stepF :=
        safe_sup
          (safe_inf (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
            (safe_eq (Or.inl (by omega)) (Or.inl (by omega))))
          (safe_inf (safe_not (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
            (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      let v : ℕ → M := Function.update (Function.update (Function.update (fun _ => w) 2 f) 3 n) 4 b
      have hstep : ∀ a y : M, Formula.Realize stepF (Function.update (Function.update v 0 a) 1 y) ↔
          (PairInZ f a n ∧ y = b) ∨ (¬ PairInZ f a n ∧ PairInZ f a y) := fun a y => by
        simp only [stepF, Formula.realize_sup, Formula.realize_inf, Formula.realize_not, realize_eq,
          r_pairIn (f := 2) (a := 0) (b := 3) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
          r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
        simp [v]
      obtain ⟨g, _, hg⟩ := ax_graph hM stepF hSafeStep s v fun a has => by
        by_cases hfan : PairInZ f a n
        · refine ⟨b, (hstep a b).mpr (Or.inl ⟨hfan, rfl⟩), fun y hy => ?_⟩
          rcases (hstep a y).mp hy with ⟨_, rfl⟩ | ⟨hnot, _⟩
          · rfl
          · exact absurd hfan hnot
        · obtain ⟨y, _, hfay⟩ := hf.1.1 a ((ht a).mpr (Or.inl has))
          refine ⟨y, (hstep a y).mpr (Or.inr ⟨hfan, hfay⟩), fun y' hy' => ?_⟩
          rcases (hstep a y').mp hy' with ⟨hfan', _⟩ | ⟨_, hfay'⟩
          · exact absurd hfan' hfan
          · exact hf.1.2 a y' y ((ht a).mpr (Or.inl has)) hfay' hfay
      refine ih' s hs ⟨g, ⟨fun a has => ?_, fun a y1 y2 has p1 p2 => ?_⟩,
        fun a1 a2 y ha1 ha2 p1 p2 => ?_⟩
      · by_cases hfan : PairInZ f a n
        · exact ⟨b, hbn_mem, (hg a b).mpr ⟨has, (hstep a b).mpr (Or.inl ⟨hfan, rfl⟩)⟩⟩
        · obtain ⟨y, hys, hfay⟩ := hf.1.1 a ((ht a).mpr (Or.inl has))
          have hyn : MemZ y n := ((hs y).mp hys).resolve_right fun h => hfan (h ▸ hfay)
          exact ⟨y, hyn, (hg a y).mpr ⟨has, (hstep a y).mpr (Or.inr ⟨hfan, hfay⟩)⟩⟩
      · rcases (hstep a y1).mp ((hg a y1).mp p1).2 with ⟨h1, rfl⟩ | ⟨h1, hf1⟩
        · rcases (hstep a y2).mp ((hg a y2).mp p2).2 with ⟨_, rfl⟩ | ⟨h2, _⟩
          · rfl
          · exact absurd h1 h2
        · rcases (hstep a y2).mp ((hg a y2).mp p2).2 with ⟨h2, _⟩ | ⟨_, hf2⟩
          · exact absurd h2 h1
          · exact hf.1.2 a y1 y2 ((ht a).mpr (Or.inl has)) hf1 hf2
      · rcases (hstep a1 y).mp ((hg a1 y).mp p1).2 with ⟨h1, hyb⟩ | ⟨_, hf1⟩
        · rw [hyb] at p2
          rcases (hstep a2 b).mp ((hg a2 b).mp p2).2 with ⟨h2, _⟩ | ⟨_, hf2⟩
          · exact hf.2 a1 a2 n ((ht a1).mpr (Or.inl ha1)) ((ht a2).mpr (Or.inl ha2)) h1 h2
          · exfalso
            have h_eq : a2 = s := hf.2 a2 s b ((ht a2).mpr (Or.inl ha2))
              ((ht s).mpr (Or.inr rfl)) hf2 hf_sb
            rw [h_eq] at ha2
            exact mem_irrefl hM s ha2
        · rcases (hstep a2 y).mp ((hg a2 y).mp p2).2 with ⟨_, hyb⟩ | ⟨_, hf2⟩
          · exfalso
            rw [hyb] at hf1
            have h_eq : a1 = s := hf.2 a1 s b ((ht a1).mpr (Or.inl ha1))
              ((ht s).mpr (Or.inr rfl)) hf1 hf_sb
            rw [h_eq] at ha1
            exact mem_irrefl hM s ha1
          · exact hf.2 a1 a2 y ((ht a1).mpr (Or.inl ha1)) ((ht a2).mpr (Or.inl ha2)) hf1 hf2

private lemma omega_not_injects_nat {w : M} (hw : IsOmegaZ w) {k : M} (hkw : MemZ k w) :
    ¬ InjectsZ w k := by
  intro hinj
  obtain ⟨s, hs, hsw⟩ := hw.1.2 k hkw
  have hsub : SubZ s w := (omega_ord hM hw).1 s hsw
  exact omega_pigeonhole hM hw k hkw s hs (injects_sub_left hsub hinj)

/-- For every `n, m ∈ ω`, `n × m` injects into some `k ∈ ω`. -/
private lemma omega_prod_fin {w : M} (hw : IsOmegaZ w) :
    ∀ n m : M, MemZ n w → MemZ m w →
      ∀ P : M, (∀ p : M, MemZ p P ↔ ∃ a b : M, MemZ a n ∧ MemZ b m ∧ IsPairZ p a b) →
      ∃ k : M, MemZ k w ∧ InjectsZ P k := by
  -- First prove: if `A` injects into `k ∈ ω` and `B` injects into `l ∈ ω`, then `A ∪ B` injects into some `r ∈ ω`.
  have hadd : ∀ l : M, MemZ l w → ∀ k : M, MemZ k w →
      ∀ A B U : M, InjectsZ A k → InjectsZ B l →
        (∀ z : M, MemZ z U ↔ MemZ z A ∨ MemZ z B) →
        ∃ r : M, MemZ r w ∧ InjectsZ U r := by
    let φadd : SFormula := all 20 (mem 20 2 ⟹
      all 21 (all 22 (all 23 ((injects 21 20 ⊓ injects 22 0 ⊓
        all 24 (mem 24 23 ⇔ (mem 24 21 ⊔ mem 24 22))) ⟹
        ex 25 (mem 25 2 ⊓ injects 23 25)))))
    have hSafeAdd : Safe φadd :=
      safe_all (safe_imp (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))
        (safe_all (safe_all (safe_all (safe_imp
          (safe_inf (safe_inf (safe_injects (Or.inl (by omega)) (Or.inl (by omega)))
            (safe_injects (Or.inl (by omega)) (Or.inl (by omega))))
            (safe_all (safe_iff (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))
              (safe_sup (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))
                (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))))))
          (safe_ex (safe_inf (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))
            (safe_injects (Or.inl (by omega)) (Or.inl (by omega))))))))))
    let vw : ℕ → M := Function.update (fun _ => w) 2 w
    have hφadd : ∀ l : M, Formula.Realize φadd (Function.update vw 0 l) ↔
        ∀ k : M, MemZ k w → ∀ A B U : M, InjectsZ A k → InjectsZ B l →
          (∀ z : M, MemZ z U ↔ MemZ z A ∨ MemZ z B) →
          ∃ r : M, MemZ r w ∧ InjectsZ U r := fun l => by
      simp only [φadd, realize_all, realize_ex, Formula.realize_imp, Formula.realize_inf,
        Formula.realize_iff, Formula.realize_sup, realize_mem,
        r_injects (x := 21) (y := 20) _ (Or.inl (by omega)) (Or.inl (by omega)),
        r_injects (x := 22) (y := 0) _ (Or.inl (by omega)) (Or.inl (by omega)),
        r_injects (x := 23) (y := 25) _ (Or.inl (by omega)) (Or.inl (by omega))]
      simp only [vw, Function.update_self,
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 0),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 20),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 21),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 22),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 23),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 25),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 21),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 22),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 23),
        Function.update_of_ne (by omega : (20 : ℕ) ≠ 21),
        Function.update_of_ne (by omega : (20 : ℕ) ≠ 22),
        Function.update_of_ne (by omega : (20 : ℕ) ≠ 23),
        Function.update_of_ne (by omega : (21 : ℕ) ≠ 22),
        Function.update_of_ne (by omega : (21 : ℕ) ≠ 23),
        Function.update_of_ne (by omega : (21 : ℕ) ≠ 24),
        Function.update_of_ne (by omega : (22 : ℕ) ≠ 23),
        Function.update_of_ne (by omega : (22 : ℕ) ≠ 24),
        Function.update_of_ne (by omega : (23 : ℕ) ≠ 24),
        Function.update_of_ne (by omega : (23 : ℕ) ≠ 25)]
      constructor
      · intro h k hkw A B U hA hB hU
        exact h k hkw A B U ⟨⟨hA, hB⟩, hU⟩
      · intro h k hkw A B U ⟨⟨hA, hB⟩, hU⟩
        exact h k hkw A B U hA hB hU
    intro l hlw
    refine (hφadd l).mp (omega_ind hM hw φadd hSafeAdd vw ?_ ?_ l hlw)
    · intro e he
      refine (hφadd e).mpr fun k hkw A B U hA ⟨g, hg⟩ hU => ?_
      have hUsubA : SubZ U A := fun z hz => by
        rcases (hU z).mp hz with hzA | hzB
        · exact hzA
        · obtain ⟨y, hye, _⟩ := hg.1.1 z hzB
          exact absurd hye (he y)
      exact ⟨k, hkw, injects_sub_left hUsubA hA⟩
    · intro l s hlw hs ih
      have ih' := (hφadd l).mp ih
      refine (hφadd s).mpr fun k hkw A B U hA ⟨g, hg⟩ hU => ?_
      -- Split `B` into `B₀ = {b ∈ B | g(b) ∈ l}` and the (at most one) `b* ∈ B` with `g(b*) = l`.
      let b0F : SFormula := ex 30 (mem 30 2 ⊓ pairIn 3 0 30)
      have hSafeB0 : Safe b0F :=
        safe_ex (safe_inf (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))
          (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      let vb0 : ℕ → M := Function.update (Function.update (fun _ => w) 2 l) 3 g
      obtain ⟨B₀, hB₀⟩ := ax_sep hM b0F 0 (by omega) hSafeB0 B vb0
      have hB₀spec : ∀ b : M, MemZ b B₀ ↔ MemZ b B ∧ ∃ y : M, MemZ y l ∧ PairInZ g b y := fun b => by
        rw [hB₀ b]
        simp only [b0F, realize_ex, Formula.realize_inf, realize_mem,
          r_pairIn (f := 3) (a := 0) (b := 30) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
        simp [vb0]
      have hB₀inj : InjectsZ B₀ l := ⟨g, ⟨fun b hb => ((hB₀spec b).mp hb).2,
        fun b y1 y2 hb => hg.1.2 b y1 y2 ((hB₀spec b).mp hb).1⟩,
        fun b1 b2 y h1 h2 => hg.2 b1 b2 y ((hB₀spec b1).mp h1).1 ((hB₀spec b2).mp h2).1⟩
      obtain ⟨U₀, hU₀⟩ := exists_bunion hM A B₀
      obtain ⟨r, hrw, ⟨f, hf⟩⟩ := ih' k hkw A B₀ U₀ hA hB₀inj hU₀
      obtain ⟨sr, hsr, hsrw⟩ := hw.1.2 r hrw
      -- Extend `f : U₀ ↪ r` to `U → sr` by sending anything in `U \ U₀` to `r`!
      -- Note: any two `z₁, z₂ ∈ U \ U₀` must both be in `B \ B₀`, so `g(z₁) = l = g(z₂)`, so `z₁ = z₂`!
      let extF : SFormula := (mem 0 2 ⊓ pairIn 3 0 1) ⊔ (∼(mem 0 2) ⊓ eq 1 4)
      have hSafeExt : Safe extF :=
        safe_sup
          (safe_inf (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))
            (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
          (safe_inf (safe_not (safe_mem (Or.inl (by omega)) (Or.inl (by omega))))
            (safe_eq (Or.inl (by omega)) (Or.inl (by omega))))
      let vext : ℕ → M := Function.update (Function.update (Function.update (fun _ => w) 2 U₀) 3 f) 4 r
      have hext : ∀ z y : M, Formula.Realize extF (Function.update (Function.update vext 0 z) 1 y) ↔
          (MemZ z U₀ ∧ PairInZ f z y) ∨ (¬ MemZ z U₀ ∧ y = r) := fun z y => by
        simp only [extF, Formula.realize_sup, Formula.realize_inf, Formula.realize_not,
          realize_mem, realize_eq,
          r_pairIn (f := 3) (a := 0) (b := 1) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
        simp [vext]
      obtain ⟨f', _, hf'⟩ := ax_graph hM extF hSafeExt U vext fun z _ => by
        by_cases hz : MemZ z U₀
        · obtain ⟨y, _, hfzy⟩ := hf.1.1 z hz
          refine ⟨y, (hext z y).mpr (Or.inl ⟨hz, hfzy⟩), fun y' hy' => ?_⟩
          rcases (hext z y').mp hy' with ⟨_, hfzy'⟩ | ⟨hnot, _⟩
          · exact hf.1.2 z y' y hz hfzy' hfzy
          · exact absurd hz hnot
        · refine ⟨r, (hext z r).mpr (Or.inr ⟨hz, rfl⟩), fun y' hy' => ?_⟩
          rcases (hext z y').mp hy' with ⟨hz', _⟩ | ⟨_, rfl⟩
          · exact absurd hz' hz
          · rfl
      have hnotU0_g : ∀ z : M, MemZ z U → ¬ MemZ z U₀ → MemZ z B ∧ PairInZ g z l := by
        intro z hzU hzU0
        have hzB : MemZ z B := ((hU z).mp hzU).resolve_left fun hzA => hzU0 ((hU₀ z).mpr (Or.inl hzA))
        obtain ⟨y, hys, hgzy⟩ := hg.1.1 z hzB
        rcases (hs y).mp hys with hyl | rfl
        · exact absurd ((hU₀ z).mpr (Or.inr ((hB₀spec z).mpr ⟨hzB, y, hyl, hgzy⟩))) hzU0
        · exact ⟨hzB, hgzy⟩
      refine ⟨sr, hsrw, f', ⟨fun z hzU => ?_, fun z y1 y2 hzU p1 p2 => ?_⟩,
        fun z1 z2 y hz1 hz2 p1 p2 => ?_⟩
      · by_cases hz : MemZ z U₀
        · obtain ⟨y, hyr, hfzy⟩ := hf.1.1 z hz
          exact ⟨y, (hsr y).mpr (Or.inl hyr), (hf' z y).mpr ⟨hzU, (hext z y).mpr (Or.inl ⟨hz, hfzy⟩)⟩⟩
        · exact ⟨r, (hsr r).mpr (Or.inr rfl), (hf' z r).mpr ⟨hzU, (hext z r).mpr (Or.inr ⟨hz, rfl⟩)⟩⟩
      · rcases (hext z y1).mp ((hf' z y1).mp p1).2 with ⟨h1, hf1⟩ | ⟨h1, rfl⟩
        · rcases (hext z y2).mp ((hf' z y2).mp p2).2 with ⟨_, hf2⟩ | ⟨h2, _⟩
          · exact hf.1.2 z y1 y2 h1 hf1 hf2
          · exact absurd h1 h2
        · rcases (hext z y2).mp ((hf' z y2).mp p2).2 with ⟨h2, _⟩ | ⟨_, rfl⟩
          · exact absurd h2 h1
          · rfl
      · rcases (hext z1 y).mp ((hf' z1 y).mp p1).2 with ⟨h1, hf1⟩ | ⟨h1, hyr_eq⟩
        · rcases (hext z2 y).mp ((hf' z2 y).mp p2).2 with ⟨h2, hf2⟩ | ⟨_, hyr_eq⟩
          · exact hf.2 z1 z2 y h1 h2 hf1 hf2
          · rw [hyr_eq] at hf1
            obtain ⟨y', hy'r, hf1'⟩ := hf.1.1 z1 h1
            have hyr : r = y' := hf.1.2 z1 r y' h1 hf1 hf1'
            exact absurd (hyr ▸ hy'r) (mem_irrefl hM r)
        · rw [hyr_eq] at p2
          rcases (hext z2 r).mp ((hf' z2 r).mp p2).2 with ⟨h2, hf2⟩ | ⟨h2, _⟩
          · obtain ⟨y', hy'r, hf2'⟩ := hf.1.1 z2 h2
            have hyr : r = y' := hf.1.2 z2 r y' h2 hf2 hf2'
            exact absurd (hyr ▸ hy'r) (mem_irrefl hM r)
          · obtain ⟨hz1B, hg1⟩ := hnotU0_g z1 hz1 h1
            obtain ⟨hz2B, hg2⟩ := hnotU0_g z2 hz2 h2
            exact hg.2 z1 z2 l hz1B hz2B hg1 hg2
  -- Now prove `∀ m ∈ ω, ∀ n ∈ ω, n × m` injects into some `k ∈ ω` by induction on `m`!
  intro n m hnw hmw P hP
  let φmul : SFormula := all 20 (mem 20 2 ⟹
    all 21 (all 22 (mem 22 21 ⇔ ex 23 (ex 24 (mem 23 20 ⊓ mem 24 0 ⊓ isPair 22 23 24))) ⟹
      ex 25 (mem 25 2 ⊓ injects 21 25)))
  have hSafeMul : Safe φmul :=
    safe_all (safe_imp (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))
      (safe_all (safe_imp
        (safe_all (safe_iff (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))
          (safe_ex (safe_ex (safe_inf (safe_inf (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))
            (safe_mem (Or.inl (by omega)) (Or.inl (by omega))))
            (safe_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))))))
        (safe_ex (safe_inf (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))
          (safe_injects (Or.inl (by omega)) (Or.inl (by omega))))))))
  let vw : ℕ → M := Function.update (fun _ => w) 2 w
  have hφmul : ∀ m : M, Formula.Realize φmul (Function.update vw 0 m) ↔
      ∀ n : M, MemZ n w →
        ∀ P : M, (∀ p : M, MemZ p P ↔ ∃ a b : M, MemZ a n ∧ MemZ b m ∧ IsPairZ p a b) →
        ∃ k : M, MemZ k w ∧ InjectsZ P k := fun m => by
    simp only [φmul, realize_all, realize_ex, Formula.realize_imp, Formula.realize_inf,
      Formula.realize_iff, realize_mem,
      r_isPair (z := 22) (a := 23) (b := 24) _ (by omega)
        ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
      r_injects (x := 21) (y := 25) _ (Or.inl (by omega)) (Or.inl (by omega))]
    simp only [vw, Function.update_self,
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 0),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 21),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 25),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 21),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 22),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 23),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 24),
      Function.update_of_ne (by omega : (20 : ℕ) ≠ 21),
      Function.update_of_ne (by omega : (20 : ℕ) ≠ 22),
      Function.update_of_ne (by omega : (20 : ℕ) ≠ 23),
      Function.update_of_ne (by omega : (20 : ℕ) ≠ 24),
      Function.update_of_ne (by omega : (21 : ℕ) ≠ 22),
      Function.update_of_ne (by omega : (21 : ℕ) ≠ 25),
      Function.update_of_ne (by omega : (22 : ℕ) ≠ 23),
      Function.update_of_ne (by omega : (22 : ℕ) ≠ 24),
      Function.update_of_ne (by omega : (23 : ℕ) ≠ 24), and_assoc]
  refine (hφmul m).mp (omega_ind hM hw φmul hSafeMul vw ?_ ?_ m hmw) n hnw P hP
  · intro e he
    refine (hφmul e).mpr fun n _ P hP => ?_
    obtain ⟨e', he', he'w⟩ := hw.1.1
    refine ⟨e', he'w, e', ⟨fun p hp => ?_, fun p _ _ hp => ?_⟩, fun p _ _ hp => ?_⟩
    · obtain ⟨_, b, _, hbe, _⟩ := (hP p).mp hp; exact absurd hbe (he b)
    · obtain ⟨_, b, _, hbe, _⟩ := (hP p).mp hp; exact absurd hbe (he b)
    · obtain ⟨_, b, _, hbe, _⟩ := (hP p).mp hp; exact absurd hbe (he b)
  · intro m s hmw hs ih
    have ih' := (hφmul m).mp ih
    refine (hφmul s).mpr fun n hnw P hP => ?_
    obtain ⟨Pm, hPm⟩ := exists_cartProd hM n m
    obtain ⟨k, hkw, hPminj⟩ := ih' n hnw Pm hPm
    obtain ⟨sm, hsm⟩ := exists_sing hM m
    obtain ⟨Pl, hPl⟩ := exists_cartProd hM n sm
    -- `Pl = n × {m}` injects into `n` via first projection!
    let fstF : SFormula := isPair 0 1 2
    have hSafeFst : Safe fstF :=
      safe_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    let vm : ℕ → M := Function.update (fun _ => m) 2 m
    have hfst : ∀ p a : M, Formula.Realize fstF (Function.update (Function.update vm 0 p) 1 a) ↔
        IsPairZ p a m := fun p a => by
      simp only [fstF, vm, r_isPair (z := 0) (a := 1) (b := 2) _ (by omega)
        ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
        Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 1),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 1),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 0)]
    obtain ⟨proj, _, hproj⟩ := ax_graph hM fstF hSafeFst Pl vm fun p hp => by
      obtain ⟨a, b, _, hbsm, hpair⟩ := (hPl p).mp hp
      have hbm : b = m := (hsm b).mp hbsm
      rw [hbm] at hpair
      refine ⟨a, (hfst p a).mpr hpair, fun a' ha' => (kpair_inj hM ((hfst p a').mp ha') hpair).1⟩
    have hPlinj : InjectsZ Pl n := by
      refine ⟨proj, ⟨fun p hp => ?_, fun p a1 a2 _ p1 p2 => ?_⟩, fun p1 p2 a _ _ q1 q2 => ?_⟩
      · obtain ⟨a, b, han, hbsm, hpair⟩ := (hPl p).mp hp
        have hbm : b = m := (hsm b).mp hbsm
        rw [hbm] at hpair
        exact ⟨a, han, (hproj p a).mpr ⟨hp, (hfst p a).mpr hpair⟩⟩
      · exact (kpair_inj hM ((hfst p a1).mp ((hproj p a1).mp p1).2)
          ((hfst p a2).mp ((hproj p a2).mp p2).2)).1
      · exact kpair_unique hM ((hfst p1 a).mp ((hproj p1 a).mp q1).2)
          ((hfst p2 a).mp ((hproj p2 a).mp q2).2)
    have hPunion : ∀ p : M, MemZ p P ↔ MemZ p Pm ∨ MemZ p Pl := fun p => by
      rw [hP p, hPm p, hPl p]
      constructor
      · rintro ⟨a, b, han, hbs, hpair⟩
        rcases (hs b).mp hbs with hbm | rfl
        · exact Or.inl ⟨a, b, han, hbm, hpair⟩
        · exact Or.inr ⟨a, b, han, (hsm b).mpr rfl, hpair⟩
      · rintro (⟨a, b, han, hbm, hpair⟩ | ⟨a, b, han, hbsm, hpair⟩)
        · exact ⟨a, b, han, (hs b).mpr (Or.inl hbm), hpair⟩
        · rw [(hsm b).mp hbsm] at hpair
          exact ⟨a, m, han, (hs m).mpr (Or.inr rfl), hpair⟩
    exact hadd n hnw k hkw Pm Pl P hPminj hPlinj hPunion

/-- Generic recursion on `ω` in `ZF`: given a `Safe` functional step formula `φ(0, 1)` (whose
parameters live in `v`) and a starting value `a₀`, there exists a function `f : ω → M`
with `f(∅) = a₀` and `∀ n ∈ ω, φ(f(n), f(n+1))`. -/
private lemma omega_rec {w : M} (hw : IsOmegaZ w) (φ : SFormula) (hSafe : Safe φ)
    (v : ℕ → M) (a₀ : M)
    (hstep : ∀ x : M, ∃ y : M, Formula.Realize φ (Function.update (Function.update v 0 x) 1 y) ∧
      ∀ y' : M, Formula.Realize φ (Function.update (Function.update v 0 x) 1 y') → y' = y) :
    ∃ f : M,
      (∀ n : M, MemZ n w → ∃ y : M, PairInZ f n y) ∧
      (∀ n y₁ y₂ : M, MemZ n w → PairInZ f n y₁ → PairInZ f n y₂ → y₁ = y₂) ∧
      (∀ e : M, IsEmpZ e → PairInZ f e a₀) ∧
      (∀ n s y₁ y₂ : M, MemZ n w → IsSuccZ s n → PairInZ f n y₁ → PairInZ f s y₂ →
        Formula.Realize φ (Function.update (Function.update v 0 y₁) 1 y₂)) := by
  let k := max 2100 (φ.freeVarFinset.sup id + 1)
  have hk_not_fv : ∀ m, k ≤ m → m ∉ φ.freeVarFinset := fun m hm hmem => by
    have := Finset.le_sup (f := id) hmem; dsimp [id] at this; omega
  -- Param `k` holds `a₀`. Bound vars `k+1 .. k+9`.
  -- `approxF(0=n, 1=g)` says `g` is a finite approximation of length `n+1`:
  -- every element of `g` is a pair `(i, y)` with `i ∈ n+1`; total & single-valued on `n+1`;
  -- `g(∅) = a₀`; and for `i ∈ n`, `φ(g(i), g(i+1))`.
  let gφ : ℕ → ℕ := fun r => if r = 0 then k + 6 else if r = 1 then k + 7 else r
  have hgφSafe : ∀ a, SafeVar a → SafeVar (gφ a) := fun a ha => by
    dsimp [gφ]; split_ifs <;> [exact Or.inr (by omega); exact Or.inr (by omega); exact ha]
  let approxF : SFormula :=
    ex (k + 1) (isSucc (k + 1) 0 ⊓
      all (k + 2) (mem (k + 2) 1 ⟹ ex (k + 3) (mem (k + 3) (k + 1) ⊓ ex (k + 4) (isPair (k + 2) (k + 3) (k + 4)))) ⊓
      all (k + 3) (mem (k + 3) (k + 1) ⟹ ex (k + 4) (pairIn 1 (k + 3) (k + 4))) ⊓
      all (k + 3) (all (k + 4) (all (k + 5) ((pairIn 1 (k + 3) (k + 4) ⊓ pairIn 1 (k + 3) (k + 5)) ⟹ eq (k + 4) (k + 5)))) ⊓
      all (k + 8) (isEmpty (k + 8) ⟹ pairIn 1 (k + 8) k) ⊓
      all (k + 3) (all (k + 9) (all (k + 6) (all (k + 7)
        ((mem (k + 3) 0 ⊓ isSucc (k + 9) (k + 3) ⊓ pairIn 1 (k + 3) (k + 6) ⊓ pairIn 1 (k + 9) (k + 7)) ⟹
          Formula.relabel gφ φ)))))
  have hSafeApprox : Safe approxF :=
    safe_ex (safe_inf (safe_inf (safe_inf (safe_inf (safe_inf
      (safe_isSucc (Or.inr (by omega)) (Or.inl (by omega)))
      (safe_all (safe_imp (safe_mem (Or.inr (by omega)) (Or.inl (by omega)))
        (safe_ex (safe_inf (safe_mem (Or.inr (by omega)) (Or.inr (by omega)))
          (safe_ex (safe_isPair (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)))))))))
      (safe_all (safe_imp (safe_mem (Or.inr (by omega)) (Or.inr (by omega)))
        (safe_ex (safe_pairIn (Or.inl (by omega)) (Or.inr (by omega)) (Or.inr (by omega)))))))
      (safe_all (safe_all (safe_all (safe_imp
        (safe_inf (safe_pairIn (Or.inl (by omega)) (Or.inr (by omega)) (Or.inr (by omega)))
          (safe_pairIn (Or.inl (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))
        (safe_eq (Or.inr (by omega)) (Or.inr (by omega))))))))
      (safe_all (safe_imp (safe_isEmpty (Or.inr (by omega)))
        (safe_pairIn (Or.inl (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))))
      (safe_all (safe_all (safe_all (safe_all (safe_imp
        (safe_inf (safe_inf (safe_inf (safe_mem (Or.inr (by omega)) (Or.inl (by omega)))
          (safe_isSucc (Or.inr (by omega)) (Or.inr (by omega))))
          (safe_pairIn (Or.inl (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))
          (safe_pairIn (Or.inl (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))
        (safe_relabel hSafe hgφSafe)))))))
  let va : ℕ → M := Function.update v k a₀
  let IsApprox (n g : M) : Prop :=
    ∃ s : M, IsSuccZ s n ∧
      (∀ p : M, MemZ p g → ∃ i : M, MemZ i s ∧ ∃ y : M, IsPairZ p i y) ∧
      (∀ i : M, MemZ i s → ∃ y : M, PairInZ g i y) ∧
      (∀ i y₁ y₂ : M, PairInZ g i y₁ → PairInZ g i y₂ → y₁ = y₂) ∧
      (∀ e : M, IsEmpZ e → PairInZ g e a₀) ∧
      (∀ i i' y₁ y₂ : M, MemZ i n → IsSuccZ i' i → PairInZ g i y₁ → PairInZ g i' y₂ →
        Formula.Realize φ (Function.update (Function.update v 0 y₁) 1 y₂))
  have happrox : ∀ n g : M, Formula.Realize approxF (Function.update (Function.update va 0 n) 1 g) ↔
      IsApprox n g := by
    intro n g
    simp only [approxF, IsApprox, realize_ex, realize_all, Formula.realize_inf,
      Formula.realize_imp, realize_mem, realize_eq, Formula.realize_relabel,
      r_isSucc (s := k + 1) (z := 0) _ (by omega) (by omega),
      r_isPair (z := k + 2) (a := k + 3) (b := k + 4) _ (by omega)
        ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
      r_pairIn (f := 1) (a := k + 3) (b := k + 4) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_pairIn (f := 1) (a := k + 3) (b := k + 5) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_isEmpty (x := k + 8) _ (by omega),
      r_pairIn (f := 1) (a := k + 8) (b := k) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_isSucc (s := k + 9) (z := k + 3) _ (by omega) (by omega),
      r_pairIn (f := 1) (a := k + 3) (b := k + 6) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_pairIn (f := 1) (a := k + 9) (b := k + 7) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
    refine exists_congr fun s => ?_
    have hphi_rw : ∀ i i' y₁ y₂ : M,
        Formula.Realize φ
          (Function.update (Function.update (Function.update (Function.update
            (Function.update (Function.update (Function.update va 0 n) 1 g) (k + 1) s)
            (k + 3) i) (k + 9) i') (k + 6) y₁) (k + 7) y₂ ∘ gφ) ↔
        Formula.Realize φ (Function.update (Function.update v 0 y₁) 1 y₂) := by
      intro i i' y₁ y₂
      refine realize_congr_freeVar fun r hr => ?_
      have hrk : ∀ m, k ≤ m → r ≠ m := fun m hm h => hk_not_fv m hm (h ▸ hr)
      dsimp [Function.comp, gφ, va]
      by_cases hr0 : r = 0
      · subst hr0; simp
      · by_cases hr1 : r = 1
        · subst hr1; simp
        · simp [hr0, hr1, hrk k (by omega), hrk (k + 1) (by omega),
            hrk (k + 3) (by omega), hrk (k + 6) (by omega), hrk (k + 7) (by omega),
            hrk (k + 9) (by omega)]
    simp only [va, Function.update_self,
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 1),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ k + 1),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ k + 3),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ k + 6),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ k + 7),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ k + 9),
      Function.update_of_ne (by omega : (1 : ℕ) ≠ k + 1),
      Function.update_of_ne (by omega : (1 : ℕ) ≠ k + 2),
      Function.update_of_ne (by omega : (1 : ℕ) ≠ k + 3),
      Function.update_of_ne (by omega : (1 : ℕ) ≠ k + 4),
      Function.update_of_ne (by omega : (1 : ℕ) ≠ k + 5),
      Function.update_of_ne (by omega : (1 : ℕ) ≠ k + 6),
      Function.update_of_ne (by omega : (1 : ℕ) ≠ k + 7),
      Function.update_of_ne (by omega : (1 : ℕ) ≠ k + 8),
      Function.update_of_ne (by omega : (1 : ℕ) ≠ k + 9),
      Function.update_of_ne (by omega : k ≠ 0),
      Function.update_of_ne (by omega : k ≠ 1),
      Function.update_of_ne (by omega : k ≠ k + 1),
      Function.update_of_ne (by omega : k ≠ k + 8),
      Function.update_of_ne (by omega : k + 1 ≠ k + 2),
      Function.update_of_ne (by omega : k + 1 ≠ k + 3),
      Function.update_of_ne (by omega : k + 2 ≠ k + 3),
      Function.update_of_ne (by omega : k + 2 ≠ k + 4),
      Function.update_of_ne (by omega : k + 3 ≠ k + 4),
      Function.update_of_ne (by omega : k + 3 ≠ k + 5),
      Function.update_of_ne (by omega : k + 3 ≠ k + 6),
      Function.update_of_ne (by omega : k + 3 ≠ k + 7),
      Function.update_of_ne (by omega : k + 3 ≠ k + 9),
      Function.update_of_ne (by omega : k + 4 ≠ k + 5),
      Function.update_of_ne (by omega : k + 6 ≠ k + 7),
      Function.update_of_ne (by omega : k + 9 ≠ k + 6),
      Function.update_of_ne (by omega : k + 9 ≠ k + 7)]
    constructor
    · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
      refine ⟨h1, h2, h3, fun i y₁ y₂ p1 p2 => h4 i y₁ y₂ ⟨p1, p2⟩, h5,
        fun i i' y₁ y₂ hi hii' p1 p2 => (hphi_rw i i' y₁ y₂).mp (h6 i i' y₁ y₂ ⟨⟨⟨hi, hii'⟩, p1⟩, p2⟩)⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      refine ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, fun i y₁ y₂ ⟨p1, p2⟩ => h4 i y₁ y₂ p1 p2⟩, h5⟩,
        fun i i' y₁ y₂ ⟨⟨⟨hi, hii'⟩, p1⟩, p2⟩ => (hphi_rw i i' y₁ y₂).mpr (h6 i i' y₁ y₂ hi hii' p1 p2)⟩
  -- Agreement lemma: if `IsApprox n g₁` and `IsApprox m g₂`, they agree on `i ∈ (n+1) ∩ (m+1)`.
  have hagree : ∀ n m g₁ g₂ : M, MemZ n w → MemZ m w → IsApprox n g₁ → IsApprox m g₂ →
      ∀ i y₁ y₂ : M, MemZ i w → (MemZ i n ∨ i = n) → (MemZ i m ∨ i = m) →
        PairInZ g₁ i y₁ → PairInZ g₂ i y₂ → y₁ = y₂ := by
    intro n m g₁ g₂ hnw hmw hg₁ hg₂
    let agF : SFormula := all 20 (all 21
      ((pairIn 2 0 20 ⊓ pairIn 3 0 21) ⟹ eq 20 21))
    have hSafeAg : Safe agF :=
      safe_all (safe_all (safe_imp
        (safe_inf (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
          (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (safe_eq (Or.inl (by omega)) (Or.inl (by omega)))))
    let vag : ℕ → M := Function.update (Function.update (fun _ => w) 2 g₁) 3 g₂
    have hag : ∀ i : M, Formula.Realize agF (Function.update vag 0 i) ↔
        ∀ y₁ y₂ : M, PairInZ g₁ i y₁ → PairInZ g₂ i y₂ → y₁ = y₂ := fun i => by
      simp only [agF, realize_all, Formula.realize_imp, Formula.realize_inf, realize_eq,
        r_pairIn (f := 2) (a := 0) (b := 20) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_pairIn (f := 3) (a := 0) (b := 21) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
      simp [vag]
    intro i y₁ y₂ hiw hin him p1 p2
    refine (hag i).mp (omega_ind hM hw agF hSafeAg vag ?_ ?_ i hiw) y₁ y₂ p1 p2
    · intro e he
      refine (hag e).mpr fun y₁ y₂ p1' p2' => ?_
      obtain ⟨_, _, _, _, huniq1, he1, _⟩ := hg₁
      obtain ⟨_, _, _, _, huniq2, he2, _⟩ := hg₂
      exact (huniq1 e y₁ a₀ p1' (he1 e he)).trans (huniq2 e y₂ a₀ p2' (he2 e he)).symm
    · intro j s hjw hs ih
      have ih' := (hag j).mp ih
      refine (hag s).mpr fun y₁ y₂ p1' p2' => ?_
      obtain ⟨sn, hsn, hdom1, htot1, huniq1, _, hst1⟩ := hg₁
      obtain ⟨sm, hsm, hdom2, htot2, huniq2, _, hst2⟩ := hg₂
      -- If `PairInZ g₁ s y₁`, then `s ∈ sn`, so `j ∈ n`!
      obtain ⟨p, hp, hpg1⟩ := p1'
      obtain ⟨i1, hi1sn, y1', hp1'⟩ := hdom1 p hpg1
      obtain ⟨rfl, _⟩ := kpair_inj hM hp hp1'
      have hj_ord : IsOrdZ j := omega_mem_ord hM hw j hjw
      have hn_ord : IsOrdZ n := omega_mem_ord hM hw n hnw
      have hm_ord : IsOrdZ m := omega_mem_ord hM hw m hmw
      have hjn : MemZ j n := by
        rcases (hsn s).mp hi1sn with hsn' | rfl
        · exact hn_ord.1 s hsn' j ((hs j).mpr (Or.inr rfl))
        · exact (hs j).mpr (Or.inr rfl)
      obtain ⟨q, hq, hqg2⟩ := p2'
      obtain ⟨i2, hi2sm, y2', hq2'⟩ := hdom2 q hqg2
      obtain ⟨rfl, _⟩ := kpair_inj hM hq hq2'
      have hjm : MemZ j m := by
        rcases (hsm s).mp hi2sm with hsm' | rfl
        · exact hm_ord.1 s hsm' j ((hs j).mpr (Or.inr rfl))
        · exact (hs j).mpr (Or.inr rfl)
      obtain ⟨z₁, hz₁⟩ := htot1 j ((hsn j).mpr (Or.inl hjn))
      obtain ⟨z₂, hz₂⟩ := htot2 j ((hsm j).mpr (Or.inl hjm))
      have hz : z₁ = z₂ := ih' z₁ z₂ hz₁ hz₂
      subst hz
      have hφ1 := hst1 j s z₁ y₁ hjn hs hz₁ ⟨p, hp, hpg1⟩
      have hφ2 := hst2 j s z₁ y₂ hjm hs hz₂ ⟨q, hq, hqg2⟩
      obtain ⟨y₀, _, hy₀u⟩ := hstep z₁
      exact (hy₀u y₁ hφ1).trans (hy₀u y₂ hφ2).symm
  -- Existence and uniqueness of `g` for every `n ∈ ω` by `omega_ind`!
  have hex : ∀ n : M, MemZ n w → ∃ g : M, IsApprox n g := by
    let exF : SFormula := ex 1 approxF
    have hSafeEx : Safe exF := safe_ex hSafeApprox
    have hexF : ∀ n : M, Formula.Realize exF (Function.update va 0 n) ↔ ∃ g : M, IsApprox n g := fun n => by
      simp only [exF, realize_ex]
      exact exists_congr fun g => happrox n g
    intro n hnw
    refine (hexF n).mp (omega_ind hM hw exF hSafeEx va ?_ ?_ n hnw)
    · intro e he
      refine (hexF e).mpr ?_
      obtain ⟨se, hse⟩ := exists_succ hM e
      obtain ⟨p0, hp0⟩ := exists_kpair hM e a₀
      obtain ⟨g, hg⟩ := exists_sing hM p0
      refine ⟨g, se, hse, ?_, ?_, ?_, ?_, ?_⟩
      · intro p hpg
        rw [(hg p).mp hpg]
        exact ⟨e, (hse e).mpr (Or.inr rfl), a₀, hp0⟩
      · intro i hise
        rcases (hse i).mp hise with hie | rfl
        · exact absurd hie (he i)
        · exact ⟨a₀, p0, hp0, (hg p0).mpr rfl⟩
      · intro i y₁ y₂ ⟨p1, hp1, h1⟩ ⟨p2, hp2, h2⟩
        rw [(hg p1).mp h1] at hp1
        rw [(hg p2).mp h2] at hp2
        exact (kpair_inj hM hp1 hp2).2
      · intro e' he'
        rw [emp_unique hM he' he]
        exact ⟨p0, hp0, (hg p0).mpr rfl⟩
      · intro i _ _ _ hie; exact absurd hie (he i)
    · intro n s hnw hs ih
      obtain ⟨g, sn, hsn, hdom, htot, huniq, hemp, hst⟩ := (hexF n).mp ih
      have hs_eq : s = sn := ax_ext hM s sn fun z => by rw [hs z, hsn z]
      subst hs_eq
      obtain ⟨yn, hyn⟩ := htot n ((hsn n).mpr (Or.inr rfl))
      obtain ⟨ys, hφys, _⟩ := hstep yn
      obtain ⟨p_new, hp_new⟩ := exists_kpair hM s ys
      obtain ⟨sp, hsp⟩ := exists_sing hM p_new
      obtain ⟨g', hg'⟩ := exists_bunion hM g sp
      obtain ⟨ss, hss⟩ := exists_succ hM s
      have hne_s : ∀ i : M, MemZ i s → i ≠ s := fun i his h => mem_irrefl hM s (h ▸ his)
      refine (hexF s).mpr ⟨g', ss, hss, ?_, ?_, ?_, ?_, ?_⟩
      · intro p hpg'
        rcases (hg' p).mp hpg' with hpg | hpsp
        · obtain ⟨i, his, y, hp⟩ := hdom p hpg
          exact ⟨i, (hss i).mpr (Or.inl his), y, hp⟩
        · rw [(hsp p).mp hpsp]
          exact ⟨s, (hss s).mpr (Or.inr rfl), ys, hp_new⟩
      · intro i hiss
        rcases (hss i).mp hiss with his | rfl
        · obtain ⟨y, p, hp, hpg⟩ := htot i his
          exact ⟨y, p, hp, (hg' p).mpr (Or.inl hpg)⟩
        · exact ⟨ys, p_new, hp_new, (hg' p_new).mpr (Or.inr ((hsp p_new).mpr rfl))⟩
      · intro i y₁ y₂ ⟨p1, hp1, h1⟩ ⟨p2, hp2, h2⟩
        rcases (hg' p1).mp h1 with h1g | h1s <;> rcases (hg' p2).mp h2 with h2g | h2s
        · exact huniq i y₁ y₂ ⟨p1, hp1, h1g⟩ ⟨p2, hp2, h2g⟩
        · obtain ⟨i1, hi1s, _, hp1'⟩ := hdom p1 h1g
          have hi1 : i = i1 := (kpair_inj hM hp1 hp1').1
          rw [(hsp p2).mp h2s] at hp2
          exact absurd (hi1.symm.trans (kpair_inj hM hp2 hp_new).1) (hne_s i1 hi1s)
        · obtain ⟨i2, hi2s, _, hp2'⟩ := hdom p2 h2g
          have hi2 : i = i2 := (kpair_inj hM hp2 hp2').1
          rw [(hsp p1).mp h1s] at hp1
          exact absurd (hi2.symm.trans (kpair_inj hM hp1 hp_new).1) (hne_s i2 hi2s)
        · rw [(hsp p1).mp h1s] at hp1; rw [(hsp p2).mp h2s] at hp2
          exact (kpair_inj hM hp1 hp2).2
      · intro e he
        obtain ⟨p, hp, hpg⟩ := hemp e he
        exact ⟨p, hp, (hg' p).mpr (Or.inl hpg)⟩
      · intro i i' y₁ y₂ his hii' ⟨p1, hp1, h1⟩ ⟨p2, hp2, h2⟩
        have h1g : MemZ p1 g := ((hg' p1).mp h1).resolve_right fun h1s => by
          rw [(hsp p1).mp h1s] at hp1
          exact hne_s i his (kpair_inj hM hp1 hp_new).1
        rcases (hsn i).mp his with hin | hi_eq
        · have hi'_ne_s : i' ≠ s := by
            intro heq
            rw [heq] at hii'
            have hni' : MemZ n s := (hsn n).mpr (Or.inr rfl)
            rcases (hii' n).mp hni' with hni | hni_eq
            · exact mem_asymm hM hin hni
            · rw [hni_eq] at hin; exact mem_irrefl hM i hin
          have h2g : MemZ p2 g := ((hg' p2).mp h2).resolve_right fun h2s => by
            rw [(hsp p2).mp h2s] at hp2
            exact hi'_ne_s (kpair_inj hM hp2 hp_new).1
          exact hst i i' y₁ y₂ hin hii' ⟨p1, hp1, h1g⟩ ⟨p2, hp2, h2g⟩
        · rw [hi_eq] at hii' hp1
          have hi'_eq_s : i' = s := ax_ext hM i' s fun z => by rw [hii' z, hsn z]
          rw [hi'_eq_s] at hp2
          have hy1 : y₁ = yn := huniq n y₁ yn ⟨p1, hp1, h1g⟩ hyn
          have hy2 : y₂ = ys := by
            rcases (hg' p2).mp h2 with h2g | h2s
            · obtain ⟨i2, hi2s, _, hp2'⟩ := hdom p2 h2g
              exact absurd (kpair_inj hM hp2 hp2').1.symm (hne_s i2 hi2s)
            · rw [(hsp p2).mp h2s] at hp2
              exact (kpair_inj hM hp2 hp_new).2
          rw [hy1, hy2]
          exact hφys
  -- Uniqueness of `g` for each `n ∈ ω` (by `hagree` + `ax_ext`).
  have huniqApprox : ∀ n : M, MemZ n w →
      ∃ g : M, Formula.Realize approxF (Function.update (Function.update va 0 n) 1 g) ∧
        ∀ g' : M, Formula.Realize approxF (Function.update (Function.update va 0 n) 1 g') → g' = g := by
    intro n hnw
    obtain ⟨g, hg⟩ := hex n hnw
    refine ⟨g, (happrox n g).mpr hg, fun g' hg' => ?_⟩
    have hg'' := (happrox n g').mp hg'
    rcases hg with ⟨sn, hsn, hdom, htot, h1u, h1e, h1s⟩
    rcases hg'' with ⟨sn', hsn', hdom', htot', h2u, h2e, h2s⟩
    have hg_all : IsApprox n g := ⟨sn, hsn, hdom, htot, h1u, h1e, h1s⟩
    have hg''_all : IsApprox n g' := ⟨sn', hsn', hdom', htot', h2u, h2e, h2s⟩
    refine ax_ext hM g' g fun p => ?_
    constructor
    · intro hpg'
      obtain ⟨i, hisn', y, hp⟩ := hdom' p hpg'
      have hisn : MemZ i sn := (hsn i).mpr ((hsn' i).mp hisn')
      have hiw : MemZ i w := by
        rcases (hsn i).mp hisn with hin | rfl
        · exact (omega_ord hM hw).1 n hnw i hin
        · exact hnw
      obtain ⟨y', p', hp', hpg⟩ := htot i hisn
      have hy : y = y' := hagree n n g' g hnw hnw hg''_all hg_all i y y' hiw
        ((hsn' i).mp hisn') ((hsn i).mp hisn) ⟨p, hp, hpg'⟩ ⟨p', hp', hpg⟩
      subst hy
      rw [kpair_unique hM hp hp']
      exact hpg
    · intro hpg
      obtain ⟨i, hisn, y, hp⟩ := hdom p hpg
      have hisn' : MemZ i sn' := (hsn' i).mpr ((hsn i).mp hisn)
      have hiw : MemZ i w := by
        rcases (hsn i).mp hisn with hin | rfl
        · exact (omega_ord hM hw).1 n hnw i hin
        · exact hnw
      obtain ⟨y', p', hp', hpg'⟩ := htot' i hisn'
      have hy : y = y' := hagree n n g g' hnw hnw hg_all hg''_all i y y' hiw
        ((hsn i).mp hisn) ((hsn' i).mp hisn') ⟨p, hp, hpg⟩ ⟨p', hp', hpg'⟩
      subst hy
      rw [kpair_unique hM hp hp']
      exact hpg'
  -- Collect all approximations into `G = {g_n | n ∈ ω}` and take `f = ⋃ G`!
  obtain ⟨G, hG⟩ := ax_repl_exact hM approxF hSafeApprox w va huniqApprox
  obtain ⟨f, hf⟩ := ax_union hM G
  have hmem_f : ∀ n y : M, MemZ n w → PairInZ f n y →
      ∃ m g : M, MemZ m w ∧ IsApprox m g ∧ PairInZ g n y ∧ (MemZ n m ∨ n = m) := by
    intro n y _ ⟨p, hp, hpf⟩
    obtain ⟨g, hgG, hpg⟩ := (hf p).mp hpf
    obtain ⟨m, hmw, hmg⟩ := (hG g).mp hgG
    have hmg' := (happrox m g).mp hmg
    rcases hmg' with ⟨sm, hsm, hdom, htot, hu, he, hs⟩
    obtain ⟨i, hism, _, hp'⟩ := hdom p hpg
    obtain ⟨rfl, _⟩ := kpair_inj hM hp hp'
    exact ⟨m, g, hmw, ⟨sm, hsm, hdom, htot, hu, he, hs⟩, ⟨p, hp, hpg⟩, (hsm n).mp hism⟩
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro n hnw
    obtain ⟨g, hg, _⟩ := huniqApprox n hnw
    have hgG : MemZ g G := (hG g).mpr ⟨n, hnw, hg⟩
    obtain ⟨sn, hsn, _, htot, _, _, _⟩ := (happrox n g).mp hg
    obtain ⟨y, p, hp, hpg⟩ := htot n ((hsn n).mpr (Or.inr rfl))
    exact ⟨y, p, hp, (hf p).mpr ⟨g, hgG, hpg⟩⟩
  · intro n y₁ y₂ hnw p1 p2
    obtain ⟨m1, g1, hm1, hg1, hp1, hnm1⟩ := hmem_f n y₁ hnw p1
    obtain ⟨m2, g2, hm2, hg2, hp2, hnm2⟩ := hmem_f n y₂ hnw p2
    exact hagree m1 m2 g1 g2 hm1 hm2 hg1 hg2 n y₁ y₂ hnw hnm1 hnm2 hp1 hp2
  · intro e he
    obtain ⟨e', he', he'w⟩ := hw.1.1
    rw [emp_unique hM he he']
    obtain ⟨g, hg, _⟩ := huniqApprox e' he'w
    have hgG : MemZ g G := (hG g).mpr ⟨e', he'w, hg⟩
    obtain ⟨_, _, _, _, _, hemp, _⟩ := (happrox e' g).mp hg
    obtain ⟨p, hp, hpg⟩ := hemp e' he'
    exact ⟨p, hp, (hf p).mpr ⟨g, hgG, hpg⟩⟩
  · intro n s y₁ y₂ hnw hs p1 p2
    obtain ⟨s', hs', hs'w⟩ := hw.1.2 n hnw
    have hss' : s = s' := ax_ext hM s s' fun z => by rw [hs z, hs' z]
    subst hss'
    obtain ⟨g, hg, _⟩ := huniqApprox s hs'w
    have hg' := (happrox s g).mp hg
    rcases hg' with ⟨ss, hss, hdom, htot, hu, he, hst⟩
    have hg'_all : IsApprox s g := ⟨ss, hss, hdom, htot, hu, he, hst⟩
    obtain ⟨z₁, pz₁, hpz₁, hzg1⟩ := htot n ((hss n).mpr (Or.inl ((hs n).mpr (Or.inr rfl))))
    obtain ⟨z₂, pz₂, hpz₂, hzg2⟩ := htot s ((hss s).mpr (Or.inr rfl))
    obtain ⟨m1, g1, hm1, hg1, hp1, hnm1⟩ := hmem_f n y₁ hnw p1
    obtain ⟨m2, g2, hm2, hg2, hp2, hsm2⟩ := hmem_f s y₂ hs'w p2
    have hy1 : y₁ = z₁ := hagree m1 s g1 g hm1 hs'w hg1 hg'_all n y₁ z₁ hnw hnm1
      (Or.inl ((hs n).mpr (Or.inr rfl))) hp1 ⟨pz₁, hpz₁, hzg1⟩
    have hy2 : y₂ = z₂ := hagree m2 s g2 g hm2 hs'w hg2 hg'_all s y₂ z₂ hs'w hsm2
      (Or.inr rfl) hp2 ⟨pz₂, hpz₂, hzg2⟩
    rw [hy1, hy2]
    exact hst n s z₁ z₂ ((hs n).mpr (Or.inr rfl)) hs ⟨pz₁, hpz₁, hzg1⟩ ⟨pz₂, hpz₂, hzg2⟩

end Semantics

/-! ### Part 4: Well-order collapse, Hartogs' theorem, and Hessenberg's theorem -/

noncomputable section Formulas4

def isWOF (A R : ℕ) : SFormula :=
  all 2200 (mem 2200 A ⟹ ∼(pairIn R 2200 2200)) ⊓
  all 2200 (all 2201 (all 2202
    ((mem 2200 A ⊓ mem 2201 A ⊓ mem 2202 A ⊓ pairIn R 2200 2201 ⊓ pairIn R 2201 2202) ⟹
      pairIn R 2200 2202))) ⊓
  all 2200 (all 2201 ((mem 2200 A ⊓ mem 2201 A ⊓ ∼(eq 2200 2201)) ⟹
    (pairIn R 2200 2201 ⊔ pairIn R 2201 2200))) ⊓
  all 2203 ((subset 2203 A ⊓ ex 2204 (mem 2204 2203)) ⟹
    ex 2205 (mem 2205 2203 ⊓ all 2206 (mem 2206 2203 ⟹ ∼(pairIn R 2206 2205))))

def isGoodColF (f A R : ℕ) : SFormula :=
  all 2210 (mem 2210 f ⟹ ex 2211 (ex 2212 (mem 2211 A ⊓ isPair 2210 2211 2212))) ⊓
  all 2211 (all 2212 (all 2213 ((pairIn f 2211 2212 ⊓ pairIn f 2211 2213) ⟹ eq 2212 2213))) ⊓
  all 2211 (all 2214 ((mem 2211 A ⊓ mem 2214 A ⊓ pairIn R 2214 2211 ⊓ ex 2212 (pairIn f 2211 2212)) ⟹
    ex 2215 (pairIn f 2214 2215))) ⊓
  all 2211 (all 2212 ((mem 2211 A ⊓ pairIn f 2211 2212) ⟹
    all 2216 (mem 2216 2212 ⇔ ex 2214 (mem 2214 A ⊓ pairIn R 2214 2211 ⊓ pairIn f 2214 2216))))

def isIsoOrdF (θ A R : ℕ) : SFormula :=
  isOrdF θ ⊓
  ex 2220 (isInjection 2220 A θ ⊓
    all 2221 (mem 2221 θ ⟹ ex 2222 (mem 2222 A ⊓ pairIn 2220 2222 2221)) ⊓
    all 2222 (all 2223 (all 2224 (all 2225
      ((mem 2222 A ⊓ mem 2223 A ⊓ pairIn 2220 2222 2224 ⊓ pairIn 2220 2223 2225) ⟹
        (pairIn R 2222 2223 ⇔ mem 2224 2225))))))

def isCartProdF (P A B : ℕ) : SFormula :=
  all 2230 (mem 2230 P ⇔ ex 2231 (ex 2232 (mem 2231 A ⊓ mem 2232 B ⊓ isPair 2230 2231 2232)))

def isCardF (κ : ℕ) : SFormula :=
  isOrdF κ ⊓ all 2235 (mem 2235 κ ⟹ ∼(injects κ 2235))

private lemma safe_isWOF {A R : ℕ} (hA : SafeVar A) (hR : SafeVar R) : Safe (isWOF A R) :=
  safe_inf (safe_inf (safe_inf
    (safe_all (safe_imp (safe_mem (Or.inr (by omega)) hA)
      (safe_not (safe_pairIn hR (Or.inr (by omega)) (Or.inr (by omega))))))
    (safe_all (safe_all (safe_all (safe_imp
      (safe_inf (safe_inf (safe_inf (safe_inf (safe_mem (Or.inr (by omega)) hA)
        (safe_mem (Or.inr (by omega)) hA)) (safe_mem (Or.inr (by omega)) hA))
        (safe_pairIn hR (Or.inr (by omega)) (Or.inr (by omega))))
        (safe_pairIn hR (Or.inr (by omega)) (Or.inr (by omega))))
      (safe_pairIn hR (Or.inr (by omega)) (Or.inr (by omega))))))))
    (safe_all (safe_all (safe_imp
      (safe_inf (safe_inf (safe_mem (Or.inr (by omega)) hA) (safe_mem (Or.inr (by omega)) hA))
        (safe_not (safe_eq (Or.inr (by omega)) (Or.inr (by omega)))))
      (safe_sup (safe_pairIn hR (Or.inr (by omega)) (Or.inr (by omega)))
        (safe_pairIn hR (Or.inr (by omega)) (Or.inr (by omega))))))))
    (safe_all (safe_imp
      (safe_inf (safe_subset (Or.inr (by omega)) hA)
        (safe_ex (safe_mem (Or.inr (by omega)) (Or.inr (by omega)))))
      (safe_ex (safe_inf (safe_mem (Or.inr (by omega)) (Or.inr (by omega)))
        (safe_all (safe_imp (safe_mem (Or.inr (by omega)) (Or.inr (by omega)))
          (safe_not (safe_pairIn hR (Or.inr (by omega)) (Or.inr (by omega))))))))))

private lemma safe_isGoodColF {f A R : ℕ} (hf : SafeVar f) (hA : SafeVar A) (hR : SafeVar R) :
    Safe (isGoodColF f A R) :=
  safe_inf (safe_inf (safe_inf
    (safe_all (safe_imp (safe_mem (Or.inr (by omega)) hf)
      (safe_ex (safe_ex (safe_inf (safe_mem (Or.inr (by omega)) hA)
        (safe_isPair (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))))))
    (safe_all (safe_all (safe_all (safe_imp
      (safe_inf (safe_pairIn hf (Or.inr (by omega)) (Or.inr (by omega)))
        (safe_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))
      (safe_eq (Or.inr (by omega)) (Or.inr (by omega))))))))
    (safe_all (safe_all (safe_imp
      (safe_inf (safe_inf (safe_inf (safe_mem (Or.inr (by omega)) hA)
        (safe_mem (Or.inr (by omega)) hA))
        (safe_pairIn hR (Or.inr (by omega)) (Or.inr (by omega))))
        (safe_ex (safe_pairIn hf (Or.inr (by omega)) (Or.inr (by omega)))))
      (safe_ex (safe_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))))))
    (safe_all (safe_all (safe_imp
      (safe_inf (safe_mem (Or.inr (by omega)) hA)
        (safe_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))
      (safe_all (safe_iff (safe_mem (Or.inr (by omega)) (Or.inr (by omega)))
        (safe_ex (safe_inf (safe_inf (safe_mem (Or.inr (by omega)) hA)
          (safe_pairIn hR (Or.inr (by omega)) (Or.inr (by omega))))
          (safe_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))))))))

private lemma safe_isIsoOrdF {θ A R : ℕ} (hθ : SafeVar θ) (hA : SafeVar A) (hR : SafeVar R) :
    Safe (isIsoOrdF θ A R) :=
  safe_inf (safe_isOrdF hθ)
    (safe_ex (safe_inf (safe_inf
      (safe_isInjection (Or.inr (by omega)) hA hθ)
      (safe_all (safe_imp (safe_mem (Or.inr (by omega)) hθ)
        (safe_ex (safe_inf (safe_mem (Or.inr (by omega)) hA)
          (safe_pairIn (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))))))
      (safe_all (safe_all (safe_all (safe_all (safe_imp
        (safe_inf (safe_inf (safe_inf (safe_mem (Or.inr (by omega)) hA)
          (safe_mem (Or.inr (by omega)) hA))
          (safe_pairIn (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))
          (safe_pairIn (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))
        (safe_iff (safe_pairIn hR (Or.inr (by omega)) (Or.inr (by omega)))
          (safe_mem (Or.inr (by omega)) (Or.inr (by omega)))))))))))

private lemma safe_isCartProdF {P A B : ℕ} (hP : SafeVar P) (hA : SafeVar A) (hB : SafeVar B) :
    Safe (isCartProdF P A B) :=
  safe_all (safe_iff (safe_mem (Or.inr (by omega)) hP)
    (safe_ex (safe_ex (safe_inf (safe_inf (safe_mem (Or.inr (by omega)) hA)
      (safe_mem (Or.inr (by omega)) hB))
      (safe_isPair (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)))))))

private lemma safe_isCardF {κ : ℕ} (hκ : SafeVar κ) : Safe (isCardF κ) :=
  safe_inf (safe_isOrdF hκ)
    (safe_all (safe_imp (safe_mem (Or.inr (by omega)) hκ)
      (safe_not (safe_injects hκ (Or.inr (by omega))))))

end Formulas4

section Part4

variable {M : Type u} [setLang.Structure M]

def IsWO (A R : M) : Prop :=
  (∀ x : M, MemZ x A → ¬ PairInZ R x x) ∧
  (∀ x y z : M, MemZ x A → MemZ y A → MemZ z A → PairInZ R x y → PairInZ R y z → PairInZ R x z) ∧
  (∀ x y : M, MemZ x A → MemZ y A → x ≠ y → PairInZ R x y ∨ PairInZ R y x) ∧
  (∀ X : M, SubZ X A → (∃ x : M, MemZ x X) → ∃ m : M, MemZ m X ∧ ∀ y : M, MemZ y X → ¬ PairInZ R y m)

def IsGoodCol (f A R : M) : Prop :=
  (∀ p : M, MemZ p f → ∃ x y : M, MemZ x A ∧ IsPairZ p x y) ∧
  (∀ x y₁ y₂ : M, PairInZ f x y₁ → PairInZ f x y₂ → y₁ = y₂) ∧
  (∀ x y : M, MemZ x A → MemZ y A → PairInZ R y x → (∃ v : M, PairInZ f x v) → ∃ u : M, PairInZ f y u) ∧
  (∀ x v : M, MemZ x A → PairInZ f x v →
    ∀ z : M, MemZ z v ↔ ∃ y : M, MemZ y A ∧ PairInZ R y x ∧ PairInZ f y z)

def IsIsoOrd (θ A R : M) : Prop :=
  IsOrdZ θ ∧
  ∃ e : M, IsInjZ e A θ ∧
    (∀ α : M, MemZ α θ → ∃ x : M, MemZ x A ∧ PairInZ e x α) ∧
    (∀ x y α β : M, MemZ x A → MemZ y A → PairInZ e x α → PairInZ e y β →
      (PairInZ R x y ↔ MemZ α β))

private lemma r_isWOF (v : ℕ → M) {A R : ℕ} (hA : A < 1000) (hR : R < 1000) :
    Formula.Realize (isWOF A R) v ↔ IsWO (v A) (v R) := by
  simp only [isWOF, IsWO, Formula.realize_inf, realize_all, realize_ex, Formula.realize_imp,
    Formula.realize_not, Formula.realize_sup, realize_mem, realize_eq,
    r_subset (x := 2203) (y := A) _ (by omega) (by omega),
    r_pairIn (f := R) (a := 2200) (b := 2200) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := R) (a := 2200) (b := 2201) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := R) (a := 2201) (b := 2202) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := R) (a := 2200) (b := 2202) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := R) (a := 2201) (b := 2200) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := R) (a := 2206) (b := 2205) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : A ≠ 2200),
    Function.update_of_ne (by omega : A ≠ 2201),
    Function.update_of_ne (by omega : A ≠ 2202),
    Function.update_of_ne (by omega : A ≠ 2203),
    Function.update_of_ne (by omega : R ≠ 2200),
    Function.update_of_ne (by omega : R ≠ 2201),
    Function.update_of_ne (by omega : R ≠ 2202),
    Function.update_of_ne (by omega : R ≠ 2203),
    Function.update_of_ne (by omega : R ≠ 2205),
    Function.update_of_ne (by omega : R ≠ 2206),
    Function.update_of_ne (by omega : (2200 : ℕ) ≠ 2201),
    Function.update_of_ne (by omega : (2200 : ℕ) ≠ 2202),
    Function.update_of_ne (by omega : (2201 : ℕ) ≠ 2202),
    Function.update_of_ne (by omega : (2203 : ℕ) ≠ 2204),
    Function.update_of_ne (by omega : (2203 : ℕ) ≠ 2205),
    Function.update_of_ne (by omega : (2203 : ℕ) ≠ 2206),
    Function.update_of_ne (by omega : (2205 : ℕ) ≠ 2206)]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨h1,
      fun x y z hx hy hz r1 r2 => h2 x y z ⟨⟨⟨⟨hx, hy⟩, hz⟩, r1⟩, r2⟩,
      fun x y hx hy hne => h3 x y ⟨⟨hx, hy⟩, hne⟩,
      fun X hsub hne => h4 X ⟨hsub, hne⟩⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨⟨h1,
      fun x y z ⟨⟨⟨⟨hx, hy⟩, hz⟩, r1⟩, r2⟩ => h2 x y z hx hy hz r1 r2⟩,
      fun x y ⟨⟨hx, hy⟩, hne⟩ => h3 x y hx hy hne⟩,
      fun X ⟨hsub, hne⟩ => h4 X hsub hne⟩

private lemma r_isGoodColF (v : ℕ → M) {f A R : ℕ} (hf : f < 1000) (hA : A < 1000) (hR : R < 1000) :
    Formula.Realize (isGoodColF f A R) v ↔ IsGoodCol (v f) (v A) (v R) := by
  simp only [isGoodColF, IsGoodCol, Formula.realize_inf, realize_all, realize_ex,
    Formula.realize_imp, Formula.realize_iff, realize_mem, realize_eq,
    r_isPair (z := 2210) (a := 2211) (b := 2212) _ (by omega)
      ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
    r_pairIn (f := f) (a := 2211) (b := 2212) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := f) (a := 2211) (b := 2213) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := R) (a := 2214) (b := 2211) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := f) (a := 2214) (b := 2215) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := f) (a := 2214) (b := 2216) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : f ≠ 2210),
    Function.update_of_ne (by omega : f ≠ 2211),
    Function.update_of_ne (by omega : f ≠ 2212),
    Function.update_of_ne (by omega : f ≠ 2213),
    Function.update_of_ne (by omega : f ≠ 2214),
    Function.update_of_ne (by omega : f ≠ 2215),
    Function.update_of_ne (by omega : f ≠ 2216),
    Function.update_of_ne (by omega : A ≠ 2210),
    Function.update_of_ne (by omega : A ≠ 2211),
    Function.update_of_ne (by omega : A ≠ 2212),
    Function.update_of_ne (by omega : A ≠ 2214),
    Function.update_of_ne (by omega : A ≠ 2216),
    Function.update_of_ne (by omega : R ≠ 2211),
    Function.update_of_ne (by omega : R ≠ 2212),
    Function.update_of_ne (by omega : R ≠ 2214),
    Function.update_of_ne (by omega : R ≠ 2216),
    Function.update_of_ne (by omega : (2210 : ℕ) ≠ 2211),
    Function.update_of_ne (by omega : (2210 : ℕ) ≠ 2212),
    Function.update_of_ne (by omega : (2211 : ℕ) ≠ 2212),
    Function.update_of_ne (by omega : (2211 : ℕ) ≠ 2213),
    Function.update_of_ne (by omega : (2211 : ℕ) ≠ 2214),
    Function.update_of_ne (by omega : (2211 : ℕ) ≠ 2216),
    Function.update_of_ne (by omega : (2212 : ℕ) ≠ 2213),
    Function.update_of_ne (by omega : (2212 : ℕ) ≠ 2216),
    Function.update_of_ne (by omega : (2214 : ℕ) ≠ 2215),
    Function.update_of_ne (by omega : (2216 : ℕ) ≠ 2214)]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨h1,
      fun x y₁ y₂ p1 p2 => h2 x y₁ y₂ ⟨p1, p2⟩,
      fun x y hx hy hr hv => h3 x y ⟨⟨⟨hx, hy⟩, hr⟩, hv⟩,
      fun x v hx hv z => by
        rw [h4 x v ⟨hx, hv⟩ z]
        exact exists_congr fun y => and_assoc⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨⟨h1,
      fun x y₁ y₂ ⟨p1, p2⟩ => h2 x y₁ y₂ p1 p2⟩,
      fun x y ⟨⟨⟨hx, hy⟩, hr⟩, hv⟩ => h3 x y hx hy hr hv⟩,
      fun x v ⟨hx, hv⟩ z => by
        rw [h4 x v hx hv z]
        exact exists_congr fun y => and_assoc.symm⟩

private lemma r_isIsoOrdF (v : ℕ → M) {θ A R : ℕ} (hθ : θ < 1000) (hA : A < 1000) (hR : R < 1000) :
    Formula.Realize (isIsoOrdF θ A R) v ↔ IsIsoOrd (v θ) (v A) (v R) := by
  simp only [isIsoOrdF, IsIsoOrd, Formula.realize_inf, realize_ex, realize_all,
    Formula.realize_imp, Formula.realize_iff, realize_mem,
    r_isOrdF (α := θ) _ (Or.inl (by omega)),
    r_isInjection (f := 2220) (x := A) (y := θ) _ (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
    r_pairIn (f := 2220) (a := 2222) (b := 2221) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := 2220) (a := 2222) (b := 2224) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := 2220) (a := 2223) (b := 2225) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := R) (a := 2222) (b := 2223) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : θ ≠ 2220),
    Function.update_of_ne (by omega : θ ≠ 2221),
    Function.update_of_ne (by omega : A ≠ 2220),
    Function.update_of_ne (by omega : A ≠ 2221),
    Function.update_of_ne (by omega : A ≠ 2222),
    Function.update_of_ne (by omega : A ≠ 2223),
    Function.update_of_ne (by omega : A ≠ 2224),
    Function.update_of_ne (by omega : A ≠ 2225),
    Function.update_of_ne (by omega : R ≠ 2220),
    Function.update_of_ne (by omega : R ≠ 2222),
    Function.update_of_ne (by omega : R ≠ 2223),
    Function.update_of_ne (by omega : R ≠ 2224),
    Function.update_of_ne (by omega : R ≠ 2225),
    Function.update_of_ne (by omega : (2220 : ℕ) ≠ 2221),
    Function.update_of_ne (by omega : (2220 : ℕ) ≠ 2222),
    Function.update_of_ne (by omega : (2220 : ℕ) ≠ 2223),
    Function.update_of_ne (by omega : (2220 : ℕ) ≠ 2224),
    Function.update_of_ne (by omega : (2220 : ℕ) ≠ 2225),
    Function.update_of_ne (by omega : (2221 : ℕ) ≠ 2222),
    Function.update_of_ne (by omega : (2222 : ℕ) ≠ 2223),
    Function.update_of_ne (by omega : (2222 : ℕ) ≠ 2224),
    Function.update_of_ne (by omega : (2222 : ℕ) ≠ 2225),
    Function.update_of_ne (by omega : (2223 : ℕ) ≠ 2224),
    Function.update_of_ne (by omega : (2223 : ℕ) ≠ 2225),
    Function.update_of_ne (by omega : (2224 : ℕ) ≠ 2225)]
  refine and_congr_right fun _ => exists_congr fun e => ?_
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, fun x y α β hx hy p1 p2 => h3 x y α β ⟨⟨⟨hx, hy⟩, p1⟩, p2⟩⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, fun x y α β ⟨⟨⟨hx, hy⟩, p1⟩, p2⟩ => h3 x y α β hx hy p1 p2⟩

private lemma r_isCartProdF (v : ℕ → M) {P A B : ℕ} (hP : P < 1000) (hA : A < 1000) (hB : B < 1000) :
    Formula.Realize (isCartProdF P A B) v ↔
      ∀ p : M, MemZ p (v P) ↔ ∃ a b : M, MemZ a (v A) ∧ MemZ b (v B) ∧ IsPairZ p a b := by
  simp only [isCartProdF, realize_all, realize_ex, Formula.realize_iff, Formula.realize_inf,
    realize_mem, r_isPair (z := 2230) (a := 2231) (b := 2232) _ (by omega)
      ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : P ≠ 2230),
    Function.update_of_ne (by omega : A ≠ 2230),
    Function.update_of_ne (by omega : A ≠ 2231),
    Function.update_of_ne (by omega : A ≠ 2232),
    Function.update_of_ne (by omega : B ≠ 2230),
    Function.update_of_ne (by omega : B ≠ 2231),
    Function.update_of_ne (by omega : B ≠ 2232),
    Function.update_of_ne (by omega : (2230 : ℕ) ≠ 2231),
    Function.update_of_ne (by omega : (2230 : ℕ) ≠ 2232),
    Function.update_of_ne (by omega : (2231 : ℕ) ≠ 2232), and_assoc]

private lemma r_isCardF (v : ℕ → M) {κ : ℕ} (hκ : κ < 1000) :
    Formula.Realize (isCardF κ) v ↔ IsCardZ (v κ) := by
  simp only [isCardF, IsCardZ, Formula.realize_inf, realize_all, Formula.realize_imp,
    Formula.realize_not, realize_mem,
    r_isOrdF (α := κ) _ (Or.inl (by omega)),
    r_injects (x := κ) (y := 2235) _ (Or.inl (by omega)) (Or.inr (by omega))]
  simp [Function.update_of_ne (by omega : κ ≠ 2235)]

variable (hM : M ⊨ ZFC)
include hM

/-- Two good partial collapses of the same well-ordering `(A, R)` agree on their common domain. -/
private lemma goodCol_agree {A R f₁ f₂ : M} (hwo : IsWO A R)
    (hf₁ : IsGoodCol f₁ A R) (hf₂ : IsGoodCol f₂ A R) :
    ∀ x v₁ v₂ : M, MemZ x A → PairInZ f₁ x v₁ → PairInZ f₂ x v₂ → v₁ = v₂ := by
  let diffF : SFormula := ex 20 (ex 21 (pairIn 2 0 20 ⊓ pairIn 3 0 21 ⊓ ∼(eq 20 21)))
  have hSafe : Safe diffF :=
    safe_ex (safe_ex (safe_inf (safe_inf
      (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
      (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (safe_not (safe_eq (Or.inl (by omega)) (Or.inl (by omega))))))
  let v : ℕ → M := Function.update (Function.update (fun _ => A) 2 f₁) 3 f₂
  obtain ⟨X, hX⟩ := ax_sep hM diffF 0 (by omega) hSafe A v
  have hXspec : ∀ x : M, MemZ x X ↔
      MemZ x A ∧ ∃ v₁ v₂ : M, PairInZ f₁ x v₁ ∧ PairInZ f₂ x v₂ ∧ v₁ ≠ v₂ := fun x => by
    rw [hX x]
    simp only [diffF, realize_ex, Formula.realize_inf, Formula.realize_not, realize_eq,
      r_pairIn (f := 2) (a := 0) (b := 20) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_pairIn (f := 3) (a := 0) (b := 21) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
    simp [v, and_assoc]
  intro x v₁ v₂ hxA p1 p2
  by_contra hne
  obtain ⟨m, hmX, hmin⟩ := hwo.2.2.2 X (fun z hz => ((hXspec z).mp hz).1)
    ⟨x, (hXspec x).mpr ⟨hxA, v₁, v₂, p1, p2, hne⟩⟩
  obtain ⟨hmA, u₁, u₂, hp1, hp2, hune⟩ := (hXspec m).mp hmX
  refine hune (ax_ext hM u₁ u₂ fun z => ?_)
  rw [hf₁.2.2.2 m u₁ hmA hp1 z, hf₂.2.2.2 m u₂ hmA hp2 z]
  constructor
  · rintro ⟨y, hyA, hrym, hfyz⟩
    obtain ⟨w, hfyw⟩ := hf₂.2.2.1 m y hmA hyA hrym ⟨u₂, hp2⟩
    have hzw : z = w := by
      by_contra hzw_ne
      exact hmin y ((hXspec y).mpr ⟨hyA, z, w, hfyz, hfyw, hzw_ne⟩) hrym
    rw [hzw]; exact ⟨y, hyA, hrym, hfyw⟩
  · rintro ⟨y, hyA, hrym, hfyz⟩
    obtain ⟨w, hfyw⟩ := hf₁.2.2.1 m y hmA hyA hrym ⟨u₁, hp1⟩
    have hzw : w = z := by
      by_contra hzw_ne
      exact hmin y ((hXspec y).mpr ⟨hyA, w, z, hfyw, hfyz, hzw_ne⟩) hrym
    rw [← hzw]; exact ⟨y, hyA, hrym, hfyw⟩

/-- Every well-ordered set `(A, R)` is order-isomorphic to a unique ordinal `θ`. -/
private lemma exists_iso_ordinal_of_wellOrder {A R : M} (hwo : IsWO A R) :
    ∃ θ : M, IsIsoOrd θ A R ∧ ∀ θ' : M, IsIsoOrd θ' A R → θ' = θ := by
  -- Formula `colValF(0=x, 1=v)` with params `2=A, 3=R`: `∃ f, isGoodColF f 2 3 ∧ pairIn f 0 1`.
  let colValF : SFormula := ex 20 (isGoodColF 20 2 3 ⊓ pairIn 20 0 1)
  have hSafeColVal : Safe colValF :=
    safe_ex (safe_inf (safe_isGoodColF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
      (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
  let vAR : ℕ → M := Function.update (Function.update (fun _ => A) 2 A) 3 R
  have hcolVal : ∀ x u : M, Formula.Realize colValF (Function.update (Function.update vAR 0 x) 1 u) ↔
      ∃ f : M, IsGoodCol f A R ∧ PairInZ f x u := fun x u => by
    simp only [colValF, realize_ex, Formula.realize_inf,
      r_isGoodColF (f := 20) (A := 2) (R := 3) _ (by omega) (by omega) (by omega),
      r_pairIn (f := 20) (a := 0) (b := 1) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
    simp [vAR]
  -- Step 1: Every `x ∈ A` has some good partial collapse defining its value!
  have htot : ∀ x : M, MemZ x A → ∃ u : M, ∃ f : M, IsGoodCol f A R ∧ PairInZ f x u := by
    let badF : SFormula := ∼(ex 1 colValF)
    have hSafeBad : Safe badF := safe_not (safe_ex hSafeColVal)
    obtain ⟨X, hX⟩ := ax_sep hM badF 0 (by omega) hSafeBad A vAR
    have hXspec : ∀ x : M, MemZ x X ↔ MemZ x A ∧ ¬ ∃ u f : M, IsGoodCol f A R ∧ PairInZ f x u :=
      fun x => by
        rw [hX x]
        simp only [badF, Formula.realize_not, realize_ex]
        refine and_congr_right fun _ => not_congr (exists_congr fun u => hcolVal x u)
    intro x hxA
    by_contra hno
    obtain ⟨m, hmX, hmin⟩ := hwo.2.2.2 X (fun z hz => ((hXspec z).mp hz).1)
      ⟨x, (hXspec x).mpr ⟨hxA, hno⟩⟩
    obtain ⟨hmA, hmno⟩ := (hXspec m).mp hmX
    -- Form `Pred = {y ∈ A | PairInZ R y m}`.
    let predF : SFormula := pairIn 3 0 4
    have hSafePred : Safe predF :=
      safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    let vPred : ℕ → M := Function.update vAR 4 m
    obtain ⟨Pred, hPred⟩ := ax_sep hM predF 0 (by omega) hSafePred A vPred
    have hPredSpec : ∀ y : M, MemZ y Pred ↔ MemZ y A ∧ PairInZ R y m := fun y => by
      rw [hPred y]
      simp only [predF, r_pairIn (f := 3) (a := 0) (b := 4) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
      simp [vPred, vAR]
    -- Every `y ∈ Pred` has a unique value under `colValF`!
    have hPredUniq : ∀ y : M, MemZ y Pred →
        ∃ u : M, Formula.Realize colValF (Function.update (Function.update vAR 0 y) 1 u) ∧
          ∀ u' : M, Formula.Realize colValF (Function.update (Function.update vAR 0 y) 1 u') → u' = u := by
      intro y hyP
      obtain ⟨hyA, hrym⟩ := (hPredSpec y).mp hyP
      have hy_has : ∃ u f : M, IsGoodCol f A R ∧ PairInZ f y u := by
        by_contra hyno
        exact hmin y ((hXspec y).mpr ⟨hyA, hyno⟩) hrym
      obtain ⟨u, f, hf, hfyu⟩ := hy_has
      refine ⟨u, (hcolVal y u).mpr ⟨f, hf, hfyu⟩, fun u' hu' => ?_⟩
      obtain ⟨f', hf', hf'yu'⟩ := (hcolVal y u').mp hu'
      exact goodCol_agree hM hwo hf' hf y u' u hyA hf'yu' hfyu
    obtain ⟨g, hg_mem, hg_pair⟩ := ax_graph hM colValF hSafeColVal Pred vAR hPredUniq
    obtain ⟨α, hα⟩ := ax_repl_exact hM colValF hSafeColVal Pred vAR hPredUniq
    obtain ⟨pm, hpm⟩ := exists_kpair hM m α
    obtain ⟨spm, hspm⟩ := exists_sing hM pm
    obtain ⟨g', hg'⟩ := exists_bunion hM g spm
    -- Show `IsGoodCol g' A R`!
    have hgood_g' : IsGoodCol g' A R := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro p hpg'
        rcases (hg' p).mp hpg' with hpg | hps
        · obtain ⟨y, u, hyP, hp, _⟩ := (hg_mem p).mp hpg
          exact ⟨y, u, ((hPredSpec y).mp hyP).1, hp⟩
        · rw [(hspm p).mp hps]
          exact ⟨m, α, hmA, hpm⟩
      · intro y u₁ u₂ ⟨p1, hp1, h1⟩ ⟨p2, hp2, h2⟩
        rcases (hg' p1).mp h1 with h1g | h1s <;> rcases (hg' p2).mp h2 with h2g | h2s
        · obtain ⟨hyP, h1v⟩ := (hg_pair y u₁).mp ⟨p1, hp1, h1g⟩
          obtain ⟨_, h2v⟩ := (hg_pair y u₂).mp ⟨p2, hp2, h2g⟩
          obtain ⟨_, _, huniq⟩ := hPredUniq y hyP
          exact (huniq u₁ h1v).trans (huniq u₂ h2v).symm
        · obtain ⟨hyP, _⟩ := (hg_pair y u₁).mp ⟨p1, hp1, h1g⟩
          rw [(hspm p2).mp h2s] at hp2
          have hym : y = m := (kpair_inj hM hp2 hpm).1
          rw [hym] at hyP
          exact absurd ((hPredSpec m).mp hyP).2 (hwo.1 m hmA)
        · obtain ⟨hyP, _⟩ := (hg_pair y u₂).mp ⟨p2, hp2, h2g⟩
          rw [(hspm p1).mp h1s] at hp1
          have hym : y = m := (kpair_inj hM hp1 hpm).1
          rw [hym] at hyP
          exact absurd ((hPredSpec m).mp hyP).2 (hwo.1 m hmA)
        · rw [(hspm p1).mp h1s] at hp1; rw [(hspm p2).mp h2s] at hp2
          exact (kpair_inj hM hp1 hp2).2
      · intro x' y hx'A hyA hryx' ⟨u, p, hp, hpg'⟩
        have hyP : MemZ y Pred := by
          rcases (hg' p).mp hpg' with hpg | hps
          · obtain ⟨hx'P, _⟩ := (hg_pair x' u).mp ⟨p, hp, hpg⟩
            exact (hPredSpec y).mpr ⟨hyA, hwo.2.1 y x' m hyA hx'A hmA hryx' ((hPredSpec x').mp hx'P).2⟩
          · rw [(hspm p).mp hps] at hp
            rw [(kpair_inj hM hp hpm).1] at hryx'
            exact (hPredSpec y).mpr ⟨hyA, hryx'⟩
        obtain ⟨w, hw, _⟩ := hPredUniq y hyP
        obtain ⟨q, hq, hqg⟩ := (hg_pair y w).mpr ⟨hyP, hw⟩
        exact ⟨w, q, hq, (hg' q).mpr (Or.inl hqg)⟩
      · intro x' u hx'A ⟨p, hp, hpg'⟩ z
        rcases (hg' p).mp hpg' with hpg | hps
        · obtain ⟨hx'P, hx'v⟩ := (hg_pair x' u).mp ⟨p, hp, hpg⟩
          obtain ⟨f, hf, hfx'u⟩ := (hcolVal x' u).mp hx'v
          rw [hf.2.2.2 x' u hx'A hfx'u z]
          constructor
          · rintro ⟨y, hyA, hryx', hfyz⟩
            have hyP : MemZ y Pred :=
              (hPredSpec y).mpr ⟨hyA, hwo.2.1 y x' m hyA hx'A hmA hryx' ((hPredSpec x').mp hx'P).2⟩
            obtain ⟨q, hq, hqg⟩ := (hg_pair y z).mpr ⟨hyP, (hcolVal y z).mpr ⟨f, hf, hfyz⟩⟩
            exact ⟨y, hyA, hryx', q, hq, (hg' q).mpr (Or.inl hqg)⟩
          · rintro ⟨y, hyA, hryx', q, hq, hqg'⟩
            have hqg : MemZ q g := ((hg' q).mp hqg').resolve_right fun hqs => by
              rw [(hspm q).mp hqs] at hq
              have hym : y = m := (kpair_inj hM hq hpm).1
              rw [hym] at hryx'
              exact hwo.1 m hmA (hwo.2.1 m x' m hmA hx'A hmA hryx' ((hPredSpec x').mp hx'P).2)
            obtain ⟨_, hcol⟩ := (hg_pair y z).mp ⟨q, hq, hqg⟩
            obtain ⟨f', hf', hf'yz⟩ := (hcolVal y z).mp hcol
            obtain ⟨w, hfyw⟩ := hf.2.2.1 x' y hx'A hyA hryx' ⟨u, hfx'u⟩
            have hzw := goodCol_agree hM hwo hf' hf y z w hyA hf'yz hfyw
            rw [hzw]
            exact ⟨y, hyA, hryx', hfyw⟩
        · rw [(hspm p).mp hps] at hp
          obtain ⟨hx'm, huα⟩ := kpair_inj hM hp hpm
          rw [hx'm, huα, hα z]
          constructor
          · rintro ⟨y, hyP, hyv⟩
            obtain ⟨q, hq, hqg⟩ := (hg_pair y z).mpr ⟨hyP, hyv⟩
            exact ⟨y, ((hPredSpec y).mp hyP).1, ((hPredSpec y).mp hyP).2, q, hq,
              (hg' q).mpr (Or.inl hqg)⟩
          · rintro ⟨y, hyA, hrym, q, hq, hqg'⟩
            have hqg : MemZ q g := ((hg' q).mp hqg').resolve_right fun hqs => by
              rw [(hspm q).mp hqs] at hq
              rw [(kpair_inj hM hq hpm).1] at hrym
              exact hwo.1 m hmA hrym
            obtain ⟨hyP, hyv⟩ := (hg_pair y z).mp ⟨q, hq, hqg⟩
            exact ⟨y, hyP, hyv⟩
    exact hmno ⟨α, g', hgood_g', pm, hpm, (hg' pm).mpr (Or.inr ((hspm pm).mpr rfl))⟩
  -- Step 2: Build the full collapse `e : A → θ`!
  have hAUniq : ∀ x : M, MemZ x A →
      ∃ u : M, Formula.Realize colValF (Function.update (Function.update vAR 0 x) 1 u) ∧
        ∀ u' : M, Formula.Realize colValF (Function.update (Function.update vAR 0 x) 1 u') → u' = u := by
    intro x hxA
    obtain ⟨u, f, hf, hfxu⟩ := htot x hxA
    refine ⟨u, (hcolVal x u).mpr ⟨f, hf, hfxu⟩, fun u' hu' => ?_⟩
    obtain ⟨f', hf', hf'xu'⟩ := (hcolVal x u').mp hu'
    exact goodCol_agree hM hwo hf' hf x u' u hxA hf'xu' hfxu
  obtain ⟨e, he_mem, he_pair⟩ := ax_graph hM colValF hSafeColVal A vAR hAUniq
  obtain ⟨θ, hθ⟩ := ax_repl_exact hM colValF hSafeColVal A vAR hAUniq
  -- `e` itself is a good partial collapse on all of `A`!
  have he_good : IsGoodCol e A R := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hpe
      obtain ⟨x, u, hxA, hp, _⟩ := (he_mem p).mp hpe
      exact ⟨x, u, hxA, hp⟩
    · intro x u₁ u₂ p1 p2
      obtain ⟨hxA, h1⟩ := (he_pair x u₁).mp p1
      obtain ⟨_, h2⟩ := (he_pair x u₂).mp p2
      obtain ⟨_, _, huniq⟩ := hAUniq x hxA
      exact (huniq u₁ h1).trans (huniq u₂ h2).symm
    · intro _ y _ hyA _ _
      obtain ⟨u, hu, _⟩ := hAUniq y hyA
      exact ⟨u, (he_pair y u).mpr ⟨hyA, hu⟩⟩
    · intro x u hxA hxu z
      obtain ⟨_, hcol⟩ := (he_pair x u).mp hxu
      obtain ⟨f, hf, hfxu⟩ := (hcolVal x u).mp hcol
      rw [hf.2.2.2 x u hxA hfxu z]
      constructor
      · rintro ⟨y, hyA, hryx, hfyz⟩
        exact ⟨y, hyA, hryx, (he_pair y z).mpr ⟨hyA, (hcolVal y z).mpr ⟨f, hf, hfyz⟩⟩⟩
      · rintro ⟨y, hyA, hryx, heyz⟩
        obtain ⟨_, hcoly⟩ := (he_pair y z).mp heyz
        obtain ⟨f', hf', hf'yz⟩ := (hcolVal y z).mp hcoly
        obtain ⟨w, hfyw⟩ := hf.2.2.1 x y hxA hyA hryx ⟨u, hfxu⟩
        rw [goodCol_agree hM hwo hf' hf y z w hyA hf'yz hfyw]
        exact ⟨y, hyA, hryx, hfyw⟩
  -- Every value `e(x)` is an ordinal (by `R`-minimality)!
  have he_ord : ∀ x u : M, MemZ x A → PairInZ e x u → IsOrdZ u := by
    let badOrdF : SFormula := ex 20 (pairIn 2 0 20 ⊓ ∼(isOrdF 20))
    have hSafeBO : Safe badOrdF :=
      safe_ex (safe_inf (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
        (safe_not (safe_isOrdF (Or.inl (by omega)))))
    let ve : ℕ → M := Function.update (fun _ => A) 2 e
    obtain ⟨X, hX⟩ := ax_sep hM badOrdF 0 (by omega) hSafeBO A ve
    have hXspec : ∀ x : M, MemZ x X ↔ MemZ x A ∧ ∃ u : M, PairInZ e x u ∧ ¬ IsOrdZ u := fun x => by
      rw [hX x]
      simp only [badOrdF, realize_ex, Formula.realize_inf, Formula.realize_not,
        r_pairIn (f := 2) (a := 0) (b := 20) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_isOrdF (α := 20) _ (Or.inl (by omega))]
      simp [ve]
    intro x u hxA hexu
    by_contra hno
    obtain ⟨m, hmX, hmin⟩ := hwo.2.2.2 X (fun z hz => ((hXspec z).mp hz).1)
      ⟨x, (hXspec x).mpr ⟨hxA, u, hexu, hno⟩⟩
    obtain ⟨hmA, um, hem, hno_um⟩ := (hXspec m).mp hmX
    have hsub_ord : ∀ y w : M, MemZ y A → PairInZ R y m → PairInZ e y w → IsOrdZ w := by
      intro y w hyA hrym heyw
      by_contra hnow
      exact hmin y ((hXspec y).mpr ⟨hyA, w, heyw, hnow⟩) hrym
    refine hno_um ⟨?_, ?_⟩
    · intro z hzum t htz
      obtain ⟨y, hyA, hrym, heyz⟩ := (he_good.2.2.2 m um hmA hem z).mp hzum
      obtain ⟨w, hwA, hrwy, hewt⟩ := (he_good.2.2.2 y z hyA heyz t).mp htz
      exact (he_good.2.2.2 m um hmA hem t).mpr
        ⟨w, hwA, hwo.2.1 w y m hwA hyA hmA hrwy hrym, hewt⟩
    · intro z hzum
      obtain ⟨y, hyA, hrym, heyz⟩ := (he_good.2.2.2 m um hmA hem z).mp hzum
      exact (hsub_ord y z hyA hrym heyz).1
  -- `θ` is an ordinal!
  have hθ_ord : IsOrdZ θ := by
    refine ⟨?_, ?_⟩
    · intro α hαθ β hβα
      obtain ⟨x, hxA, hcol⟩ := (hθ α).mp hαθ
      have hexα : PairInZ e x α := (he_pair x α).mpr ⟨hxA, hcol⟩
      obtain ⟨y, hyA, _, heyβ⟩ := (he_good.2.2.2 x α hxA hexα β).mp hβα
      exact (hθ β).mpr ⟨y, hyA, ((he_pair y β).mp heyβ).2⟩
    · intro α hαθ
      obtain ⟨x, hxA, hcol⟩ := (hθ α).mp hαθ
      exact (he_ord x α hxA ((he_pair x α).mpr ⟨hxA, hcol⟩)).1
  -- Order-preservation of `e`!
  have he_pres : ∀ x y α β : M, MemZ x A → MemZ y A → PairInZ e x α → PairInZ e y β →
      (PairInZ R x y ↔ MemZ α β) := by
    intro x y α β hxA hyA hxα hyβ
    constructor
    · intro hrxy
      exact (he_good.2.2.2 y β hyA hyβ α).mpr ⟨x, hxA, hrxy, hxα⟩
    · intro hαβ
      by_cases hxy : x = y
      · rw [hxy] at hxα
        have heq := he_good.2.1 y α β hxα hyβ
        rw [heq] at hαβ
        exact absurd hαβ (mem_irrefl hM β)
      · rcases hwo.2.2.1 x y hxA hyA hxy with h | hryx
        · exact h
        · have hβα : MemZ β α := (he_good.2.2.2 x α hxA hxα β).mpr ⟨y, hyA, hryx, hyβ⟩
          exact absurd hαβ (fun h => mem_asymm hM h hβα)
  -- `e` is injective!
  have he_inj : IsInjZ e A θ := by
    refine ⟨⟨fun x hxA => ?_, fun x u₁ u₂ _ => he_good.2.1 x u₁ u₂⟩,
      fun x₁ x₂ u hx1 hx2 p1 p2 => ?_⟩
    · obtain ⟨u, hu, _⟩ := hAUniq x hxA
      exact ⟨u, (hθ u).mpr ⟨x, hxA, hu⟩, (he_pair x u).mpr ⟨hxA, hu⟩⟩
    · by_contra hne
      rcases hwo.2.2.1 x₁ x₂ hx1 hx2 hne with h | h
      · exact mem_irrefl hM u ((he_pres x₁ x₂ u u hx1 hx2 p1 p2).mp h)
      · exact mem_irrefl hM u ((he_pres x₂ x₁ u u hx2 hx1 p2 p1).mp h)
  have hθ_iso : IsIsoOrd θ A R :=
    ⟨hθ_ord, e, he_inj,
      fun α hαθ => by
        obtain ⟨x, hxA, hcol⟩ := (hθ α).mp hαθ
        exact ⟨x, hxA, (he_pair x α).mpr ⟨hxA, hcol⟩⟩,
      he_pres⟩
  -- Uniqueness of `θ`: any other `e' : (A, R) ≃ θ'` satisfies `IsGoodCol e' A R`!
  refine ⟨θ, hθ_iso, fun θ' ⟨hθ'_ord, e', he'_inj, he'_surj, he'_pres⟩ => ?_⟩
  -- First restrict `e'` to `A` so `MemZ p e''` implies `x ∈ A`.
  let resF : SFormula := pairIn 2 0 1
  have hSafeRes : Safe resF := safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
  let ve' : ℕ → M := Function.update (fun _ => A) 2 e'
  obtain ⟨e'', he''_mem, he''_pair⟩ := ax_graph hM resF hSafeRes A ve' fun x hxA => by
    obtain ⟨u, _, hxu⟩ := he'_inj.1.1 x hxA
    refine ⟨u, ?_, fun u' hu' => ?_⟩
    · simpa [resF, ve', r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩] using hxu
    · have hxu' : PairInZ e' x u' := by
        simpa [resF, ve', r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩] using hu'
      exact he'_inj.1.2 x u' u hxA hxu' hxu
  have he''_iff : ∀ x u : M, PairInZ e'' x u ↔ MemZ x A ∧ PairInZ e' x u := fun x u => by
    rw [he''_pair x u]
    simp only [resF, ve', r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      Function.update_self, Function.update_of_ne (by omega : (2 : ℕ) ≠ 1),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 0), Function.update_of_ne (by omega : (0 : ℕ) ≠ 1)]
  have he''_good : IsGoodCol e'' A R := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨x, u, hxA, hpair, _⟩ := (he''_mem p).mp hp
      exact ⟨x, u, hxA, hpair⟩
    · intro x u₁ u₂ p1 p2
      obtain ⟨hxA, h1⟩ := (he''_iff x u₁).mp p1
      obtain ⟨_, h2⟩ := (he''_iff x u₂).mp p2
      exact he'_inj.1.2 x u₁ u₂ hxA h1 h2
    · intro _ y _ hyA _ _
      obtain ⟨u, _, hyu⟩ := he'_inj.1.1 y hyA
      exact ⟨u, (he''_iff y u).mpr ⟨hyA, hyu⟩⟩
    · intro x u hxA hxu z
      obtain ⟨_, hxu'⟩ := (he''_iff x u).mp hxu
      have huθ' : MemZ u θ' := by
        obtain ⟨u₀, hu₀θ', hxu₀⟩ := he'_inj.1.1 x hxA
        rw [he'_inj.1.2 x u u₀ hxA hxu' hxu₀]; exact hu₀θ'
      constructor
      · intro hzu
        have hzθ' : MemZ z θ' := hθ'_ord.1 u huθ' z hzu
        obtain ⟨y, hyA, hyz⟩ := he'_surj z hzθ'
        exact ⟨y, hyA, (he'_pres y x z u hyA hxA hyz hxu').mpr hzu, (he''_iff y z).mpr ⟨hyA, hyz⟩⟩
      · rintro ⟨y, hyA, hryx, hyz⟩
        exact (he'_pres y x z u hyA hxA ((he''_iff y z).mp hyz).2 hxu').mp hryx
  refine ax_ext hM θ' θ fun α => ?_
  constructor
  · intro hαθ'
    obtain ⟨x, hxA, hxα'⟩ := he'_surj α hαθ'
    obtain ⟨β, hβθ, hxβ⟩ := he_inj.1.1 x hxA
    have hαβ := goodCol_agree hM hwo he''_good he_good x α β hxA ((he''_iff x α).mpr ⟨hxA, hxα'⟩) hxβ
    rw [hαβ]; exact hβθ
  · intro hαθ
    obtain ⟨x, hxA, hxα⟩ := hθ_iso.2.choose_spec.2.1 α hαθ
    -- Use `hθ` directly!
    obtain ⟨x₀, hx₀A, hcol₀⟩ := (hθ α).mp hαθ
    have hex₀α : PairInZ e x₀ α := (he_pair x₀ α).mpr ⟨hx₀A, hcol₀⟩
    obtain ⟨β, hβθ', hx₀β'⟩ := he'_inj.1.1 x₀ hx₀A
    have hβα := goodCol_agree hM hwo he''_good he_good x₀ β α hx₀A
      ((he''_iff x₀ β).mpr ⟨hx₀A, hx₀β'⟩) hex₀α
    rw [← hβα]; exact hβθ'

/-- Hartogs' theorem in `ZF`: every set `lam` has a Hartogs successor `μ = lam⁺`. -/
private lemma exists_hartogs (lam : M) : ∃ μ : M, IsHartogsZ μ lam := by
  obtain ⟨L2, hL2⟩ := exists_cartProd hM lam lam
  obtain ⟨P1, hP1⟩ := ax_powerset hM lam
  obtain ⟨P2, hP2⟩ := ax_powerset hM L2
  obtain ⟨W, hW⟩ := exists_cartProd hM P1 P2
  -- Separate `WO = {p ∈ W | ∃ A R, isPair p A R ∧ isWOF A R}`.
  let woSetF : SFormula := ex 20 (ex 21 (isPair 0 20 21 ⊓ isWOF 20 21))
  have hSafeWOSet : Safe woSetF :=
    safe_ex (safe_ex (safe_inf (safe_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
      (safe_isWOF (Or.inl (by omega)) (Or.inl (by omega)))))
  obtain ⟨WO, hWO⟩ := ax_sep hM woSetF 0 (by omega) hSafeWOSet W (fun _ => lam)
  have hWOspec : ∀ p : M, MemZ p WO ↔
      MemZ p W ∧ ∃ A R : M, IsPairZ p A R ∧ IsWO A R := fun p => by
    rw [hWO p]
    simp only [woSetF, realize_ex, Formula.realize_inf,
      r_isPair (z := 0) (a := 20) (b := 21) _ (by omega)
        ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
      r_isWOF (A := 20) (R := 21) _ (by omega) (by omega)]
    simp
  -- For each `p ∈ WO`, replace `p = ⟨A, R⟩` by its unique collapse ordinal `θ`!
  let colOrdF : SFormula := ex 20 (ex 21 (isPair 0 20 21 ⊓ isIsoOrdF 1 20 21))
  have hSafeColOrd : Safe colOrdF :=
    safe_ex (safe_ex (safe_inf (safe_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
      (safe_isIsoOrdF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
  have hcolOrd : ∀ p θ : M, Formula.Realize colOrdF (Function.update (Function.update (fun _ => lam) 0 p) 1 θ) ↔
      ∃ A R : M, IsPairZ p A R ∧ IsIsoOrd θ A R := fun p θ => by
    simp only [colOrdF, realize_ex, Formula.realize_inf,
      r_isPair (z := 0) (a := 20) (b := 21) _ (by omega)
        ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
      r_isIsoOrdF (θ := 1) (A := 20) (R := 21) _ (by omega) (by omega) (by omega)]
    simp
  have hWOUniq : ∀ p : M, MemZ p WO →
      ∃ θ : M, Formula.Realize colOrdF (Function.update (Function.update (fun _ => lam) 0 p) 1 θ) ∧
        ∀ θ' : M, Formula.Realize colOrdF (Function.update (Function.update (fun _ => lam) 0 p) 1 θ') → θ' = θ := by
    intro p hpWO
    obtain ⟨_, A, R, hp, hwo⟩ := (hWOspec p).mp hpWO
    obtain ⟨θ, hiso, huniq⟩ := exists_iso_ordinal_of_wellOrder hM hwo
    refine ⟨θ, (hcolOrd p θ).mpr ⟨A, R, hp, hiso⟩, fun θ' hθ' => ?_⟩
    obtain ⟨A', R', hp', hiso'⟩ := (hcolOrd p θ').mp hθ'
    obtain ⟨rfl, rfl⟩ := kpair_inj hM hp' hp
    exact huniq θ' hiso'
  obtain ⟨μ, hμ⟩ := ax_repl_exact hM colOrdF hSafeColOrd WO (fun _ => lam) hWOUniq
  -- Characterize membership in `μ`: `β ∈ μ ↔ IsOrdZ β ∧ InjectsZ β lam`!
  have hμ_char : ∀ β : M, MemZ β μ ↔ IsOrdZ β ∧ InjectsZ β lam := by
    intro β
    constructor
    · intro hβμ
      obtain ⟨p, hpWO, hcol⟩ := (hμ β).mp hβμ
      obtain ⟨hpW, _, _, _, _⟩ := (hWOspec p).mp hpWO
      obtain ⟨A, R, hp, hβ_ord, e, he_inj, he_surj, _⟩ := (hcolOrd p β).mp hcol
      obtain ⟨A', R', hA'P1, _, hp'⟩ := (hW p).mp hpW
      obtain ⟨rfl, rfl⟩ := kpair_inj hM hp hp'
      have hAsub : SubZ A lam := (hP1 A).mp hA'P1
      -- Invert `e : A → β` to get an injection `β ↪ A ⊆ lam`!
      let invF : SFormula := mem 1 3 ⊓ pairIn 2 1 0
      have hSafeInv : Safe invF :=
        safe_inf (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))
          (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
      let ve : ℕ → M := Function.update (Function.update (fun _ => lam) 2 e) 3 A
      have hinv : ∀ α x : M, Formula.Realize invF (Function.update (Function.update ve 0 α) 1 x) ↔
          MemZ x A ∧ PairInZ e x α := fun α x => by
        simp only [invF, Formula.realize_inf, realize_mem,
          r_pairIn (f := 2) (a := 1) (b := 0) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
        simp [ve]
      obtain ⟨einv, _, heinv⟩ := ax_graph hM invF hSafeInv β ve fun α hαβ => by
        obtain ⟨x, hxA, hxα⟩ := he_surj α hαβ
        refine ⟨x, (hinv α x).mpr ⟨hxA, hxα⟩, fun x' hx' => ?_⟩
        obtain ⟨hx'A, hx'α⟩ := (hinv α x').mp hx'
        exact he_inj.2 x' x α hx'A hxA hx'α hxα
      have hβA : InjectsZ β A := by
        refine ⟨einv, ⟨fun α hαβ => ?_, fun α x1 x2 _ p1 p2 => ?_⟩, fun α1 α2 x _ _ p1 p2 => ?_⟩
        · obtain ⟨x, hxA, hxα⟩ := he_surj α hαβ
          exact ⟨x, hxA, (heinv α x).mpr ⟨hαβ, (hinv α x).mpr ⟨hxA, hxα⟩⟩⟩
        · obtain ⟨hx1, h1⟩ := (hinv α x1).mp ((heinv α x1).mp p1).2
          obtain ⟨hx2, h2⟩ := (hinv α x2).mp ((heinv α x2).mp p2).2
          exact he_inj.2 x1 x2 α hx1 hx2 h1 h2
        · obtain ⟨hx, h1⟩ := (hinv α1 x).mp ((heinv α1 x).mp p1).2
          obtain ⟨_, h2⟩ := (hinv α2 x).mp ((heinv α2 x).mp p2).2
          exact he_inj.1.2 x α1 α2 hx h1 h2
      exact ⟨hβ_ord, injects_sub_right hβA hAsub⟩
    · rintro ⟨hβ_ord, f, hf⟩
      -- Pull back `∈` along `f : β ↪ lam` to get `(A, R)` with `A ⊆ lam`, `R ⊆ lam × lam`!
      let ranF : SFormula := ex 20 (mem 20 2 ⊓ pairIn 3 20 0)
      have hSafeRan : Safe ranF :=
        safe_ex (safe_inf (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))
          (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      let vβf : ℕ → M := Function.update (Function.update (fun _ => lam) 2 β) 3 f
      obtain ⟨A, hA⟩ := ax_sep hM ranF 0 (by omega) hSafeRan lam vβf
      have hAspec : ∀ x : M, MemZ x A ↔ MemZ x lam ∧ ∃ α : M, MemZ α β ∧ PairInZ f α x := fun x => by
        rw [hA x]
        simp only [ranF, realize_ex, Formula.realize_inf, realize_mem,
          r_pairIn (f := 3) (a := 20) (b := 0) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
        simp [vβf]
      let relF : SFormula := ex 20 (ex 21 (ex 22 (ex 23
        (mem 20 2 ⊓ mem 21 2 ⊓ mem 20 21 ⊓ pairIn 3 20 22 ⊓ pairIn 3 21 23 ⊓ isPair 0 22 23))))
      have hSafeRel : Safe relF :=
        safe_ex (safe_ex (safe_ex (safe_ex (safe_inf (safe_inf (safe_inf (safe_inf (safe_inf
          (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))
          (safe_mem (Or.inl (by omega)) (Or.inl (by omega))))
          (safe_mem (Or.inl (by omega)) (Or.inl (by omega))))
          (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
          (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
          (safe_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))))
      obtain ⟨R, hR⟩ := ax_sep hM relF 0 (by omega) hSafeRel L2 vβf
      have hRspec : ∀ x y : M, PairInZ R x y ↔
          MemZ x lam ∧ MemZ y lam ∧ ∃ α γ : M, MemZ α β ∧ MemZ γ β ∧ MemZ α γ ∧
            PairInZ f α x ∧ PairInZ f γ y := fun x y => by
        constructor
        · rintro ⟨p, hp, hpR⟩
          obtain ⟨hpL2, hrel⟩ := (hR p).mp hpR
          obtain ⟨a, b, haL, hbL, hp'⟩ := (hL2 p).mp hpL2
          obtain ⟨rfl, rfl⟩ := kpair_inj hM hp hp'
          simp only [relF, realize_ex, Formula.realize_inf, realize_mem,
            r_pairIn (f := 3) (a := 20) (b := 22) _ (by omega)
              ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
            r_pairIn (f := 3) (a := 21) (b := 23) _ (by omega)
              ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
            r_isPair (z := 0) (a := 22) (b := 23) _ (by omega)
              ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩] at hrel
          simp only [vβf, Function.update_self,
            Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
            Function.update_of_ne (by omega : (0 : ℕ) ≠ 21),
            Function.update_of_ne (by omega : (0 : ℕ) ≠ 22),
            Function.update_of_ne (by omega : (0 : ℕ) ≠ 23),
            Function.update_of_ne (by omega : (2 : ℕ) ≠ 0),
            Function.update_of_ne (by omega : (2 : ℕ) ≠ 20),
            Function.update_of_ne (by omega : (2 : ℕ) ≠ 21),
            Function.update_of_ne (by omega : (2 : ℕ) ≠ 22),
            Function.update_of_ne (by omega : (2 : ℕ) ≠ 23),
            Function.update_of_ne (by omega : (3 : ℕ) ≠ 0),
            Function.update_of_ne (by omega : (3 : ℕ) ≠ 20),
            Function.update_of_ne (by omega : (3 : ℕ) ≠ 21),
            Function.update_of_ne (by omega : (3 : ℕ) ≠ 22),
            Function.update_of_ne (by omega : (3 : ℕ) ≠ 23),
            Function.update_of_ne (by omega : (20 : ℕ) ≠ 21),
            Function.update_of_ne (by omega : (20 : ℕ) ≠ 22),
            Function.update_of_ne (by omega : (20 : ℕ) ≠ 23),
            Function.update_of_ne (by omega : (21 : ℕ) ≠ 22),
            Function.update_of_ne (by omega : (21 : ℕ) ≠ 23),
            Function.update_of_ne (by omega : (22 : ℕ) ≠ 23)] at hrel
          obtain ⟨α, γ, x', y', ⟨⟨⟨⟨⟨hαβ, hγβ⟩, hαγ⟩, h1⟩, h2⟩, hp''⟩⟩ := hrel
          obtain ⟨rfl, rfl⟩ := kpair_inj hM hp hp''
          exact ⟨haL, hbL, α, γ, hαβ, hγβ, hαγ, h1, h2⟩
        · rintro ⟨hxL, hyL, α, γ, hαβ, hγβ, hαγ, h1, h2⟩
          obtain ⟨p, hp⟩ := exists_kpair hM x y
          refine ⟨p, hp, (hR p).mpr ⟨(hL2 p).mpr ⟨x, y, hxL, hyL, hp⟩, ?_⟩⟩
          simp only [relF, realize_ex, Formula.realize_inf, realize_mem,
            r_pairIn (f := 3) (a := 20) (b := 22) _ (by omega)
              ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
            r_pairIn (f := 3) (a := 21) (b := 23) _ (by omega)
              ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
            r_isPair (z := 0) (a := 22) (b := 23) _ (by omega)
              ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩]
          refine ⟨α, γ, x, y, ?_⟩
          simp [vβf, hαβ, hγβ, hαγ, h1, h2, hp]
      -- Verify `IsWO A R` and `IsIsoOrd β A R`!
      have hwoAR : IsWO A R := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro x hxA hrx
          obtain ⟨_, _, α, γ, hαβ, hγβ, hαγ, h1, h2⟩ := (hRspec x x).mp hrx
          have h_eq := hf.2 α γ x hαβ hγβ h1 h2
          rw [h_eq] at hαγ
          exact mem_irrefl hM γ hαγ
        · intro x y z _ _ _ h1 h2
          obtain ⟨hxL, _, α₁, γ₁, hα1, hγ1, h1lt, f1, f2⟩ := (hRspec x y).mp h1
          obtain ⟨_, hzL, α₂, γ₂, hα2, hγ2, h2lt, f3, f4⟩ := (hRspec y z).mp h2
          have h_eq : γ₁ = α₂ := hf.2 γ₁ α₂ y hγ1 hα2 f2 f3
          rw [h_eq] at h1lt
          exact (hRspec x z).mpr ⟨hxL, hzL, α₁, γ₂, hα1, hγ2,
            (ord_mem hβ_ord hγ2).1 α₂ h2lt α₁ h1lt, f1, f4⟩
        · intro x y hxA hyA hne
          obtain ⟨hxL, α, hαβ, hfα⟩ := (hAspec x).mp hxA
          obtain ⟨hyL, γ, hγβ, hfγ⟩ := (hAspec y).mp hyA
          rcases ord_trichotomy hM (ord_mem hβ_ord hαβ) (ord_mem hβ_ord hγβ) with h | h | h
          · exact Or.inl ((hRspec x y).mpr ⟨hxL, hyL, α, γ, hαβ, hγβ, h, hfα, hfγ⟩)
          · rw [h] at hfα
            exact absurd (hf.1.2 γ x y hγβ hfα hfγ) hne
          · exact Or.inr ((hRspec y x).mpr ⟨hyL, hxL, γ, α, hγβ, hαβ, h, hfγ, hfα⟩)
        · intro X hXsub ⟨x₀, hx₀X⟩
          -- Preimage `Y = {α ∈ β | ∃ x ∈ X, PairInZ f α x}` is nonempty set of ordinals!
          let preF : SFormula := ex 20 (mem 20 4 ⊓ pairIn 3 0 20)
          have hSafePre : Safe preF :=
            safe_ex (safe_inf (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))
              (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
          let vX : ℕ → M := Function.update vβf 4 X
          obtain ⟨Y, hY⟩ := ax_sep hM preF 0 (by omega) hSafePre β vX
          have hYspec : ∀ α : M, MemZ α Y ↔ MemZ α β ∧ ∃ x : M, MemZ x X ∧ PairInZ f α x := fun α => by
            rw [hY α]
            simp only [preF, realize_ex, Formula.realize_inf, realize_mem,
              r_pairIn (f := 3) (a := 0) (b := 20) _ (by omega)
                ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
            simp [vX, vβf]
          obtain ⟨_, α₀, hα₀β, hfα₀⟩ := (hAspec x₀).mp (hXsub x₀ hx₀X)
          obtain ⟨α, hαY, hαmin⟩ := ord_min_set hM Y (fun γ hγ => ord_mem hβ_ord ((hYspec γ).mp hγ).1)
            ⟨α₀, (hYspec α₀).mpr ⟨hα₀β, x₀, hx₀X, hfα₀⟩⟩
          obtain ⟨hαβ, m, hmX, hfαm⟩ := (hYspec α).mp hαY
          refine ⟨m, hmX, fun y hyX hry => ?_⟩
          obtain ⟨_, _, γ₁, γ₂, hγ1, hγ2, hlt, hf1, hf2⟩ := (hRspec y m).mp hry
          have h_eq : γ₂ = α := hf.2 γ₂ α m hγ2 hαβ hf2 hfαm
          rw [h_eq] at hlt
          exact hαmin γ₁ ((hYspec γ₁).mpr ⟨hγ1, y, hyX, hf1⟩) hlt
      -- Build inverse `e : A → β` by `ax_graph` with `mem 1 β ∧ pairIn f 1 0`!
      let invF2 : SFormula := mem 1 2 ⊓ pairIn 3 1 0
      have hSafeInv2 : Safe invF2 :=
        safe_inf (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))
          (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
      have hinv2 : ∀ x α : M, Formula.Realize invF2 (Function.update (Function.update vβf 0 x) 1 α) ↔
          MemZ α β ∧ PairInZ f α x := fun x α => by
        simp only [invF2, Formula.realize_inf, realize_mem,
          r_pairIn (f := 3) (a := 1) (b := 0) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
        simp [vβf]
      obtain ⟨e, _, he⟩ := ax_graph hM invF2 hSafeInv2 A vβf fun x hxA => by
        obtain ⟨_, α, hαβ, hfα⟩ := (hAspec x).mp hxA
        refine ⟨α, (hinv2 x α).mpr ⟨hαβ, hfα⟩, fun α' hα' => ?_⟩
        obtain ⟨hα'β, hfα'⟩ := (hinv2 x α').mp hα'
        exact hf.2 α' α x hα'β hαβ hfα' hfα
      have hiso : IsIsoOrd β A R := by
        refine ⟨hβ_ord, e, ⟨⟨fun x hxA => ?_, fun x a1 a2 _ p1 p2 => ?_⟩,
          fun x1 x2 a _ _ p1 p2 => ?_⟩, fun α hαβ => ?_, fun x y a b hxA hyA p1 p2 => ?_⟩
        · obtain ⟨_, α, hαβ, hfα⟩ := (hAspec x).mp hxA
          exact ⟨α, hαβ, (he x α).mpr ⟨hxA, (hinv2 x α).mpr ⟨hαβ, hfα⟩⟩⟩
        · obtain ⟨ha1, hf1⟩ := (hinv2 x a1).mp ((he x a1).mp p1).2
          obtain ⟨ha2, hf2⟩ := (hinv2 x a2).mp ((he x a2).mp p2).2
          exact hf.2 a1 a2 x ha1 ha2 hf1 hf2
        · obtain ⟨ha, hf1⟩ := (hinv2 x1 a).mp ((he x1 a).mp p1).2
          obtain ⟨_, hf2⟩ := (hinv2 x2 a).mp ((he x2 a).mp p2).2
          exact hf.1.2 a x1 x2 ha hf1 hf2
        · obtain ⟨x, hxL, hfα⟩ := hf.1.1 α hαβ
          have hxA : MemZ x A := (hAspec x).mpr ⟨hxL, α, hαβ, hfα⟩
          exact ⟨x, hxA, (he x α).mpr ⟨hxA, (hinv2 x α).mpr ⟨hαβ, hfα⟩⟩⟩
        · obtain ⟨haβ, hfa⟩ := (hinv2 x a).mp ((he x a).mp p1).2
          obtain ⟨hbβ, hfb⟩ := (hinv2 y b).mp ((he y b).mp p2).2
          obtain ⟨hxL, _⟩ := (hAspec x).mp hxA
          obtain ⟨hyL, _⟩ := (hAspec y).mp hyA
          constructor
          · intro hxy
            obtain ⟨_, _, α, γ, hαβ, hγβ, hαγ, h1, h2⟩ := (hRspec x y).mp hxy
            rw [hf.2 a α x haβ hαβ hfa h1, hf.2 b γ y hbβ hγβ hfb h2]
            exact hαγ
          · intro hab
            exact (hRspec x y).mpr ⟨hxL, hyL, a, b, haβ, hbβ, hab, hfa, hfb⟩
      obtain ⟨p, hp⟩ := exists_kpair hM A R
      have hpW : MemZ p W := (hW p).mpr ⟨A, R, (hP1 A).mpr fun x hx => ((hAspec x).mp hx).1,
        (hP2 R).mpr fun q hq => ((hR q).mp hq).1, hp⟩
      have hpWO : MemZ p WO := (hWOspec p).mpr ⟨hpW, A, R, hp, hwoAR⟩
      exact (hμ β).mpr ⟨p, hpWO, (hcolOrd p β).mpr ⟨A, R, hp, hiso⟩⟩
  -- `μ` is an ordinal and `IsHartogsZ μ lam`!
  have hμ_ord : IsOrdZ μ := by
    refine ⟨?_, ?_⟩
    · intro β hβμ γ hγβ
      obtain ⟨hβ_ord, hβ_inj⟩ := (hμ_char β).mp hβμ
      exact (hμ_char γ).mpr ⟨ord_mem hβ_ord hγβ, injects_sub_left (hβ_ord.1 γ hγβ) hβ_inj⟩
    · intro β hβμ
      exact ((hμ_char β).mp hβμ).1.1
  refine ⟨μ, hμ_ord, ?_, fun β hβμ => ((hμ_char β).mp hβμ).2⟩
  intro hinj
  exact mem_irrefl hM μ ((hμ_char μ).mpr ⟨hμ_ord, hinj⟩)

/-- Every infinite cardinal is a limit ordinal (has no immediate predecessor). -/
private lemma inf_card_limit {w θ : M} (hw : IsOmegaZ w) (hθ : IsCardZ θ) (hinf : SubZ w θ) :
    ∀ η : M, MemZ η θ → ∀ s : M, IsSuccZ s η → MemZ s θ := by
  intro η hηθ s hs
  have hs_ord : IsOrdZ s := ord_succ (ord_mem hθ.1 hηθ) hs
  rcases ord_trichotomy hM hs_ord hθ.1 with h | h | h
  · exact h
  · exfalso
    -- `θ = s = η ∪ {η}`, and `w ⊆ η` (since `w` is inductive, if `η ∈ w` then `s = θ ∈ w`, contradicting `SubZ w θ`!).
    have hw_sub_η : SubZ w η := by
      rcases ord_trichotomy hM (omega_ord hM hw) (ord_mem hθ.1 hηθ) with hlt | heq | hgt
      · exact (ord_mem hθ.1 hηθ).1 w hlt
      · rw [heq]; exact fun _ hx => hx
      · obtain ⟨s', hs', hs'w⟩ := hw.1.2 η hgt
        have hs_eq : s = s' := ax_ext hM s s' fun z => by rw [hs z, hs' z]
        rw [← h, hs_eq] at hinf
        exact absurd (hinf s' hs'w) (mem_irrefl hM s')
    -- Shift `η ↦ 0`, `n ∈ w ↦ n + 1`, `x ∉ w ∪ {η} ↦ x` to inject `θ = η ∪ {η}` into `η`!
    obtain ⟨e0, he0, he0w⟩ := hw.1.1
    let shF : SFormula :=
      (eq 0 2 ⊓ eq 1 3) ⊔
      (mem 0 4 ⊓ isSucc 1 0) ⊔
      (∼(eq 0 2) ⊓ ∼(mem 0 4) ⊓ eq 1 0)
    have hSafeSh : Safe shF :=
      safe_sup (safe_sup
        (safe_inf (safe_eq (Or.inl (by omega)) (Or.inl (by omega)))
          (safe_eq (Or.inl (by omega)) (Or.inl (by omega))))
        (safe_inf (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))
          (safe_isSucc (Or.inl (by omega)) (Or.inl (by omega)))))
        (safe_inf (safe_inf (safe_not (safe_eq (Or.inl (by omega)) (Or.inl (by omega))))
          (safe_not (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))))
          (safe_eq (Or.inl (by omega)) (Or.inl (by omega))))
    let vsh : ℕ → M := Function.update (Function.update (Function.update (fun _ => θ) 2 η) 3 e0) 4 w
    have hsh : ∀ x y : M, Formula.Realize shF (Function.update (Function.update vsh 0 x) 1 y) ↔
        (x = η ∧ y = e0) ∨ (MemZ x w ∧ IsSuccZ y x) ∨ (x ≠ η ∧ ¬ MemZ x w ∧ y = x) := fun x y => by
      simp only [shF, Formula.realize_sup, Formula.realize_inf, Formula.realize_not,
        realize_eq, realize_mem, r_isSucc (s := 1) (z := 0) _ (by omega) (by omega)]
      simp [vsh, or_assoc, and_assoc]
    have hη_not_w : ¬ MemZ η w := fun hηw => mem_irrefl hM η (hw_sub_η η hηw)
    obtain ⟨f, _, hf⟩ := ax_graph hM shF hSafeSh θ vsh fun x _ => by
      by_cases hxη : x = η
      · refine ⟨e0, (hsh x e0).mpr (Or.inl ⟨hxη, rfl⟩), fun y hy => ?_⟩
        rcases (hsh x y).mp hy with ⟨_, rfl⟩ | ⟨hxw, _⟩ | ⟨hne, _⟩
        · rfl
        · exact absurd (hxη ▸ hxw) hη_not_w
        · exact absurd hxη hne
      · by_cases hxw : MemZ x w
        · obtain ⟨sx, hsx, _⟩ := hw.1.2 x hxw
          refine ⟨sx, (hsh x sx).mpr (Or.inr (Or.inl ⟨hxw, hsx⟩)), fun y hy => ?_⟩
          rcases (hsh x y).mp hy with ⟨h1, _⟩ | ⟨_, hsy⟩ | ⟨_, hnot, _⟩
          · exact absurd h1 hxη
          · exact ax_ext hM y sx fun z => by rw [hsy z, hsx z]
          · exact absurd hxw hnot
        · refine ⟨x, (hsh x x).mpr (Or.inr (Or.inr ⟨hxη, hxw, rfl⟩)), fun y hy => ?_⟩
          rcases (hsh x y).mp hy with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, _, rfl⟩
          · exact absurd h1 hxη
          · exact absurd h2 hxw
          · rfl
    refine hθ.2 η hηθ ⟨f, ⟨fun x hxθ => ?_, fun x y1 y2 hxθ p1 p2 => ?_⟩,
      fun x1 x2 y hx1 hx2 p1 p2 => ?_⟩
    · by_cases hxη : x = η
      · exact ⟨e0, hw_sub_η e0 he0w, (hf x e0).mpr ⟨hxθ, (hsh x e0).mpr (Or.inl ⟨hxη, rfl⟩)⟩⟩
      · by_cases hxw : MemZ x w
        · obtain ⟨sx, hsx, hsxw⟩ := hw.1.2 x hxw
          exact ⟨sx, hw_sub_η sx hsxw, (hf x sx).mpr ⟨hxθ, (hsh x sx).mpr (Or.inr (Or.inl ⟨hxw, hsx⟩))⟩⟩
        · have hxη' : MemZ x η := ((hs x).mp (h ▸ hxθ)).resolve_right hxη
          exact ⟨x, hxη', (hf x x).mpr ⟨hxθ, (hsh x x).mpr (Or.inr (Or.inr ⟨hxη, hxw, rfl⟩))⟩⟩
    · have h1 := (hsh x y1).mp ((hf x y1).mp p1).2
      have h2 := (hsh x y2).mp ((hf x y2).mp p2).2
      rcases h1 with ⟨rfl, rfl⟩ | ⟨hxw, hs1⟩ | ⟨hne, hnw, rfl⟩
      · rcases h2 with ⟨_, rfl⟩ | ⟨hxw, _⟩ | ⟨hne, _⟩
        · rfl
        · exact absurd hxw hη_not_w
        · exact absurd rfl hne
      · rcases h2 with ⟨rfl, _⟩ | ⟨_, hs2⟩ | ⟨_, hnw, _⟩
        · exact absurd hxw hη_not_w
        · exact ax_ext hM y1 y2 fun z => by rw [hs1 z, hs2 z]
        · exact absurd hxw hnw
      · rcases h2 with ⟨h1', _⟩ | ⟨h2', _⟩ | ⟨_, _, rfl⟩
        · exact absurd h1' hne
        · exact absurd h2' hnw
        · rfl
    · have h1 := (hsh x1 y).mp ((hf x1 y).mp p1).2
      have h2 := (hsh x2 y).mp ((hf x2 y).mp p2).2
      rcases h1 with ⟨hx1η, hye⟩ | ⟨hx1w, hs1⟩ | ⟨_, hnw1, hyx1⟩
      · rcases h2 with ⟨hx2η, _⟩ | ⟨_, hs2⟩ | ⟨_, hnw2, hyx2⟩
        · exact hx1η.trans hx2η.symm
        · rw [hye] at hs2; exact absurd ((hs2 x2).mpr (Or.inr rfl)) (he0 x2)
        · rw [hye] at hyx2; exact absurd (hyx2 ▸ he0w) hnw2
      · rcases h2 with ⟨_, hye⟩ | ⟨hx2w, hs2⟩ | ⟨_, hnw2, hyx2⟩
        · rw [hye] at hs1; exact absurd ((hs1 x1).mpr (Or.inr rfl)) (he0 x1)
        · -- `IsSuccZ y x1` and `IsSuccZ y x2` for ordinals `x1, x2` implies `x1 = x2`!
          have hx1_ord := omega_mem_ord hM hw x1 hx1w
          have hx2_ord := omega_mem_ord hM hw x2 hx2w
          rcases ord_trichotomy hM hx1_ord hx2_ord with hlt | heq | hgt
          · have h1' : MemZ x2 y := (hs2 x2).mpr (Or.inr rfl)
            rcases (hs1 x2).mp h1' with h21 | rfl
            · exact absurd hlt (fun h => mem_asymm hM h h21)
            · rfl
          · exact heq
          · have h2' : MemZ x1 y := (hs1 x1).mpr (Or.inr rfl)
            rcases (hs2 x1).mp h2' with h12 | rfl
            · exact absurd hgt (fun h => mem_asymm hM h h12)
            · rfl
        · obtain ⟨sx1, hsx1, hsx1w⟩ := hw.1.2 x1 hx1w
          have hy_eq : y = sx1 := ax_ext hM y sx1 fun z => by rw [hs1 z, hsx1 z]
          rw [hy_eq] at hyx2
          exact absurd (hyx2 ▸ hsx1w) hnw2
      · rcases h2 with ⟨_, hye⟩ | ⟨hx2w, hs2⟩ | ⟨_, _, hyx2⟩
        · rw [hye] at hyx1; exact absurd (hyx1 ▸ he0w) hnw1
        · obtain ⟨sx2, hsx2, hsx2w⟩ := hw.1.2 x2 hx2w
          have hy_eq : y = sx2 := ax_ext hM y sx2 fun z => by rw [hs2 z, hsx2 z]
          rw [hy_eq] at hyx1
          exact absurd (hyx1 ▸ hsx2w) hnw1
        · exact hyx1.symm.trans hyx2
  · exfalso
    rcases (hs θ).mp h with hθη | rfl
    · exact mem_asymm hM hηθ hθη
    · exact mem_irrefl hM θ hηθ

/-- Product monotonicity for injections: `A ↪ B` implies `A × A ↪ B × B`. -/
private lemma injects_prod_self {A B PA PB : M} (hAB : InjectsZ A B)
    (hPA : ∀ p : M, MemZ p PA ↔ ∃ a b : M, MemZ a A ∧ MemZ b A ∧ IsPairZ p a b)
    (hPB : ∀ p : M, MemZ p PB ↔ ∃ a b : M, MemZ a B ∧ MemZ b B ∧ IsPairZ p a b) :
    InjectsZ PA PB := by
  obtain ⟨f, hf⟩ := hAB
  let prodF : SFormula := ex 20 (ex 21 (ex 22 (ex 23
    (isPair 0 20 21 ⊓ pairIn 2 20 22 ⊓ pairIn 2 21 23 ⊓ isPair 1 22 23))))
  have hSafe : Safe prodF :=
    safe_ex (safe_ex (safe_ex (safe_ex (safe_inf (safe_inf (safe_inf
      (safe_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
      (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (safe_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))))
  let vf : ℕ → M := Function.update (fun _ => A) 2 f
  have hprod : ∀ p q : M, Formula.Realize prodF (Function.update (Function.update vf 0 p) 1 q) ↔
      ∃ a b c d : M, IsPairZ p a b ∧ PairInZ f a c ∧ PairInZ f b d ∧ IsPairZ q c d := fun p q => by
    simp only [prodF, realize_ex, Formula.realize_inf,
      r_isPair (z := 0) (a := 20) (b := 21) _ (by omega)
        ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
      r_pairIn (f := 2) (a := 20) (b := 22) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_pairIn (f := 2) (a := 21) (b := 23) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_isPair (z := 1) (a := 22) (b := 23) _ (by omega)
        ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩]
    simp [vf, and_assoc]
  obtain ⟨g, _, hg⟩ := ax_graph hM prodF hSafe PA vf fun p hp => by
    obtain ⟨a, b, haA, hbA, hpair⟩ := (hPA p).mp hp
    obtain ⟨c, _, hfac⟩ := hf.1.1 a haA
    obtain ⟨d, _, hfbd⟩ := hf.1.1 b hbA
    obtain ⟨q, hq⟩ := exists_kpair hM c d
    refine ⟨q, (hprod p q).mpr ⟨a, b, c, d, hpair, hfac, hfbd, hq⟩, fun q' hq' => ?_⟩
    obtain ⟨a', b', c', d', hp', h1', h2', hq'p⟩ := (hprod p q').mp hq'
    obtain ⟨rfl, rfl⟩ := kpair_inj hM hpair hp'
    rw [hf.1.2 a c' c haA h1' hfac, hf.1.2 b d' d hbA h2' hfbd] at hq'p
    exact kpair_unique hM hq'p hq
  refine ⟨g, ⟨fun p hp => ?_, fun p q1 q2 hp p1 p2 => ?_⟩, fun p1 p2 q hp1 hp2 r1 r2 => ?_⟩
  · obtain ⟨a, b, haA, hbA, hpair⟩ := (hPA p).mp hp
    obtain ⟨c, hcB, hfac⟩ := hf.1.1 a haA
    obtain ⟨d, hdB, hfbd⟩ := hf.1.1 b hbA
    obtain ⟨q, hq⟩ := exists_kpair hM c d
    exact ⟨q, (hPB q).mpr ⟨c, d, hcB, hdB, hq⟩,
      (hg p q).mpr ⟨hp, (hprod p q).mpr ⟨a, b, c, d, hpair, hfac, hfbd, hq⟩⟩⟩
  · obtain ⟨a, b, haA, hbA, hpair⟩ := (hPA p).mp hp
    obtain ⟨a1, b1, c1, d1, hp1', h1a, h1b, hq1⟩ := (hprod p q1).mp ((hg p q1).mp p1).2
    obtain ⟨a2, b2, c2, d2, hp2', h2a, h2b, hq2⟩ := (hprod p q2).mp ((hg p q2).mp p2).2
    obtain ⟨rfl, rfl⟩ := kpair_inj hM hpair hp1'
    obtain ⟨rfl, rfl⟩ := kpair_inj hM hpair hp2'
    rw [hf.1.2 a c1 c2 haA h1a h2a, hf.1.2 b d1 d2 hbA h1b h2b] at hq1
    exact kpair_unique hM hq1 hq2
  · obtain ⟨a1, b1, ha1, hb1, hp1'⟩ := (hPA p1).mp hp1
    obtain ⟨a2, b2, ha2, hb2, hp2'⟩ := (hPA p2).mp hp2
    obtain ⟨a1', b1', c1, d1, hp1'', h1a, h1b, hq1⟩ := (hprod p1 q).mp ((hg p1 q).mp r1).2
    obtain ⟨a2', b2', c2, d2, hp2'', h2a, h2b, hq2⟩ := (hprod p2 q).mp ((hg p2 q).mp r2).2
    obtain ⟨rfl, rfl⟩ := kpair_inj hM hp1' hp1''
    obtain ⟨rfl, rfl⟩ := kpair_inj hM hp2' hp2''
    obtain ⟨rfl, rfl⟩ := kpair_inj hM hq1 hq2
    rw [hf.2 a1 a2 c1 ha1 ha2 h1a h2a, hf.2 b1 b2 d1 hb1 hb2 h1b h2b] at hp1'
    exact kpair_unique hM hp1' hp2'

/-- Hessenberg's theorem in `ZF`: for every infinite cardinal `θ`, `θ × θ` injects into `θ`. -/
private lemma hessenberg {w : M} (hw : IsOmegaZ w) :
    ∀ θ P : M, IsCardZ θ → SubZ w θ →
      (∀ p : M, MemZ p P ↔ ∃ a b : M, MemZ a θ ∧ MemZ b θ ∧ IsPairZ p a b) →
      InjectsZ P θ := by
  -- Proof by minimal counterexample using `ord_min_def`!
  let badCardF : SFormula :=
    isCardF 0 ⊓ subset 2 0 ⊓ ex 20 (isCartProdF 20 0 0 ⊓ ∼(injects 20 0))
  have hSafeBad : Safe badCardF :=
    safe_inf (safe_inf (safe_isCardF (Or.inl (by omega)))
      (safe_subset (Or.inl (by omega)) (Or.inl (by omega))))
      (safe_ex (safe_inf (safe_isCartProdF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
        (safe_not (safe_injects (Or.inl (by omega)) (Or.inl (by omega))))))
  let vw : ℕ → M := Function.update (fun _ => w) 2 w
  have hbad : ∀ θ : M, Formula.Realize badCardF (Function.update vw 0 θ) ↔
      IsCardZ θ ∧ SubZ w θ ∧ ∃ P : M,
        (∀ p : M, MemZ p P ↔ ∃ a b : M, MemZ a θ ∧ MemZ b θ ∧ IsPairZ p a b) ∧ ¬ InjectsZ P θ :=
    fun θ => by
      simp only [badCardF, Formula.realize_inf, realize_ex, Formula.realize_not,
        r_isCardF (κ := 0) _ (by omega),
        r_subset (x := 2) (y := 0) _ (by omega) (by omega),
        r_isCartProdF (P := 20) (A := 0) (B := 0) _ (by omega) (by omega) (by omega),
        r_injects (x := 20) (y := 0) _ (Or.inl (by omega)) (Or.inl (by omega))]
      simp [vw, and_assoc]
  intro θ₀ P₀ hθ₀ hinf₀ hP₀
  by_contra hno₀
  obtain ⟨θ, hθ_ord, hθ_bad, hθ_min⟩ := ord_min_def hM badCardF hSafeBad vw θ₀ hθ₀.1
    ((hbad θ₀).mpr ⟨hθ₀, hinf₀, P₀, hP₀, hno₀⟩)
  obtain ⟨hθ_card, hθ_inf, P, hP, hnoP⟩ := (hbad θ).mp hθ_bad
  -- Define Gödel's canonical well-ordering `R` on `P = θ × θ`!
  obtain ⟨P2, hP2⟩ := exists_cartProd hM P P
  let maxLtF (a b c d : ℕ) : SFormula := (mem a c ⊔ mem a d) ⊓ (mem b c ⊔ mem b d)
  let godelF : SFormula := ex 20 (ex 21 (ex 22 (ex 23 (ex 24 (ex 25
    (isPair 0 20 21 ⊓ isPair 20 22 23 ⊓ isPair 21 24 25 ⊓
      (maxLtF 22 23 24 25 ⊔
        (∼(maxLtF 22 23 24 25) ⊓ ∼(maxLtF 24 25 22 23) ⊓
          (mem 22 24 ⊔ (eq 22 24 ⊓ mem 23 25))))))))))
  have hSafeMax : ∀ a b c d : ℕ, SafeVar a → SafeVar b → SafeVar c → SafeVar d → Safe (maxLtF a b c d) :=
    fun _ _ _ _ ha hb hc hd => safe_inf (safe_sup (safe_mem ha hc) (safe_mem ha hd))
      (safe_sup (safe_mem hb hc) (safe_mem hb hd))
  have hSafeGodel : Safe godelF :=
    safe_ex (safe_ex (safe_ex (safe_ex (safe_ex (safe_ex (safe_inf (safe_inf (safe_inf
      (safe_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
      (safe_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (safe_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (safe_sup (hSafeMax 22 23 24 25 (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
        (safe_inf (safe_inf
          (safe_not (hSafeMax 22 23 24 25 (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
          (safe_not (hSafeMax 24 25 22 23 (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
          (safe_sup (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))
            (safe_inf (safe_eq (Or.inl (by omega)) (Or.inl (by omega)))
              (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))))))))))))
  obtain ⟨R, hR⟩ := ax_sep hM godelF 0 (by omega) hSafeGodel P2 (fun _ => θ)
  let MaxLt (a b c d : M) : Prop := (MemZ a c ∨ MemZ a d) ∧ (MemZ b c ∨ MemZ b d)
  let GLt (a b c d : M) : Prop :=
    MaxLt a b c d ∨ (¬ MaxLt a b c d ∧ ¬ MaxLt c d a b ∧ (MemZ a c ∨ (a = c ∧ MemZ b d)))
  -- Helper: max of two ordinals!
  have ord_max : ∀ a b : M, IsOrdZ a → IsOrdZ b →
      ∃ m : M, (m = a ∨ m = b) ∧ IsOrdZ m ∧ (MemZ a m ∨ a = m) ∧ (MemZ b m ∨ b = m) := by
    intro a b ha hb
    rcases ord_trichotomy hM ha hb with h | h | h
    · exact ⟨b, Or.inr rfl, hb, Or.inl h, Or.inr rfl⟩
    · exact ⟨a, Or.inl rfl, ha, Or.inr rfl, Or.inr h.symm⟩
    · exact ⟨a, Or.inl rfl, ha, Or.inr rfl, Or.inl h⟩
  have maxLt_iff : ∀ a b c d m1 m2 : M,
      IsOrdZ a → IsOrdZ b → IsOrdZ c → IsOrdZ d →
      (m1 = a ∨ m1 = b) → (MemZ a m1 ∨ a = m1) → (MemZ b m1 ∨ b = m1) →
      (m2 = c ∨ m2 = d) → (MemZ c m2 ∨ c = m2) → (MemZ d m2 ∨ d = m2) →
      (MaxLt a b c d ↔ MemZ m1 m2) := by
    intro a b c d m1 m2 ha hb hc hd hm1 ha1 hb1 hm2 hc2 hd2
    have hm1_ord : IsOrdZ m1 := hm1.elim (· ▸ ha) (· ▸ hb)
    have hm2_ord : IsOrdZ m2 := hm2.elim (· ▸ hc) (· ▸ hd)
    have le_trans : ∀ x y z : M, IsOrdZ z → (MemZ x y ∨ x = y) → MemZ y z → MemZ x z := by
      intro x y z hz hxy hyz
      rcases hxy with h | rfl
      · exact hz.1 y hyz x h
      · exact hyz
    have lt_le_trans : ∀ x y z : M, IsOrdZ z → MemZ x y → (MemZ y z ∨ y = z) → MemZ x z := by
      intro x y z hz hxy hyz
      rcases hyz with h | rfl
      · exact hz.1 y h x hxy
      · exact hxy
    constructor
    · rintro ⟨hac | had, hbc | hbd⟩
      · rcases hm1 with hm1 | hm1 <;> rw [hm1]
        · exact lt_le_trans a c m2 hm2_ord hac hc2
        · exact lt_le_trans b c m2 hm2_ord hbc hc2
      · rcases hm1 with hm1 | hm1 <;> rw [hm1]
        · exact lt_le_trans a c m2 hm2_ord hac hc2
        · exact lt_le_trans b d m2 hm2_ord hbd hd2
      · rcases hm1 with hm1 | hm1 <;> rw [hm1]
        · exact lt_le_trans a d m2 hm2_ord had hd2
        · exact lt_le_trans b c m2 hm2_ord hbc hc2
      · rcases hm1 with hm1 | hm1 <;> rw [hm1]
        · exact lt_le_trans a d m2 hm2_ord had hd2
        · exact lt_le_trans b d m2 hm2_ord hbd hd2
    · intro h12
      rcases hm2 with hm2 | hm2 <;> rw [hm2] at h12
      · exact ⟨Or.inl (le_trans a m1 c hc ha1 h12), Or.inl (le_trans b m1 c hc hb1 h12)⟩
      · exact ⟨Or.inr (le_trans a m1 d hd ha1 h12), Or.inr (le_trans b m1 d hd hb1 h12)⟩
  have hRspec : ∀ p q : M, MemZ p P → MemZ q P →
      (PairInZ R p q ↔ ∃ a b c d : M, IsPairZ p a b ∧ IsPairZ q c d ∧ GLt a b c d) := by
    intro p q hpP hqP
    constructor
    · rintro ⟨pq, hpq, hpqR⟩
      have hgod := ((hR pq).mp hpqR).2
      simp only [godelF, maxLtF, realize_ex, Formula.realize_inf, Formula.realize_sup,
        Formula.realize_not, realize_mem, realize_eq,
        r_isPair (z := 0) (a := 20) (b := 21) _ (by omega)
          ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
        r_isPair (z := 20) (a := 22) (b := 23) _ (by omega)
          ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
        r_isPair (z := 21) (a := 24) (b := 25) _ (by omega)
          ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩] at hgod
      simp only [Function.update_self,
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 21),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 22),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 23),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 24),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 25),
        Function.update_of_ne (by omega : (20 : ℕ) ≠ 21),
        Function.update_of_ne (by omega : (20 : ℕ) ≠ 22),
        Function.update_of_ne (by omega : (20 : ℕ) ≠ 23),
        Function.update_of_ne (by omega : (20 : ℕ) ≠ 24),
        Function.update_of_ne (by omega : (20 : ℕ) ≠ 25),
        Function.update_of_ne (by omega : (21 : ℕ) ≠ 22),
        Function.update_of_ne (by omega : (21 : ℕ) ≠ 23),
        Function.update_of_ne (by omega : (21 : ℕ) ≠ 24),
        Function.update_of_ne (by omega : (21 : ℕ) ≠ 25),
        Function.update_of_ne (by omega : (22 : ℕ) ≠ 23),
        Function.update_of_ne (by omega : (22 : ℕ) ≠ 24),
        Function.update_of_ne (by omega : (22 : ℕ) ≠ 25),
        Function.update_of_ne (by omega : (23 : ℕ) ≠ 24),
        Function.update_of_ne (by omega : (23 : ℕ) ≠ 25),
        Function.update_of_ne (by omega : (24 : ℕ) ≠ 25)] at hgod
      obtain ⟨p', q', a, b, c, d, ⟨⟨⟨hpq', hp'⟩, hq'⟩, hglt⟩⟩ := hgod
      obtain ⟨rfl, rfl⟩ := kpair_inj hM hpq hpq'
      refine ⟨a, b, c, d, hp', hq', ?_⟩
      rcases hglt with h1 | ⟨⟨h2, h3⟩, h4⟩
      · exact Or.inl h1
      · exact Or.inr ⟨h2, h3, h4⟩
    · rintro ⟨a, b, c, d, hp', hq', hglt⟩
      obtain ⟨pq, hpq⟩ := exists_kpair hM p q
      refine ⟨pq, hpq, (hR pq).mpr ⟨(hP2 pq).mpr ⟨p, q, hpP, hqP, hpq⟩, ?_⟩⟩
      simp only [godelF, maxLtF, realize_ex, Formula.realize_inf, Formula.realize_sup,
        Formula.realize_not, realize_mem, realize_eq,
        r_isPair (z := 0) (a := 20) (b := 21) _ (by omega)
          ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
        r_isPair (z := 20) (a := 22) (b := 23) _ (by omega)
          ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
        r_isPair (z := 21) (a := 24) (b := 25) _ (by omega)
          ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩]
      refine ⟨p, q, a, b, c, d, ?_⟩
      simp only [Function.update_self,
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 21),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 22),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 23),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 24),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 25),
        Function.update_of_ne (by omega : (20 : ℕ) ≠ 21),
        Function.update_of_ne (by omega : (20 : ℕ) ≠ 22),
        Function.update_of_ne (by omega : (20 : ℕ) ≠ 23),
        Function.update_of_ne (by omega : (20 : ℕ) ≠ 24),
        Function.update_of_ne (by omega : (20 : ℕ) ≠ 25),
        Function.update_of_ne (by omega : (21 : ℕ) ≠ 22),
        Function.update_of_ne (by omega : (21 : ℕ) ≠ 23),
        Function.update_of_ne (by omega : (21 : ℕ) ≠ 24),
        Function.update_of_ne (by omega : (21 : ℕ) ≠ 25),
        Function.update_of_ne (by omega : (22 : ℕ) ≠ 23),
        Function.update_of_ne (by omega : (22 : ℕ) ≠ 24),
        Function.update_of_ne (by omega : (22 : ℕ) ≠ 25),
        Function.update_of_ne (by omega : (23 : ℕ) ≠ 24),
        Function.update_of_ne (by omega : (23 : ℕ) ≠ 25),
        Function.update_of_ne (by omega : (24 : ℕ) ≠ 25)]
      refine ⟨⟨⟨hpq, hp'⟩, hq'⟩, ?_⟩
      rcases hglt with h1 | ⟨h2, h3, h4⟩
      · exact Or.inl h1
      · exact Or.inr ⟨⟨h2, h3⟩, h4⟩
  -- Verify `IsWO P R`!
  have hwoPR : IsWO P R := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hpP hrpp
      obtain ⟨a, b, c, d, hp1, hp2, hglt⟩ := (hRspec p p hpP hpP).mp hrpp
      obtain ⟨rfl, rfl⟩ := kpair_inj hM hp1 hp2
      obtain ⟨a0, b0, haθ, hbθ, hp0⟩ := (hP p).mp hpP
      obtain ⟨rfl, rfl⟩ := kpair_inj hM hp1 hp0
      obtain ⟨m, hm, hm_ord, ha1, hb1⟩ := ord_max a b (ord_mem hθ_ord haθ) (ord_mem hθ_ord hbθ)
      have hmlt := maxLt_iff a b a b m m (ord_mem hθ_ord haθ) (ord_mem hθ_ord hbθ)
        (ord_mem hθ_ord haθ) (ord_mem hθ_ord hbθ) hm ha1 hb1 hm ha1 hb1
      rcases hglt with h | ⟨_, _, h | ⟨_, h⟩⟩
      · exact mem_irrefl hM m (hmlt.mp h)
      · exact mem_irrefl hM a h
      · exact mem_irrefl hM b h
    · intro p q r hpP hqP hrP hpq hqr
      obtain ⟨a, b, haθ, hbθ, hp0⟩ := (hP p).mp hpP
      obtain ⟨c, d, hcθ, hdθ, hq0⟩ := (hP q).mp hqP
      obtain ⟨x, y, hxθ, hyθ, hr0⟩ := (hP r).mp hrP
      obtain ⟨a1, b1, c1, d1, h1, h2, hglt1⟩ := (hRspec p q hpP hqP).mp hpq
      obtain ⟨c2, d2, x2, y2, h3, h4, hglt2⟩ := (hRspec q r hqP hrP).mp hqr
      obtain ⟨rfl, rfl⟩ := kpair_inj hM hp0 h1
      obtain ⟨rfl, rfl⟩ := kpair_inj hM hq0 h2
      obtain ⟨rfl, rfl⟩ := kpair_inj hM hq0 h3
      obtain ⟨rfl, rfl⟩ := kpair_inj hM hr0 h4
      have ha := ord_mem hθ_ord haθ; have hb := ord_mem hθ_ord hbθ
      have hc := ord_mem hθ_ord hcθ; have hd := ord_mem hθ_ord hdθ
      have hx := ord_mem hθ_ord hxθ; have hy := ord_mem hθ_ord hyθ
      obtain ⟨m1, hm1, hm1_ord, ha1, hb1⟩ := ord_max a b ha hb
      obtain ⟨m2, hm2, hm2_ord, hc2, hd2⟩ := ord_max c d hc hd
      obtain ⟨m3, hm3, hm3_ord, hx3, hy3⟩ := ord_max x y hx hy
      have h12 := maxLt_iff a b c d m1 m2 ha hb hc hd hm1 ha1 hb1 hm2 hc2 hd2
      have h21 := maxLt_iff c d a b m2 m1 hc hd ha hb hm2 hc2 hd2 hm1 ha1 hb1
      have h23 := maxLt_iff c d x y m2 m3 hc hd hx hy hm2 hc2 hd2 hm3 hx3 hy3
      have h32 := maxLt_iff x y c d m3 m2 hx hy hc hd hm3 hx3 hy3 hm2 hc2 hd2
      have h13 := maxLt_iff a b x y m1 m3 ha hb hx hy hm1 ha1 hb1 hm3 hx3 hy3
      have h31 := maxLt_iff x y a b m3 m1 hx hy ha hb hm3 hx3 hy3 hm1 ha1 hb1
      refine (hRspec p r hpP hrP).mpr ⟨a, b, x, y, hp0, hr0, ?_⟩
      rcases hglt1 with hlt1 | ⟨hnl1, hnl1', hlex1⟩
      · have hm12 : MemZ m1 m2 := h12.mp hlt1
        rcases hglt2 with hlt2 | ⟨hnl2, hnl2', _⟩
        · exact Or.inl (h13.mpr (hm3_ord.1 m2 (h23.mp hlt2) m1 hm12))
        · have hm23 : m2 = m3 := by
            rcases ord_trichotomy hM hm2_ord hm3_ord with h | h | h
            · exact absurd (h23.mpr h) hnl2
            · exact h
            · exact absurd (h32.mpr h) hnl2'
          exact Or.inl (h13.mpr (hm23 ▸ hm12))
      · have hm12 : m1 = m2 := by
          rcases ord_trichotomy hM hm1_ord hm2_ord with h | h | h
          · exact absurd (h12.mpr h) hnl1
          · exact h
          · exact absurd (h21.mpr h) hnl1'
        rcases hglt2 with hlt2 | ⟨hnl2, hnl2', hlex2⟩
        · exact Or.inl (h13.mpr (hm12.symm ▸ (h23.mp hlt2)))
        · have hm23 : m2 = m3 := by
            rcases ord_trichotomy hM hm2_ord hm3_ord with h | h | h
            · exact absurd (h23.mpr h) hnl2
            · exact h
            · exact absurd (h32.mpr h) hnl2'
          have hm13 : m1 = m3 := hm12.trans hm23
          refine Or.inr ⟨fun h => mem_irrefl hM m3 (hm13 ▸ h13.mp h),
            fun h => mem_irrefl hM m3 (hm13 ▸ h31.mp h), ?_⟩
          rcases hlex1 with hac | ⟨rfl, hbd⟩
          · rcases hlex2 with hcx | ⟨rfl, _⟩
            · exact Or.inl (hx.1 c hcx a hac)
            · exact Or.inl hac
          · rcases hlex2 with hax | ⟨rfl, hdy⟩
            · exact Or.inl hax
            · exact Or.inr ⟨rfl, hy.1 d hdy b hbd⟩
    · intro p q hpP hqP hne
      obtain ⟨a, b, haθ, hbθ, hp0⟩ := (hP p).mp hpP
      obtain ⟨c, d, hcθ, hdθ, hq0⟩ := (hP q).mp hqP
      have ha := ord_mem hθ_ord haθ; have hb := ord_mem hθ_ord hbθ
      have hc := ord_mem hθ_ord hcθ; have hd := ord_mem hθ_ord hdθ
      obtain ⟨m1, hm1, hm1_ord, ha1, hb1⟩ := ord_max a b ha hb
      obtain ⟨m2, hm2, hm2_ord, hc2, hd2⟩ := ord_max c d hc hd
      have h12 := maxLt_iff a b c d m1 m2 ha hb hc hd hm1 ha1 hb1 hm2 hc2 hd2
      have h21 := maxLt_iff c d a b m2 m1 hc hd ha hb hm2 hc2 hd2 hm1 ha1 hb1
      rcases ord_trichotomy hM hm1_ord hm2_ord with h | hm_eq | h
      · exact Or.inl ((hRspec p q hpP hqP).mpr ⟨a, b, c, d, hp0, hq0, Or.inl (h12.mpr h)⟩)
      · have hnl1 : ¬ MaxLt a b c d := fun h' => mem_irrefl hM m2 (hm_eq ▸ h12.mp h')
        have hnl2 : ¬ MaxLt c d a b := fun h' => mem_irrefl hM m2 (hm_eq ▸ h21.mp h')
        rcases ord_trichotomy hM ha hc with hac | rfl | hca
        · exact Or.inl ((hRspec p q hpP hqP).mpr ⟨a, b, c, d, hp0, hq0, Or.inr ⟨hnl1, hnl2, Or.inl hac⟩⟩)
        · rcases ord_trichotomy hM hb hd with hbd | rfl | hdb
          · exact Or.inl ((hRspec p q hpP hqP).mpr ⟨a, b, a, d, hp0, hq0, Or.inr ⟨hnl1, hnl2, Or.inr ⟨rfl, hbd⟩⟩⟩)
          · exact absurd (kpair_unique hM hp0 hq0) hne
          · exact Or.inr ((hRspec q p hqP hpP).mpr ⟨a, d, a, b, hq0, hp0, Or.inr ⟨hnl2, hnl1, Or.inr ⟨rfl, hdb⟩⟩⟩)
        · exact Or.inr ((hRspec q p hqP hpP).mpr ⟨c, d, a, b, hq0, hp0, Or.inr ⟨hnl2, hnl1, Or.inl hca⟩⟩)
      · exact Or.inr ((hRspec q p hqP hpP).mpr ⟨c, d, a, b, hq0, hp0, Or.inl (h21.mpr h)⟩)
    · -- Well-foundedness: pick minimal `max`, then minimal `a`, then minimal `b`!
      intro X hXsub ⟨p₀, hp₀X⟩
      -- Set of max values `Mset = {m ∈ θ | ∃ a b p, p ∈ X ∧ isPair p a b ∧ (m = a ∨ m = b) ∧ (a ≤ m ∧ b ≤ m)}`.
      let mSetF : SFormula := ex 20 (ex 21 (ex 22
        (mem 20 2 ⊓ isPair 20 21 22 ⊓ (eq 0 21 ⊔ eq 0 22) ⊓
          (mem 21 0 ⊔ eq 21 0) ⊓ (mem 22 0 ⊔ eq 22 0))))
      have hSafeM : Safe mSetF :=
        safe_ex (safe_ex (safe_ex (safe_inf (safe_inf (safe_inf (safe_inf
          (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))
          (safe_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
          (safe_sup (safe_eq (Or.inl (by omega)) (Or.inl (by omega)))
            (safe_eq (Or.inl (by omega)) (Or.inl (by omega)))))
          (safe_sup (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))
            (safe_eq (Or.inl (by omega)) (Or.inl (by omega)))))
          (safe_sup (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))
            (safe_eq (Or.inl (by omega)) (Or.inl (by omega)))))))
      let vX : ℕ → M := Function.update (fun _ => θ) 2 X
      obtain ⟨Mset, hMset⟩ := ax_sep hM mSetF 0 (by omega) hSafeM θ vX
      have hMspec : ∀ m : M, MemZ m Mset ↔ MemZ m θ ∧ ∃ p a b : M, MemZ p X ∧ IsPairZ p a b ∧
          (m = a ∨ m = b) ∧ (MemZ a m ∨ a = m) ∧ (MemZ b m ∨ b = m) := fun m => by
        rw [hMset m]
        simp only [mSetF, realize_ex, Formula.realize_inf, Formula.realize_sup,
          realize_mem, realize_eq,
          r_isPair (z := 20) (a := 21) (b := 22) _ (by omega)
            ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩]
        simp [vX, and_assoc]
      obtain ⟨a₀, b₀, ha₀θ, hb₀θ, hp₀⟩ := (hP p₀).mp (hXsub p₀ hp₀X)
      obtain ⟨m₀, hm₀, _, ha0m, hb0m⟩ := ord_max a₀ b₀ (ord_mem hθ_ord ha₀θ) (ord_mem hθ_ord hb₀θ)
      have hm₀θ : MemZ m₀ θ := hm₀.elim (· ▸ ha₀θ) (· ▸ hb₀θ)
      obtain ⟨m, hmM, hm_min⟩ := ord_min_set hM Mset (fun z hz => ord_mem hθ_ord ((hMspec z).mp hz).1)
        ⟨m₀, (hMspec m₀).mpr ⟨hm₀θ, p₀, a₀, b₀, hp₀X, hp₀, hm₀, ha0m, hb0m⟩⟩
      obtain ⟨hmθ, p₁, a₁, b₁, hp₁X, hp₁, hm1, ha1m, hb1m⟩ := (hMspec m).mp hmM
      -- Now minimize first coordinate `a` among pairs in `X` with max = `m`!
      let aSetF : SFormula := ex 20 (ex 22
        (mem 20 2 ⊓ isPair 20 0 22 ⊓ (eq 3 0 ⊔ eq 3 22) ⊓
          (mem 0 3 ⊔ eq 0 3) ⊓ (mem 22 3 ⊔ eq 22 3)))
      have hSafeA : Safe aSetF :=
        safe_ex (safe_ex (safe_inf (safe_inf (safe_inf (safe_inf
          (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))
          (safe_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
          (safe_sup (safe_eq (Or.inl (by omega)) (Or.inl (by omega)))
            (safe_eq (Or.inl (by omega)) (Or.inl (by omega)))))
          (safe_sup (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))
            (safe_eq (Or.inl (by omega)) (Or.inl (by omega)))))
          (safe_sup (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))
            (safe_eq (Or.inl (by omega)) (Or.inl (by omega))))))
      let vXm : ℕ → M := Function.update vX 3 m
      obtain ⟨Aset, hAset⟩ := ax_sep hM aSetF 0 (by omega) hSafeA θ vXm
      have hAspec : ∀ a : M, MemZ a Aset ↔ MemZ a θ ∧ ∃ p b : M, MemZ p X ∧ IsPairZ p a b ∧
          (m = a ∨ m = b) ∧ (MemZ a m ∨ a = m) ∧ (MemZ b m ∨ b = m) := fun a => by
        rw [hAset a]
        simp only [aSetF, realize_ex, Formula.realize_inf, Formula.realize_sup,
          realize_mem, realize_eq,
          r_isPair (z := 20) (a := 0) (b := 22) _ (by omega)
            ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩]
        simp [vXm, vX, and_assoc]
      have ha₁θ : MemZ a₁ θ := by
        obtain ⟨a', b', ha'θ, _, hp'⟩ := (hP p₁).mp (hXsub p₁ hp₁X)
        obtain ⟨rfl, _⟩ := kpair_inj hM hp₁ hp'; exact ha'θ
      obtain ⟨a, haA, ha_min⟩ := ord_min_set hM Aset (fun z hz => ord_mem hθ_ord ((hAspec z).mp hz).1)
        ⟨a₁, (hAspec a₁).mpr ⟨ha₁θ, p₁, b₁, hp₁X, hp₁, hm1, ha1m, hb1m⟩⟩
      obtain ⟨haθ, p₂, b₂, hp₂X, hp₂, hm2, ham, hb2m⟩ := (hAspec a).mp haA
      -- Finally minimize second coordinate `b` among pairs `⟨a, b⟩ ∈ X` with max = `m`!
      let bSetF : SFormula := ex 20
        (mem 20 2 ⊓ isPair 20 4 0 ⊓ (eq 3 4 ⊔ eq 3 0) ⊓
          (mem 4 3 ⊔ eq 4 3) ⊓ (mem 0 3 ⊔ eq 0 3))
      have hSafeB : Safe bSetF :=
        safe_ex (safe_inf (safe_inf (safe_inf (safe_inf
          (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))
          (safe_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
          (safe_sup (safe_eq (Or.inl (by omega)) (Or.inl (by omega)))
            (safe_eq (Or.inl (by omega)) (Or.inl (by omega)))))
          (safe_sup (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))
            (safe_eq (Or.inl (by omega)) (Or.inl (by omega)))))
          (safe_sup (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))
            (safe_eq (Or.inl (by omega)) (Or.inl (by omega)))))
      let vXma : ℕ → M := Function.update vXm 4 a
      obtain ⟨Bset, hBset⟩ := ax_sep hM bSetF 0 (by omega) hSafeB θ vXma
      have hBspec : ∀ b : M, MemZ b Bset ↔ MemZ b θ ∧ ∃ p : M, MemZ p X ∧ IsPairZ p a b ∧
          (m = a ∨ m = b) ∧ (MemZ a m ∨ a = m) ∧ (MemZ b m ∨ b = m) := fun b => by
        rw [hBset b]
        simp only [bSetF, realize_ex, Formula.realize_inf, Formula.realize_sup,
          realize_mem, realize_eq,
          r_isPair (z := 20) (a := 4) (b := 0) _ (by omega)
            ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩]
        simp [vXma, vXm, vX, and_assoc]
      have hb₂θ : MemZ b₂ θ := by
        obtain ⟨_, b', _, hb'θ, hp'⟩ := (hP p₂).mp (hXsub p₂ hp₂X)
        obtain ⟨_, rfl⟩ := kpair_inj hM hp₂ hp'; exact hb'θ
      obtain ⟨b, hbB, hb_min⟩ := ord_min_set hM Bset (fun z hz => ord_mem hθ_ord ((hBspec z).mp hz).1)
        ⟨b₂, (hBspec b₂).mpr ⟨hb₂θ, p₂, hp₂X, hp₂, hm2, ham, hb2m⟩⟩
      obtain ⟨hbθ, pmin, hpminX, hpmin, hmp, hamp, hbmp⟩ := (hBspec b).mp hbB
      refine ⟨pmin, hpminX, fun q hqX hqp => ?_⟩
      obtain ⟨c, d, hcθ, hdθ, hq0⟩ := (hP q).mp (hXsub q hqX)
      obtain ⟨c', d', a', b', hq1, hp1, hglt⟩ := (hRspec q pmin (hXsub q hqX) (hXsub pmin hpminX)).mp hqp
      obtain ⟨rfl, rfl⟩ := kpair_inj hM hq0 hq1
      obtain ⟨rfl, rfl⟩ := kpair_inj hM hpmin hp1
      obtain ⟨mq, hmq, hmq_ord, hcmq, hdmq⟩ := ord_max c d (ord_mem hθ_ord hcθ) (ord_mem hθ_ord hdθ)
      have hmqθ : MemZ mq θ := hmq.elim (· ▸ hcθ) (· ▸ hdθ)
      have hlt_iff := maxLt_iff c d a b mq m (ord_mem hθ_ord hcθ) (ord_mem hθ_ord hdθ)
        (ord_mem hθ_ord haθ) (ord_mem hθ_ord hbθ) hmq hcmq hdmq hmp hamp hbmp
      have hgt_iff := maxLt_iff a b c d m mq (ord_mem hθ_ord haθ) (ord_mem hθ_ord hbθ)
        (ord_mem hθ_ord hcθ) (ord_mem hθ_ord hdθ) hmp hamp hbmp hmq hcmq hdmq
      rcases hglt with hlt | ⟨hnl1, hnl2, hca | ⟨rfl, hdb⟩⟩
      · exact hm_min mq ((hMspec mq).mpr ⟨hmqθ, q, c, d, hqX, hq0, hmq, hcmq, hdmq⟩) (hlt_iff.mp hlt)
      · have hmqm : mq = m := by
          rcases ord_trichotomy hM hmq_ord (ord_mem hθ_ord hmθ) with h | h | h
          · exact absurd (hlt_iff.mpr h) hnl1
          · exact h
          · exact absurd (hgt_iff.mpr h) hnl2
        rw [hmqm] at hmq hcmq hdmq
        exact ha_min c ((hAspec c).mpr ⟨hcθ, q, d, hqX, hq0, hmq, hcmq, hdmq⟩) hca
      · have hmqm : mq = m := by
          rcases ord_trichotomy hM hmq_ord (ord_mem hθ_ord hmθ) with h | h | h
          · exact absurd (hlt_iff.mpr h) hnl1
          · exact h
          · exact absurd (hgt_iff.mpr h) hnl2
        rw [hmqm] at hmq hcmq hdmq
        exact hb_min d ((hBspec d).mpr ⟨hdθ, q, hqX, hq0, hmq, hcmq, hdmq⟩) hdb
  -- Collapse `(P, R)` to an ordinal `ρ`!
  obtain ⟨ρ, ⟨hρ_ord, e, he_inj, he_surj, he_pres⟩, _⟩ := exists_iso_ordinal_of_wellOrder hM hwoPR
  rcases ord_trichotomy hM hρ_ord hθ_ord with hlt | heq | hgt
  · exact hnoP (injects_sub_right ⟨e, he_inj⟩ (hθ_ord.1 ρ hlt))
  · exact hnoP ⟨e, heq ▸ he_inj⟩
  · -- `θ ∈ ρ`, so pick `p₀ = ⟨α₀, β₀⟩ ∈ P` with `e(p₀) = θ`!
    obtain ⟨p₀, hp₀P, hep₀⟩ := he_surj θ hgt
    obtain ⟨α₀, β₀, hα₀θ, hβ₀θ, hp₀⟩ := (hP p₀).mp hp₀P
    obtain ⟨m, hm, hm_ord, hαm, hβm⟩ := ord_max α₀ β₀ (ord_mem hθ_ord hα₀θ) (ord_mem hθ_ord hβ₀θ)
    have hmθ : MemZ m θ := hm.elim (· ▸ hα₀θ) (· ▸ hβ₀θ)
    obtain ⟨γ, hγ⟩ := exists_succ hM m
    have hγθ : MemZ γ θ := inf_card_limit hM hw hθ_card hθ_inf m hmθ γ hγ
    have hγ_ord : IsOrdZ γ := ord_mem hθ_ord hγθ
    obtain ⟨Pγ, hPγ⟩ := exists_cartProd hM γ γ
    -- Every `q ∈ P` with `e(q) ∈ θ` satisfies `PairInZ R q p₀`, hence `q ∈ γ × γ`!
    -- Build injection `θ ↪ Pγ` via `e⁻¹ ↾ θ`!
    let invF : SFormula := mem 1 2 ⊓ pairIn 3 1 0
    have hSafeInv : Safe invF :=
      safe_inf (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))
        (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
    let vPe : ℕ → M := Function.update (Function.update (fun _ => θ) 2 P) 3 e
    have hinv : ∀ ξ q : M, Formula.Realize invF (Function.update (Function.update vPe 0 ξ) 1 q) ↔
        MemZ q P ∧ PairInZ e q ξ := fun ξ q => by
      simp only [invF, Formula.realize_inf, realize_mem,
        r_pairIn (f := 3) (a := 1) (b := 0) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
      simp [vPe]
    obtain ⟨f_inv, _, hf_inv⟩ := ax_graph hM invF hSafeInv θ vPe fun ξ hξθ => by
      obtain ⟨q, hqP, hqξ⟩ := he_surj ξ (hρ_ord.1 θ hgt ξ hξθ)
      refine ⟨q, (hinv ξ q).mpr ⟨hqP, hqξ⟩, fun q' hq' => ?_⟩
      obtain ⟨hq'P, hq'ξ⟩ := (hinv ξ q').mp hq'
      exact he_inj.2 q' q ξ hq'P hqP hq'ξ hqξ
    have hθ_inj_Pγ : InjectsZ θ Pγ := by
      refine ⟨f_inv, ⟨fun ξ hξθ => ?_, fun ξ q1 q2 _ r1 r2 => ?_⟩,
        fun ξ1 ξ2 q _ _ r1 r2 => ?_⟩
      · obtain ⟨q, hqP, hqξ⟩ := he_surj ξ (hρ_ord.1 θ hgt ξ hξθ)
        have hrqp : PairInZ R q p₀ := (he_pres q p₀ ξ θ hqP hp₀P hqξ hep₀).mpr hξθ
        obtain ⟨a, b, haθ, hbθ, hq⟩ := (hP q).mp hqP
        obtain ⟨a', b', α', β', hq', hp', hglt⟩ := (hRspec q p₀ hqP hp₀P).mp hrqp
        obtain ⟨rfl, rfl⟩ := kpair_inj hM hq hq'
        obtain ⟨rfl, rfl⟩ := kpair_inj hM hp₀ hp'
        obtain ⟨mq, hmq, hmq_ord, hamq, hbmq⟩ := ord_max a b (ord_mem hθ_ord haθ) (ord_mem hθ_ord hbθ)
        have hlt_iff := maxLt_iff a b α₀ β₀ mq m (ord_mem hθ_ord haθ) (ord_mem hθ_ord hbθ)
          (ord_mem hθ_ord hα₀θ) (ord_mem hθ_ord hβ₀θ) hmq hamq hbmq hm hαm hβm
        have hgt_iff := maxLt_iff α₀ β₀ a b m mq (ord_mem hθ_ord hα₀θ) (ord_mem hθ_ord hβ₀θ)
          (ord_mem hθ_ord haθ) (ord_mem hθ_ord hbθ) hm hαm hβm hmq hamq hbmq
        have hmq_le : MemZ mq m ∨ mq = m := by
          rcases hglt with h | ⟨hnl1, hnl2, _⟩
          · exact Or.inl (hlt_iff.mp h)
          · rcases ord_trichotomy hM hmq_ord hm_ord with h | h | h
            · exact Or.inl h
            · exact Or.inr h
            · exact absurd (hgt_iff.mpr h) hnl2
        have htoγ : ∀ z : M, (MemZ z mq ∨ z = mq) → MemZ z γ := fun z hz => by
          apply (hγ z).mpr
          rcases hmq_le with hlt | rfl
          · rcases hz with h | rfl
            · exact Or.inl (hm_ord.1 mq hlt z h)
            · exact Or.inl hlt
          · exact hz
        have hqPγ : MemZ q Pγ := (hPγ q).mpr ⟨a, b, htoγ a hamq, htoγ b hbmq, hq⟩
        exact ⟨q, hqPγ, (hf_inv ξ q).mpr ⟨hξθ, (hinv ξ q).mpr ⟨hqP, hqξ⟩⟩⟩
      · obtain ⟨hq1, h1⟩ := (hinv ξ q1).mp ((hf_inv ξ q1).mp r1).2
        obtain ⟨hq2, h2⟩ := (hinv ξ q2).mp ((hf_inv ξ q2).mp r2).2
        exact he_inj.2 q1 q2 ξ hq1 hq2 h1 h2
      · obtain ⟨hq, h1⟩ := (hinv ξ1 q).mp ((hf_inv ξ1 q).mp r1).2
        obtain ⟨_, h2⟩ := (hinv ξ2 q).mp ((hf_inv ξ2 q).mp r2).2
        exact he_inj.1.2 q ξ1 ξ2 hq h1 h2
    -- Split into `γ ∈ w` vs `w ⊆ γ`!
    rcases ord_trichotomy hM hγ_ord (omega_ord hM hw) with hγw | hγw_eq | hwγ
    · obtain ⟨k, hkw, hPγk⟩ := omega_prod_fin hM hw γ γ hγw hγw Pγ hPγ
      exact omega_not_injects_nat hM hw hkw (injects_sub_left hθ_inf (injects_trans hM hθ_inj_Pγ hPγk))
    · -- `γ = w`: check `w < θ` and `IsCardZ w`!
      have hwinf : SubZ w γ := by rw [hγw_eq]; exact fun _ hx => hx
      have hw_card : IsCardZ w := ⟨omega_ord hM hw, fun k hkw => omega_not_injects_nat hM hw hkw⟩
      have hw_bad_false : ¬ Formula.Realize badCardF (Function.update vw 0 w) :=
        hθ_min w (omega_ord hM hw) (hγw_eq ▸ hγθ)
      have hPw : InjectsZ Pγ w := by
        by_contra hno
        exact hw_bad_false ((hbad w).mpr ⟨hw_card, fun _ hx => hx, Pγ, hγw_eq ▸ hPγ, hno⟩)
      exact hθ_card.2 w (hγw_eq ▸ hγθ) (injects_trans hM hθ_inj_Pγ hPw)
    · -- `w ∈ γ`, so `SubZ w γ`! Let `δ` be the least ordinal receiving an injection from `γ`.
      let injγF : SFormula := injects 2 0
      have hSafeInjγ : Safe injγF := safe_injects (Or.inl (by omega)) (Or.inl (by omega))
      let vγ : ℕ → M := Function.update (fun _ => γ) 2 γ
      have hinjγ : ∀ δ : M, Formula.Realize injγF (Function.update vγ 0 δ) ↔ InjectsZ γ δ := fun δ => by
        simp only [injγF, r_injects (x := 2) (y := 0) _ (Or.inl (by omega)) (Or.inl (by omega))]
        simp [vγ]
      obtain ⟨δ, hδ_ord, hδ_real, hδ_min⟩ := ord_min_def hM injγF hSafeInjγ vγ γ hγ_ord
        ((hinjγ γ).mpr (injects_refl hM γ))
      have hγ_inj_δ : InjectsZ γ δ := (hinjγ δ).mp hδ_real
      have hδθ : MemZ δ θ := by
        rcases ord_trichotomy hM hδ_ord hγ_ord with h | rfl | h
        · exact hθ_ord.1 γ hγθ δ h
        · exact hγθ
        · exact absurd ((hinjγ γ).mpr (injects_refl hM γ)) (hδ_min γ hγ_ord h)
      have hδ_card : IsCardZ δ :=
        ⟨hδ_ord, fun η hηδ hδη => hδ_min η (ord_mem hδ_ord hηδ) hηδ ((hinjγ η).mpr (injects_trans hM hγ_inj_δ hδη))⟩
      have hw_sub_δ : SubZ w δ := by
        rcases ord_trichotomy hM (omega_ord hM hw) hδ_ord with h | rfl | h
        · exact hδ_ord.1 w h
        · exact fun _ hx => hx
        · exact absurd (injects_sub_left (hγ_ord.1 w hwγ) hγ_inj_δ) (omega_not_injects_nat hM hw h)
      obtain ⟨Pδ, hPδ⟩ := exists_cartProd hM δ δ
      have hPδ_inj : InjectsZ Pδ δ := by
        by_contra hno
        exact hθ_min δ hδ_ord hδθ ((hbad δ).mpr ⟨hδ_card, hw_sub_δ, Pδ, hPδ, hno⟩)
      have hPγ_Pδ : InjectsZ Pγ Pδ := injects_prod_self hM hγ_inj_δ hPγ hPδ
      exact hθ_card.2 δ hδθ (injects_trans hM hθ_inj_Pγ (injects_trans hM hPγ_Pδ hPδ_inj))

end Part4

/-! ### Part 5: Regularity of `μ = λ⁺`, clubs, `Cof_ω(μ)`, and Ulam's Matrix Splitting -/

section Part5

variable {M : Type u} [setLang.Structure M]
variable (hM : M ⊨ ZFC)
include hM

/-- If `lam` is an ordinal containing `ω`, then `lam + 1` injects into `lam`. -/
private lemma succ_injects_of_inf {w lam s : M} (hw : IsOmegaZ w)
    (hlam : IsOrdZ lam) (hinf : SubZ w lam) (hs : IsSuccZ s lam) : InjectsZ s lam := by
  obtain ⟨e0, he0, he0w⟩ := hw.1.1
  have hlam_not_w : ¬ MemZ lam w := fun h => mem_irrefl hM lam (hinf lam h)
  let shF : SFormula :=
    (eq 0 2 ⊓ eq 1 3) ⊔
    (mem 0 4 ⊓ isSucc 1 0) ⊔
    (∼(eq 0 2) ⊓ ∼(mem 0 4) ⊓ eq 1 0)
  have hSafeSh : Safe shF :=
    safe_sup (safe_sup
      (safe_inf (safe_eq (Or.inl (by omega)) (Or.inl (by omega)))
        (safe_eq (Or.inl (by omega)) (Or.inl (by omega))))
      (safe_inf (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))
        (safe_isSucc (Or.inl (by omega)) (Or.inl (by omega)))))
      (safe_inf (safe_inf (safe_not (safe_eq (Or.inl (by omega)) (Or.inl (by omega))))
        (safe_not (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))))
        (safe_eq (Or.inl (by omega)) (Or.inl (by omega))))
  let vsh : ℕ → M := Function.update (Function.update (Function.update (fun _ => lam) 2 lam) 3 e0) 4 w
  have hsh : ∀ x y : M, Formula.Realize shF (Function.update (Function.update vsh 0 x) 1 y) ↔
      (x = lam ∧ y = e0) ∨ (MemZ x w ∧ IsSuccZ y x) ∨ (x ≠ lam ∧ ¬ MemZ x w ∧ y = x) := fun x y => by
    simp only [shF, Formula.realize_sup, Formula.realize_inf, Formula.realize_not,
      realize_eq, realize_mem, r_isSucc (s := 1) (z := 0) _ (by omega) (by omega)]
    simp [vsh, or_assoc, and_assoc]
  obtain ⟨f, _, hf⟩ := ax_graph hM shF hSafeSh s vsh fun x _ => by
    by_cases hxl : x = lam
    · refine ⟨e0, (hsh x e0).mpr (Or.inl ⟨hxl, rfl⟩), fun y hy => ?_⟩
      rcases (hsh x y).mp hy with ⟨_, rfl⟩ | ⟨hxw, _⟩ | ⟨hne, _⟩
      · rfl
      · exact absurd (hxl ▸ hxw) hlam_not_w
      · exact absurd hxl hne
    · by_cases hxw : MemZ x w
      · obtain ⟨sx, hsx, _⟩ := hw.1.2 x hxw
        refine ⟨sx, (hsh x sx).mpr (Or.inr (Or.inl ⟨hxw, hsx⟩)), fun y hy => ?_⟩
        rcases (hsh x y).mp hy with ⟨h1, _⟩ | ⟨_, hsy⟩ | ⟨_, hnot, _⟩
        · exact absurd h1 hxl
        · exact ax_ext hM y sx fun z => by rw [hsy z, hsx z]
        · exact absurd hxw hnot
      · refine ⟨x, (hsh x x).mpr (Or.inr (Or.inr ⟨hxl, hxw, rfl⟩)), fun y hy => ?_⟩
        rcases (hsh x y).mp hy with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, _, rfl⟩
        · exact absurd h1 hxl
        · exact absurd h2 hxw
        · rfl
  refine ⟨f, ⟨fun x hxs => ?_, fun x y1 y2 _ p1 p2 => ?_⟩, fun x1 x2 y _ _ p1 p2 => ?_⟩
  · by_cases hxl : x = lam
    · exact ⟨e0, hinf e0 he0w, (hf x e0).mpr ⟨hxs, (hsh x e0).mpr (Or.inl ⟨hxl, rfl⟩)⟩⟩
    · by_cases hxw : MemZ x w
      · obtain ⟨sx, hsx, hsxw⟩ := hw.1.2 x hxw
        exact ⟨sx, hinf sx hsxw, (hf x sx).mpr ⟨hxs, (hsh x sx).mpr (Or.inr (Or.inl ⟨hxw, hsx⟩))⟩⟩
      · exact ⟨x, ((hs x).mp hxs).resolve_right hxl,
          (hf x x).mpr ⟨hxs, (hsh x x).mpr (Or.inr (Or.inr ⟨hxl, hxw, rfl⟩))⟩⟩
  · have h1 := (hsh x y1).mp ((hf x y1).mp p1).2
    have h2 := (hsh x y2).mp ((hf x y2).mp p2).2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨hxw, hs1⟩ | ⟨hne, hnw, rfl⟩
    · rcases h2 with ⟨_, rfl⟩ | ⟨hxw, _⟩ | ⟨hne, _⟩
      · rfl
      · exact absurd hxw hlam_not_w
      · exact absurd rfl hne
    · rcases h2 with ⟨rfl, _⟩ | ⟨_, hs2⟩ | ⟨_, hnw, _⟩
      · exact absurd hxw hlam_not_w
      · exact ax_ext hM y1 y2 fun z => by rw [hs1 z, hs2 z]
      · exact absurd hxw hnw
    · rcases h2 with ⟨h1', _⟩ | ⟨h2', _⟩ | ⟨_, _, rfl⟩
      · exact absurd h1' hne
      · exact absurd h2' hnw
      · rfl
  · have h1 := (hsh x1 y).mp ((hf x1 y).mp p1).2
    have h2 := (hsh x2 y).mp ((hf x2 y).mp p2).2
    rcases h1 with ⟨hx1l, hye⟩ | ⟨hx1w, hs1⟩ | ⟨_, hnw1, hyx1⟩
    · rcases h2 with ⟨hx2l, _⟩ | ⟨_, hs2⟩ | ⟨_, hnw2, hyx2⟩
      · exact hx1l.trans hx2l.symm
      · rw [hye] at hs2; exact absurd ((hs2 x2).mpr (Or.inr rfl)) (he0 x2)
      · rw [hye] at hyx2; exact absurd (hyx2 ▸ he0w) hnw2
    · rcases h2 with ⟨_, hye⟩ | ⟨hx2w, hs2⟩ | ⟨_, hnw2, hyx2⟩
      · rw [hye] at hs1; exact absurd ((hs1 x1).mpr (Or.inr rfl)) (he0 x1)
      · rcases ord_trichotomy hM (omega_mem_ord hM hw x1 hx1w) (omega_mem_ord hM hw x2 hx2w) with hlt | heq | hgt
        · rcases (hs1 x2).mp ((hs2 x2).mpr (Or.inr rfl)) with h21 | h_eq
          · exact absurd hlt (fun h => mem_asymm hM h h21)
          · exact h_eq.symm
        · exact heq
        · rcases (hs2 x1).mp ((hs1 x1).mpr (Or.inr rfl)) with h12 | h_eq
          · exact absurd hgt (fun h => mem_asymm hM h h12)
          · exact h_eq
      · obtain ⟨sx1, hsx1, hsx1w⟩ := hw.1.2 x1 hx1w
        have hy_eq : y = sx1 := ax_ext hM y sx1 fun z => by rw [hs1 z, hsx1 z]
        rw [hy_eq] at hyx2
        exact absurd (hyx2 ▸ hsx1w) hnw2
    · rcases h2 with ⟨_, hye⟩ | ⟨hx2w, hs2⟩ | ⟨_, _, hyx2⟩
      · rw [hye] at hyx1; exact absurd (hyx1 ▸ he0w) hnw1
      · obtain ⟨sx2, hsx2, hsx2w⟩ := hw.1.2 x2 hx2w
        have hy_eq : y = sx2 := ax_ext hM y sx2 fun z => by rw [hs2 z, hsx2 z]
        rw [hy_eq] at hyx1
        exact absurd (hyx1 ▸ hsx2w) hnw1
      · exact hyx1.symm.trans hyx2

/-- `lam < μ` and `μ` is a limit ordinal when `μ = lam⁺` and `lam` is an infinite cardinal. -/
private lemma hartogs_limit_and_gt {w lam μ : M} (hw : IsOmegaZ w)
    (hlam : IsCardZ lam) (hinf : SubZ w lam) (hμ : IsHartogsZ μ lam) :
    MemZ lam μ ∧ ∀ β s : M, MemZ β μ → IsSuccZ s β → MemZ s μ := by
  have hlam_lt : MemZ lam μ := by
    rcases ord_trichotomy hM hlam.1 hμ.1 with h | heq | h
    · exact h
    · exact absurd (heq ▸ injects_refl hM lam) hμ.2.1
    · exact absurd (injects_sub_left (hlam.1.1 μ h) (injects_refl hM lam)) hμ.2.1
  refine ⟨hlam_lt, fun β s hβμ hs => ?_⟩
  have hβ_ord : IsOrdZ β := ord_mem hμ.1 hβμ
  have hs_ord : IsOrdZ s := ord_succ hβ_ord hs
  -- Show `InjectsZ s lam`, hence `s < μ`!
  obtain ⟨f, hf⟩ := hμ.2.2 β hβμ
  obtain ⟨sl, hsl⟩ := exists_succ hM lam
  -- Map `x ∈ β ↦ f(x) ∈ lam` and `β ↦ lam`, giving `s ↪ sl`, then compose with `sl ↪ lam`!
  let extF : SFormula := (mem 0 2 ⊓ pairIn 3 0 1) ⊔ (eq 0 2 ⊓ eq 1 4)
  have hSafeExt : Safe extF :=
    safe_sup
      (safe_inf (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))
        (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (safe_inf (safe_eq (Or.inl (by omega)) (Or.inl (by omega)))
        (safe_eq (Or.inl (by omega)) (Or.inl (by omega))))
  let vext : ℕ → M := Function.update (Function.update (Function.update (fun _ => lam) 2 β) 3 f) 4 lam
  have hext : ∀ x y : M, Formula.Realize extF (Function.update (Function.update vext 0 x) 1 y) ↔
      (MemZ x β ∧ PairInZ f x y) ∨ (x = β ∧ y = lam) := fun x y => by
    simp only [extF, Formula.realize_sup, Formula.realize_inf, realize_mem, realize_eq,
      r_pairIn (f := 3) (a := 0) (b := 1) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
    simp [vext]
  obtain ⟨g, _, hg⟩ := ax_graph hM extF hSafeExt s vext fun x hxs => by
    rcases (hs x).mp hxs with hxβ | hx_eq
    · obtain ⟨y, _, hfxy⟩ := hf.1.1 x hxβ
      refine ⟨y, (hext x y).mpr (Or.inl ⟨hxβ, hfxy⟩), fun y' hy' => ?_⟩
      rcases (hext x y').mp hy' with ⟨_, hfxy'⟩ | ⟨hxβ', _⟩
      · exact hf.1.2 x y' y hxβ hfxy' hfxy
      · exact absurd (hxβ' ▸ hxβ) (mem_irrefl hM β)
    · refine ⟨lam, (hext x lam).mpr (Or.inr ⟨hx_eq, rfl⟩), fun y' hy' => ?_⟩
      rcases (hext x y').mp hy' with ⟨hxβ, _⟩ | ⟨_, rfl⟩
      · exact absurd (hx_eq ▸ hxβ) (mem_irrefl hM β)
      · rfl
  have hs_sl : InjectsZ s sl := by
    refine ⟨g, ⟨fun x hxs => ?_, fun x y1 y2 _ p1 p2 => ?_⟩, fun x1 x2 y _ _ p1 p2 => ?_⟩
    · rcases (hs x).mp hxs with hxβ | hx_eq
      · obtain ⟨y, hyl, hfxy⟩ := hf.1.1 x hxβ
        exact ⟨y, (hsl y).mpr (Or.inl hyl), (hg x y).mpr ⟨hxs, (hext x y).mpr (Or.inl ⟨hxβ, hfxy⟩)⟩⟩
      · exact ⟨lam, (hsl lam).mpr (Or.inr rfl), (hg x lam).mpr ⟨hxs, (hext x lam).mpr (Or.inr ⟨hx_eq, rfl⟩)⟩⟩
    · rcases (hext x y1).mp ((hg x y1).mp p1).2 with ⟨h1, hf1⟩ | ⟨hxβ, hy1⟩
      · rcases (hext x y2).mp ((hg x y2).mp p2).2 with ⟨_, hf2⟩ | ⟨hxβ, _⟩
        · exact hf.1.2 x y1 y2 h1 hf1 hf2
        · exact absurd (hxβ ▸ h1) (mem_irrefl hM β)
      · rcases (hext x y2).mp ((hg x y2).mp p2).2 with ⟨h2, _⟩ | ⟨_, hy2⟩
        · exact absurd (hxβ ▸ h2) (mem_irrefl hM β)
        · exact hy1.trans hy2.symm
    · rcases (hext x1 y).mp ((hg x1 y).mp p1).2 with ⟨h1, hf1⟩ | ⟨hx1, hy1⟩
      · rcases (hext x2 y).mp ((hg x2 y).mp p2).2 with ⟨h2, hf2⟩ | ⟨_, hy2⟩
        · exact hf.2 x1 x2 y h1 h2 hf1 hf2
        · obtain ⟨y', hy'l, hf1'⟩ := hf.1.1 x1 h1
          have hyl : lam = y' := hf.1.2 x1 lam y' h1 (hy2 ▸ hf1) hf1'
          exact absurd (hyl ▸ hy'l) (mem_irrefl hM lam)
      · rcases (hext x2 y).mp ((hg x2 y).mp p2).2 with ⟨h2, hf2⟩ | ⟨hx2, _⟩
        · obtain ⟨y', hy'l, hf2'⟩ := hf.1.1 x2 h2
          have hyl : lam = y' := hf.1.2 x2 lam y' h2 (hy1 ▸ hf2) hf2'
          exact absurd (hyl ▸ hy'l) (mem_irrefl hM lam)
        · exact hx1.trans hx2.symm
  have hs_lam : InjectsZ s lam := injects_trans hM hs_sl (succ_injects_of_inf hM hw hlam.1 hinf hsl)
  rcases ord_trichotomy hM hs_ord hμ.1 with h | heq | h
  · exact h
  · exact absurd (heq ▸ hs_lam) hμ.2.1
  · exact absurd (injects_sub_left (hs_ord.1 μ h) hs_lam) hμ.2.1

/-- Every injection `f : β ↪ lam` with `β ⊆ μ` can be restricted to a subset of `μ × lam`. -/
private lemma exists_inj_subset_prod {β μ lam P : M} (hβsub : SubZ β μ)
    (hP : ∀ p : M, MemZ p P ↔ ∃ a b : M, MemZ a μ ∧ MemZ b lam ∧ IsPairZ p a b)
    (hinj : InjectsZ β lam) :
    ∃ f : M, SubZ f P ∧ IsInjZ f β lam := by
  obtain ⟨f₀, hf₀⟩ := hinj
  let resF : SFormula := ex 20 (ex 21 (mem 20 2 ⊓ mem 21 3 ⊓ isPair 0 20 21 ⊓ mem 0 4))
  have hSafe : Safe resF :=
    safe_ex (safe_ex (safe_inf (safe_inf (safe_inf
      (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))
      (safe_mem (Or.inl (by omega)) (Or.inl (by omega))))
      (safe_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))))
  let v : ℕ → M := Function.update (Function.update (Function.update (fun _ => β) 2 β) 3 lam) 4 f₀
  obtain ⟨f, hf⟩ := ax_sep hM resF 0 (by omega) hSafe P v
  have hf_pair : ∀ a b : M, MemZ a β → (PairInZ f a b ↔ MemZ b lam ∧ PairInZ f₀ a b) := fun a b haβ => by
    constructor
    · rintro ⟨p, hp, hpf⟩
      obtain ⟨_, hres⟩ := (hf p).mp hpf
      simp only [resF, realize_ex, Formula.realize_inf, realize_mem,
        r_isPair (z := 0) (a := 20) (b := 21) _ (by omega)
          ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩] at hres
      simp only [v, Function.update_self,
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 21),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 0),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 20),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 21),
        Function.update_of_ne (by omega : (3 : ℕ) ≠ 0),
        Function.update_of_ne (by omega : (3 : ℕ) ≠ 20),
        Function.update_of_ne (by omega : (3 : ℕ) ≠ 21),
        Function.update_of_ne (by omega : (4 : ℕ) ≠ 0),
        Function.update_of_ne (by omega : (4 : ℕ) ≠ 20),
        Function.update_of_ne (by omega : (4 : ℕ) ≠ 21),
        Function.update_of_ne (by omega : (20 : ℕ) ≠ 21)] at hres
      obtain ⟨a', b', ⟨⟨⟨_, hb'l⟩, hp'⟩, hpf₀⟩⟩ := hres
      obtain ⟨rfl, rfl⟩ := kpair_inj hM hp hp'
      exact ⟨hb'l, p, hp, hpf₀⟩
    · rintro ⟨hbl, p, hp, hpf₀⟩
      refine ⟨p, hp, (hf p).mpr ⟨(hP p).mpr ⟨a, b, hβsub a haβ, hbl, hp⟩, ?_⟩⟩
      simp only [resF, realize_ex, Formula.realize_inf, realize_mem,
        r_isPair (z := 0) (a := 20) (b := 21) _ (by omega)
          ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩]
      exact ⟨a, b, by simp [v, haβ, hbl, hp, hpf₀]⟩
  refine ⟨f, fun p hp => ((hf p).mp hp).1, ⟨fun a ha => ?_, fun a b1 b2 ha p1 p2 => ?_⟩,
    fun a1 a2 b ha1 ha2 p1 p2 => ?_⟩
  · obtain ⟨b, hbl, hp0⟩ := hf₀.1.1 a ha
    exact ⟨b, hbl, (hf_pair a b ha).mpr ⟨hbl, hp0⟩⟩
  · exact hf₀.1.2 a b1 b2 ha ((hf_pair a b1 ha).mp p1).2 ((hf_pair a b2 ha).mp p2).2
  · exact hf₀.2 a1 a2 b ha1 ha2 ((hf_pair a1 b ha1).mp p1).2 ((hf_pair a2 b ha2).mp p2).2

/-- Regularity of Hartogs successor `μ = lam⁺` in `ZFC`: every `g : lam → μ` is bounded in `μ`. -/
private lemma hartogs_hasCfGt {w lam μ : M} (hw : IsOmegaZ w)
    (hlam : IsCardZ lam) (hinf : SubZ w lam) (hμ : IsHartogsZ μ lam) :
    HasCfGtZ μ lam := by
  have ⟨_, hμ_lim⟩ := hartogs_limit_and_gt hM hw hlam hinf hμ
  obtain ⟨Pμl, hPμl⟩ := exists_cartProd hM μ lam
  obtain ⟨U, hU⟩ := ax_powerset hM Pμl
  obtain ⟨L2, hL2⟩ := exists_cartProd hM lam lam
  have hL2_inj : InjectsZ L2 lam := hessenberg hM hw lam L2 hlam hinf hL2
  intro g hg
  -- Use `ax_choice_fun` on `I = lam`, `U = 𝒫(μ × lam)` to pick injections `f_α : g(α) ↪ lam`!
  let chF : SFormula := ex 20 (mem 20 2 ⊓ pairIn 3 0 20 ⊓ isInjection 1 20 4)
  have hSafeCh : Safe chF :=
    safe_ex (safe_inf (safe_inf (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))
      (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (safe_isInjection (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
  let vch : ℕ → M := Function.update (Function.update (Function.update (fun _ => lam) 2 μ) 3 g) 4 lam
  have hch : ∀ α f : M, Formula.Realize chF (Function.update (Function.update vch 0 α) 1 f) ↔
      ∃ y : M, MemZ y μ ∧ PairInZ g α y ∧ IsInjZ f y lam := fun α f => by
    simp only [chF, realize_ex, Formula.realize_inf, realize_mem,
      r_pairIn (f := 3) (a := 0) (b := 20) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_isInjection (f := 1) (x := 20) (y := 4) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]
    simp [vch, and_assoc]
  obtain ⟨F, hF_fun, hF_spec⟩ := ax_choice_fun hM chF hSafeCh lam U vch fun α hαl => by
    obtain ⟨y, hyμ, hgay⟩ := hg.1 α hαl
    obtain ⟨f, hfsub, hfinj⟩ := exists_inj_subset_prod hM (hμ.1.1 y hyμ) hPμl (hμ.2.2 y hyμ)
    exact ⟨f, (hU f).mpr hfsub, (hch α f).mpr ⟨y, hyμ, hgay, hfinj⟩⟩
  -- Form `R = {y ∈ μ | ∃ α ∈ lam, PairInZ g α y}` and `δ = ⋃ R`.
  let ranF : SFormula := ex 20 (mem 20 2 ⊓ pairIn 3 20 0)
  have hSafeRan : Safe ranF :=
    safe_ex (safe_inf (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))
      (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
  let vran : ℕ → M := Function.update (Function.update (fun _ => lam) 2 lam) 3 g
  obtain ⟨R, hR⟩ := ax_sep hM ranF 0 (by omega) hSafeRan μ vran
  have hRspec : ∀ y : M, MemZ y R ↔ MemZ y μ ∧ ∃ α : M, MemZ α lam ∧ PairInZ g α y := fun y => by
    rw [hR y]
    simp only [ranF, realize_ex, Formula.realize_inf, realize_mem,
      r_pairIn (f := 3) (a := 20) (b := 0) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
    simp [vran]
  obtain ⟨δ, hδ⟩ := ax_union hM R
  have hδ_ord : IsOrdZ δ := ord_union (fun y hy => ord_mem hμ.1 ((hRspec y).mp hy).1) hδ
  have hδ_sub_μ : SubZ δ μ := fun z hz => by
    obtain ⟨y, hyR, hzy⟩ := (hδ z).mp hz
    exact hμ.1.1 y ((hRspec y).mp hyR).1 z hzy
  -- Inject `δ` into `L2 = lam × lam` via `ξ ↦ ⟨min {α ∈ lam | ξ ∈ g(α)}, F(α)(ξ)⟩`!
  let hitF (a ξ : ℕ) : SFormula := ex 20 (pairIn 3 a 20 ⊓ mem ξ 20)
  let minHitF : SFormula := ex 21 (ex 22 (ex 23
    (mem 21 2 ⊓ hitF 21 0 ⊓ all 24 ((mem 24 2 ⊓ hitF 24 0) ⟹ ∼(mem 24 21)) ⊓
      pairIn 4 21 22 ⊓ pairIn 22 0 23 ⊓ isPair 1 21 23)))
  have hSafeHit : ∀ a ξ : ℕ, SafeVar a → SafeVar ξ → Safe (hitF a ξ) := fun _ _ ha hξ =>
    safe_ex (safe_inf (safe_pairIn (Or.inl (by omega)) ha (Or.inl (by omega)))
      (safe_mem hξ (Or.inl (by omega))))
  have hSafeMinHit : Safe minHitF :=
    safe_ex (safe_ex (safe_ex (safe_inf (safe_inf (safe_inf (safe_inf (safe_inf
      (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))
      (hSafeHit 21 0 (Or.inl (by omega)) (Or.inl (by omega))))
      (safe_all (safe_imp (safe_inf (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))
        (hSafeHit 24 0 (Or.inl (by omega)) (Or.inl (by omega))))
        (safe_not (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))))))
      (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (safe_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))))
  let vmh : ℕ → M := Function.update (Function.update (Function.update (fun _ => lam) 2 lam) 3 g) 4 F
  have hmh : ∀ ξ p : M, Formula.Realize minHitF (Function.update (Function.update vmh 0 ξ) 1 p) ↔
      ∃ α f β : M, MemZ α lam ∧ (∃ y : M, PairInZ g α y ∧ MemZ ξ y) ∧
        (∀ α' : M, MemZ α' lam → (∃ y : M, PairInZ g α' y ∧ MemZ ξ y) → ¬ MemZ α' α) ∧
        PairInZ F α f ∧ PairInZ f ξ β ∧ IsPairZ p α β := fun ξ p => by
    simp only [minHitF, hitF, realize_ex, realize_all, Formula.realize_inf, Formula.realize_imp,
      Formula.realize_not, realize_mem,
      r_pairIn (f := 3) (a := 21) (b := 20) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_pairIn (f := 3) (a := 24) (b := 20) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_pairIn (f := 4) (a := 21) (b := 22) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_pairIn (f := 22) (a := 0) (b := 23) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_isPair (z := 1) (a := 21) (b := 23) _ (by omega)
        ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩]
    simp only [vmh, Function.update_self,
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 1),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 21),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 22),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 23),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 24),
      Function.update_of_ne (by omega : (1 : ℕ) ≠ 21),
      Function.update_of_ne (by omega : (1 : ℕ) ≠ 22),
      Function.update_of_ne (by omega : (1 : ℕ) ≠ 23),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 0),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 1),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 21),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 22),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 23),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 24),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 0),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 1),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 21),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 22),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 23),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 24),
      Function.update_of_ne (by omega : (4 : ℕ) ≠ 0),
      Function.update_of_ne (by omega : (4 : ℕ) ≠ 1),
      Function.update_of_ne (by omega : (4 : ℕ) ≠ 21),
      Function.update_of_ne (by omega : (4 : ℕ) ≠ 22),
      Function.update_of_ne (by omega : (4 : ℕ) ≠ 23),
      Function.update_of_ne (by omega : (21 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (21 : ℕ) ≠ 22),
      Function.update_of_ne (by omega : (21 : ℕ) ≠ 23),
      Function.update_of_ne (by omega : (21 : ℕ) ≠ 24),
      Function.update_of_ne (by omega : (22 : ℕ) ≠ 23),
      Function.update_of_ne (by omega : (24 : ℕ) ≠ 20)]
    refine exists_congr fun α => exists_congr fun f => exists_congr fun β => ?_
    constructor
    · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
      exact ⟨h1, h2, fun α' hα' hy => h3 α' ⟨hα', hy⟩, h4, h5, h6⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨⟨⟨⟨⟨h1, h2⟩, fun α' ⟨hα', hy⟩ => h3 α' hα' hy⟩, h4⟩, h5⟩, h6⟩
  have hξ_exists : ∀ ξ : M, MemZ ξ δ →
      ∃ α : M, MemZ α lam ∧ (∃ y : M, PairInZ g α y ∧ MemZ ξ y) ∧
        ∀ α' : M, MemZ α' lam → (∃ y : M, PairInZ g α' y ∧ MemZ ξ y) → ¬ MemZ α' α := by
    intro ξ hξδ
    obtain ⟨y₀, hy₀R, hξy₀⟩ := (hδ ξ).mp hξδ
    obtain ⟨_, α₀, hα₀l, hga₀⟩ := (hRspec y₀).mp hy₀R
    let hA_F : SFormula := ex 20 (pairIn 3 0 20 ⊓ mem 4 20)
    have hSafeHA : Safe hA_F :=
      safe_ex (safe_inf (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
        (safe_mem (Or.inl (by omega)) (Or.inl (by omega))))
    let vξ : ℕ → M := Function.update (Function.update (fun _ => lam) 3 g) 4 ξ
    obtain ⟨Aξ, hAξ⟩ := ax_sep hM hA_F 0 (by omega) hSafeHA lam vξ
    have hAξspec : ∀ α : M, MemZ α Aξ ↔ MemZ α lam ∧ ∃ y : M, PairInZ g α y ∧ MemZ ξ y := fun α => by
      rw [hAξ α]
      simp only [hA_F, realize_ex, Formula.realize_inf, realize_mem,
        r_pairIn (f := 3) (a := 0) (b := 20) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
      simp [vξ]
    obtain ⟨α, hαA, hαmin⟩ := ord_min_set hM Aξ (fun a ha => ord_mem hlam.1 ((hAξspec a).mp ha).1)
      ⟨α₀, (hAξspec α₀).mpr ⟨hα₀l, y₀, hga₀, hξy₀⟩⟩
    obtain ⟨hαl, hhit⟩ := (hAξspec α).mp hαA
    exact ⟨α, hαl, hhit, fun α' hα'l hhit' => hαmin α' ((hAξspec α').mpr ⟨hα'l, hhit'⟩)⟩
  obtain ⟨emb, _, hemb⟩ := ax_graph hM minHitF hSafeMinHit δ vmh fun ξ hξδ => by
    obtain ⟨α, hαl, ⟨y, hgay, hξy⟩, hmin⟩ := hξ_exists ξ hξδ
    obtain ⟨f, _, hFαf⟩ := hF_fun.1 α hαl
    obtain ⟨y', _, hgay', hfinj⟩ := (hch α f).mp (hF_spec α f hαl hFαf).2
    rw [hg.2 α y' y hαl hgay' hgay] at hfinj
    obtain ⟨β, _, hfξβ⟩ := hfinj.1.1 ξ hξy
    obtain ⟨p, hp⟩ := exists_kpair hM α β
    refine ⟨p, (hmh ξ p).mpr ⟨α, f, β, hαl, ⟨y, hgay, hξy⟩, hmin, hFαf, hfξβ, hp⟩, fun p' hp' => ?_⟩
    obtain ⟨α', f', β', hα'l, hhit', hmin', hFα'f', hf'ξβ', hp'p⟩ := (hmh ξ p').mp hp'
    have hα_eq : α' = α := by
      rcases ord_trichotomy hM (ord_mem hlam.1 hα'l) (ord_mem hlam.1 hαl) with hlt | heq | hgt
      · exact absurd hlt (hmin α' hα'l hhit')
      · exact heq
      · exact absurd hgt (hmin' α hαl ⟨y, hgay, hξy⟩)
    rw [hα_eq] at hFα'f'
    have hf_eq : f' = f := hF_fun.2 α f' f hαl hFα'f' hFαf
    rw [hf_eq] at hf'ξβ'
    have hβ_eq : β' = β := hfinj.1.2 ξ β' β hξy hf'ξβ' hfξβ
    rw [hα_eq, hβ_eq] at hp'p
    exact kpair_unique hM hp'p hp
  have hδ_inj_L2 : InjectsZ δ L2 := by
    refine ⟨emb, ⟨fun ξ hξδ => ?_, fun ξ p1 p2 _ r1 r2 => ?_⟩, fun ξ1 ξ2 p _ _ r1 r2 => ?_⟩
    · obtain ⟨α, hαl, ⟨y, hgay, hξy⟩, hmin⟩ := hξ_exists ξ hξδ
      obtain ⟨f, _, hFαf⟩ := hF_fun.1 α hαl
      obtain ⟨y', _, hgay', hfinj⟩ := (hch α f).mp (hF_spec α f hαl hFαf).2
      rw [hg.2 α y' y hαl hgay' hgay] at hfinj
      obtain ⟨β, hβl, hfξβ⟩ := hfinj.1.1 ξ hξy
      obtain ⟨p, hp⟩ := exists_kpair hM α β
      exact ⟨p, (hL2 p).mpr ⟨α, β, hαl, hβl, hp⟩,
        (hemb ξ p).mpr ⟨hξδ, (hmh ξ p).mpr ⟨α, f, β, hαl, ⟨y, hgay, hξy⟩, hmin, hFαf, hfξβ, hp⟩⟩⟩
    · obtain ⟨α1, f1, β1, hα1, ⟨y1, hgy1, hξy1⟩, hmin1, hF1, hf1, hp1⟩ := (hmh ξ p1).mp ((hemb ξ p1).mp r1).2
      obtain ⟨α2, f2, β2, hα2, ⟨y2, hgy2, hξy2⟩, hmin2, hF2, hf2, hp2⟩ := (hmh ξ p2).mp ((hemb ξ p2).mp r2).2
      have hα_eq : α1 = α2 := by
        rcases ord_trichotomy hM (ord_mem hlam.1 hα1) (ord_mem hlam.1 hα2) with h | h | h
        · exact absurd h (hmin2 α1 hα1 ⟨y1, hgy1, hξy1⟩)
        · exact h
        · exact absurd h (hmin1 α2 hα2 ⟨y2, hgy2, hξy2⟩)
      rw [hα_eq] at hF1 hgy1
      have hf_eq : f1 = f2 := hF_fun.2 α2 f1 f2 hα2 hF1 hF2
      rw [hf_eq] at hf1
      obtain ⟨y2', _, hgy2', hfinj⟩ := (hch α2 f2).mp (hF_spec α2 f2 hα2 hF2).2
      rw [hg.2 α2 y2' y2 hα2 hgy2' hgy2] at hfinj
      have hβ_eq : β1 = β2 := hfinj.1.2 ξ β1 β2 hξy2 hf1 hf2
      rw [hα_eq, hβ_eq] at hp1
      exact kpair_unique hM hp1 hp2
    · obtain ⟨α1, f1, β1, hα1, ⟨y1, hgy1, hξ1y1⟩, _, hF1, hf1, hp1⟩ := (hmh ξ1 p).mp ((hemb ξ1 p).mp r1).2
      obtain ⟨α2, f2, β2, hα2, ⟨y2, hgy2, hξ2y2⟩, _, hF2, hf2, hp2⟩ := (hmh ξ2 p).mp ((hemb ξ2 p).mp r2).2
      obtain ⟨hα_eq, hβ_eq⟩ := kpair_inj hM hp1 hp2
      rw [hα_eq] at hF1 hgy1
      have hf_eq : f1 = f2 := hF_fun.2 α2 f1 f2 hα2 hF1 hF2
      rw [hf_eq, hβ_eq] at hf1
      have hy_eq : y1 = y2 := hg.2 α2 y1 y2 hα2 hgy1 hgy2
      rw [hy_eq] at hξ1y1
      obtain ⟨y2', _, hgy2', hfinj⟩ := (hch α2 f2).mp (hF_spec α2 f2 hα2 hF2).2
      rw [hg.2 α2 y2' y2 hα2 hgy2' hgy2] at hfinj
      exact hfinj.2 ξ1 ξ2 β2 hξ1y1 hξ2y2 hf1 hf2
  have hδ_lt_μ : MemZ δ μ := by
    rcases (ord_sub_iff hM hδ_ord hμ.1).mp hδ_sub_μ with heq | hlt
    · exact absurd (heq ▸ injects_trans hM hδ_inj_L2 hL2_inj) hμ.2.1
    · exact hlt
  obtain ⟨δ', hδ'⟩ := exists_succ hM δ
  refine ⟨δ', hμ_lim δ δ' hδ_lt_μ hδ', fun α y hαl hgay => ?_⟩
  have hyμ : MemZ y μ := by
    obtain ⟨y₀, hy₀μ, hgay₀⟩ := hg.1 α hαl
    rw [hg.2 α y y₀ hαl hgay hgay₀]; exact hy₀μ
  have hysubδ : SubZ y δ := fun z hzy => (hδ z).mpr ⟨y, (hRspec y).mpr ⟨hyμ, α, hαl, hgay⟩, hzy⟩
  rcases (ord_sub_iff hM (ord_mem hμ.1 hyμ) hδ_ord).mp hysubδ with rfl | hlt
  · exact (hδ' y).mpr (Or.inr rfl)
  · exact (hδ' y).mpr (Or.inl hlt)

/-- Any function `f : ω → μ` is bounded below `μ` when `HasCfGtZ μ lam` and `ω ⊆ lam`. -/
private lemma omega_fun_bounded {w lam μ f : M} (_hw : IsOmegaZ w) (hinf : SubZ w lam)
    (hcf : HasCfGtZ μ lam) (hμ_ne : ∃ z : M, MemZ z μ) (hf : IsFunZ f w μ) :
    ∃ δ : M, MemZ δ μ ∧ ∀ n y : M, MemZ n w → PairInZ f n y → MemZ y δ := by
  obtain ⟨z₀, hz₀μ⟩ := hμ_ne
  let extF : SFormula := (mem 0 2 ⊓ pairIn 3 0 1) ⊔ (∼(mem 0 2) ⊓ eq 1 4)
  have hSafe : Safe extF :=
    safe_sup
      (safe_inf (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))
        (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (safe_inf (safe_not (safe_mem (Or.inl (by omega)) (Or.inl (by omega))))
        (safe_eq (Or.inl (by omega)) (Or.inl (by omega))))
  let v : ℕ → M := Function.update (Function.update (Function.update (fun _ => w) 2 w) 3 f) 4 z₀
  have hext : ∀ a y : M, Formula.Realize extF (Function.update (Function.update v 0 a) 1 y) ↔
      (MemZ a w ∧ PairInZ f a y) ∨ (¬ MemZ a w ∧ y = z₀) := fun a y => by
    simp only [extF, Formula.realize_sup, Formula.realize_inf, Formula.realize_not,
      realize_mem, realize_eq,
      r_pairIn (f := 3) (a := 0) (b := 1) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
    simp [v]
  obtain ⟨g, _, hg⟩ := ax_graph hM extF hSafe lam v fun a _ => by
    by_cases haw : MemZ a w
    · obtain ⟨y, _, hfay⟩ := hf.1 a haw
      refine ⟨y, (hext a y).mpr (Or.inl ⟨haw, hfay⟩), fun y' hy' => ?_⟩
      rcases (hext a y').mp hy' with ⟨_, hfay'⟩ | ⟨hnot, _⟩
      · exact hf.2 a y' y haw hfay' hfay
      · exact absurd haw hnot
    · refine ⟨z₀, (hext a z₀).mpr (Or.inr ⟨haw, rfl⟩), fun y' hy' => ?_⟩
      rcases (hext a y').mp hy' with ⟨haw', _⟩ | ⟨_, rfl⟩
      · exact absurd haw' haw
      · rfl
  have hg_fun : IsFunZ g lam μ := by
    refine ⟨fun a hal => ?_, fun a y1 y2 _ p1 p2 => ?_⟩
    · by_cases haw : MemZ a w
      · obtain ⟨y, hyμ, hfay⟩ := hf.1 a haw
        exact ⟨y, hyμ, (hg a y).mpr ⟨hal, (hext a y).mpr (Or.inl ⟨haw, hfay⟩)⟩⟩
      · exact ⟨z₀, hz₀μ, (hg a z₀).mpr ⟨hal, (hext a z₀).mpr (Or.inr ⟨haw, rfl⟩)⟩⟩
    · rcases (hext a y1).mp ((hg a y1).mp p1).2 with ⟨h1, hf1⟩ | ⟨h1, hy1⟩
      · rcases (hext a y2).mp ((hg a y2).mp p2).2 with ⟨_, hf2⟩ | ⟨h2, _⟩
        · exact hf.2 a y1 y2 h1 hf1 hf2
        · exact absurd h1 h2
      · rcases (hext a y2).mp ((hg a y2).mp p2).2 with ⟨h2, _⟩ | ⟨_, hy2⟩
        · exact absurd h2 h1
        · exact hy1.trans hy2.symm
  obtain ⟨δ, hδμ, hδb⟩ := hcf g hg_fun
  exact ⟨δ, hδμ, fun n y hnw hfny =>
    hδb n y (hinf n hnw) ((hg n y).mpr ⟨hinf n hnw, (hext n y).mpr (Or.inl ⟨hnw, hfny⟩)⟩)⟩

/-- For any `ξ ∈ μ`, `{β ∈ μ | IsCofOmegaZ β ∧ MemZ ξ β}` meets every club `E` in `μ`. -/
private lemma cofOmega_tail_stationary {w lam μ ξ E : M} (hw : IsOmegaZ w)
    (hinf : SubZ w lam) (hμ_ord : IsOrdZ μ) (hcf : HasCfGtZ μ lam)
    (hξμ : MemZ ξ μ) (hE : IsClubZ E μ) :
    ∃ β : M, MemZ β μ ∧ IsCofOmegaZ β ∧ MemZ ξ β ∧ MemZ β E := by
  -- Start at `a₀ = min {γ ∈ E | ξ ∈ γ}`, step `x ↦ min {γ ∈ E | x ∈ γ}` (if `x ∈ μ`, else `x`).
  let minAboveE (x y : ℕ) : SFormula :=
    mem y 2 ⊓ mem x y ⊓ all 20 ((mem 20 2 ⊓ mem x 20) ⟹ ∼(mem 20 y))
  let stepF : SFormula := (mem 0 3 ⊓ minAboveE 0 1) ⊔ (∼(mem 0 3) ⊓ eq 1 0)
  have hSafeMin : Safe (minAboveE 0 1) :=
    safe_inf (safe_inf (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))
      (safe_mem (Or.inl (by omega)) (Or.inl (by omega))))
      (safe_all (safe_imp (safe_inf (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))
        (safe_mem (Or.inl (by omega)) (Or.inl (by omega))))
        (safe_not (safe_mem (Or.inl (by omega)) (Or.inl (by omega))))))
  have hSafeStep : Safe stepF :=
    safe_sup (safe_inf (safe_mem (Or.inl (by omega)) (Or.inl (by omega))) hSafeMin)
      (safe_inf (safe_not (safe_mem (Or.inl (by omega)) (Or.inl (by omega))))
        (safe_eq (Or.inl (by omega)) (Or.inl (by omega))))
  let v : ℕ → M := Function.update (Function.update (fun _ => μ) 2 E) 3 μ
  have hstep_iff : ∀ x y : M, Formula.Realize stepF (Function.update (Function.update v 0 x) 1 y) ↔
      (MemZ x μ ∧ MemZ y E ∧ MemZ x y ∧ ∀ z : M, MemZ z E → MemZ x z → ¬ MemZ z y) ∨
      (¬ MemZ x μ ∧ y = x) := fun x y => by
    simp only [stepF, minAboveE, Formula.realize_sup, Formula.realize_inf, Formula.realize_not,
      realize_all, Formula.realize_imp, realize_mem, realize_eq]
    simp only [v, Function.update_self,
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 1),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (1 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 0),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 1),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 0),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 1), and_assoc]
    refine or_congr_left (and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_)
    exact ⟨fun h z h1 h2 => h z ⟨h1, h2⟩, fun h z ⟨h1, h2⟩ => h z h1 h2⟩
  have hex_min : ∀ x : M, MemZ x μ →
      ∃ y : M, MemZ y E ∧ MemZ x y ∧ ∀ z : M, MemZ z E → MemZ x z → ¬ MemZ z y := by
    intro x hxμ
    obtain ⟨γ₀, hγ₀E, hxγ₀⟩ := hE.2.1 x hxμ
    let aboveF : SFormula := mem 2 0
    have hSafeAb : Safe aboveF := safe_mem (Or.inl (by omega)) (Or.inl (by omega))
    obtain ⟨A, hA⟩ := ax_sep hM aboveF 0 (by omega) hSafeAb E (Function.update (fun _ => x) 2 x)
    have hAspec : ∀ z : M, MemZ z A ↔ MemZ z E ∧ MemZ x z := fun z => by
      rw [hA z]; simp [aboveF, realize_mem]
    obtain ⟨y, hyA, hymin⟩ := ord_min_set hM A (fun z hz => ord_mem hμ_ord (hE.1 z ((hAspec z).mp hz).1))
      ⟨γ₀, (hAspec γ₀).mpr ⟨hγ₀E, hxγ₀⟩⟩
    obtain ⟨hyE, hxy⟩ := (hAspec y).mp hyA
    exact ⟨y, hyE, hxy, fun z hzE hxz => hymin z ((hAspec z).mpr ⟨hzE, hxz⟩)⟩
  obtain ⟨a₀, ha₀E, hξa₀, _⟩ := hex_min ξ hξμ
  obtain ⟨f, hftot, hfuniq, hf0, hfstep⟩ := omega_rec hM hw stepF hSafeStep v a₀ fun x => by
    by_cases hxμ : MemZ x μ
    · obtain ⟨y, hyE, hxy, hymin⟩ := hex_min x hxμ
      refine ⟨y, (hstep_iff x y).mpr (Or.inl ⟨hxμ, hyE, hxy, hymin⟩), fun y' hy' => ?_⟩
      rcases (hstep_iff x y').mp hy' with ⟨_, hy'E, hxy', hy'min⟩ | ⟨hnot, _⟩
      · rcases ord_trichotomy hM (ord_mem hμ_ord (hE.1 y' hy'E)) (ord_mem hμ_ord (hE.1 y hyE)) with h | h | h
        · exact absurd h (hymin y' hy'E hxy')
        · exact h
        · exact absurd h (hy'min y hyE hxy)
      · exact absurd hxμ hnot
    · refine ⟨x, (hstep_iff x x).mpr (Or.inr ⟨hxμ, rfl⟩), fun y' hy' => ?_⟩
      rcases (hstep_iff x y').mp hy' with ⟨hxμ', _⟩ | ⟨_, rfl⟩
      · exact absurd hxμ' hxμ
      · rfl
  -- Prove by `omega_ind` that `∀ n ∈ ω, f(n) ∈ E` (and `f(n) ∈ μ`)!
  have hf_in_E : ∀ n y : M, MemZ n w → PairInZ f n y → MemZ y E := by
    let inEF : SFormula := all 20 (pairIn 2 0 20 ⟹ mem 20 3)
    have hSafeInE : Safe inEF :=
      safe_all (safe_imp (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
        (safe_mem (Or.inl (by omega)) (Or.inl (by omega))))
    let vfE : ℕ → M := Function.update (Function.update (fun _ => w) 2 f) 3 E
    have hinE : ∀ n : M, Formula.Realize inEF (Function.update vfE 0 n) ↔
        ∀ y : M, PairInZ f n y → MemZ y E := fun n => by
      simp only [inEF, realize_all, Formula.realize_imp, realize_mem,
        r_pairIn (f := 2) (a := 0) (b := 20) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
      simp [vfE]
    intro n y hnw hfny
    refine (hinE n).mp (omega_ind hM hw inEF hSafeInE vfE ?_ ?_ n hnw) y hfny
    · intro e he
      refine (hinE e).mpr fun y hfy => ?_
      obtain ⟨e', he', he'w⟩ := hw.1.1
      rw [hfuniq e y a₀ (emp_unique hM he he' ▸ he'w) hfy (hf0 e he)]
      exact ha₀E
    · intro n s hnw hs ih
      have ih' := (hinE n).mp ih
      refine (hinE s).mpr fun y₂ hfsy₂ => ?_
      obtain ⟨y₁, hfny₁⟩ := hftot n hnw
      have hy₁E : MemZ y₁ E := ih' y₁ hfny₁
      have hy₁μ : MemZ y₁ μ := hE.1 y₁ hy₁E
      rcases (hstep_iff y₁ y₂).mp (hfstep n s y₁ y₂ hnw hs hfny₁ hfsy₂) with ⟨_, hy₂E, _, _⟩ | ⟨hnot, _⟩
      · exact hy₂E
      · exact absurd hy₁μ hnot
  have hf_fun : IsFunZ f w μ :=
    ⟨fun n hnw => by obtain ⟨y, hfy⟩ := hftot n hnw; exact ⟨y, hE.1 y (hf_in_E n y hnw hfy), hfy⟩,
      hfuniq⟩
  obtain ⟨δ, hδμ, hδb⟩ := omega_fun_bounded hM hw hinf hcf ⟨ξ, hξμ⟩ hf_fun
  -- Form `X = {y ∈ E | ∃ n ∈ w, PairInZ f n y}` and `β = ⋃ X`!
  let ranF : SFormula := ex 20 (mem 20 2 ⊓ pairIn 3 20 0)
  have hSafeRan : Safe ranF :=
    safe_ex (safe_inf (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))
      (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
  let vwf : ℕ → M := Function.update (Function.update (fun _ => w) 2 w) 3 f
  obtain ⟨X, hX⟩ := ax_sep hM ranF 0 (by omega) hSafeRan E vwf
  have hXspec : ∀ y : M, MemZ y X ↔ MemZ y E ∧ ∃ n : M, MemZ n w ∧ PairInZ f n y := fun y => by
    rw [hX y]
    simp only [ranF, realize_ex, Formula.realize_inf, realize_mem,
      r_pairIn (f := 3) (a := 20) (b := 0) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
    simp [vwf]
  obtain ⟨β, hβ⟩ := ax_union hM X
  have hβ_ord : IsOrdZ β := ord_union (fun y hy => ord_mem hμ_ord (hE.1 y ((hXspec y).mp hy).1)) hβ
  have hβ_sub_δ : SubZ β δ := fun z hz => by
    obtain ⟨y, hyX, hzy⟩ := (hβ z).mp hz
    obtain ⟨_, n, hnw, hfny⟩ := (hXspec y).mp hyX
    exact (ord_mem hμ_ord hδμ).1 y (hδb n y hnw hfny) z hzy
  have hβμ : MemZ β μ := by
    rcases (ord_sub_iff hM hβ_ord (ord_mem hμ_ord hδμ)).mp hβ_sub_δ with rfl | hlt
    · exact hδμ
    · exact hμ_ord.1 δ hδμ β hlt
  obtain ⟨e0, he0, he0w⟩ := hw.1.1
  have ha₀X : MemZ a₀ X := (hXspec a₀).mpr ⟨ha₀E, e0, he0w, hf0 e0 he0⟩
  have hβE : MemZ β E := hE.2.2 X β (fun y hy => ((hXspec y).mp hy).1) ⟨a₀, ha₀X⟩ hβ hβμ
  have hξβ : MemZ ξ β := (hβ ξ).mpr ⟨a₀, ha₀X, hξa₀⟩
  -- For every `n ∈ w`, `f(n) ∈ f(n+1) ⊆ β`, so `f : w → β` and `IsCofOmegaZ β`!
  have hf_in_β : ∀ n y : M, MemZ n w → PairInZ f n y → MemZ y β := by
    intro n y hnw hfny
    obtain ⟨s, hs, hsw⟩ := hw.1.2 n hnw
    obtain ⟨y₂, hfsy₂⟩ := hftot s hsw
    have hyμ : MemZ y μ := hE.1 y (hf_in_E n y hnw hfny)
    rcases (hstep_iff y y₂).mp (hfstep n s y y₂ hnw hs hfny hfsy₂) with ⟨_, hy₂E, hyy₂, _⟩ | ⟨hnot, _⟩
    · exact (hβ y).mpr ⟨y₂, (hXspec y₂).mpr ⟨hy₂E, s, hsw, hfsy₂⟩, hyy₂⟩
    · exact absurd hyμ hnot
  refine ⟨β, hβμ, ⟨⟨ξ, hξβ⟩, w, f, hw, ⟨fun n hnw => ?_, hfuniq⟩, fun η hηβ => ?_⟩, hξβ, hβE⟩
  · obtain ⟨y, hfny⟩ := hftot n hnw
    exact ⟨y, hf_in_β n y hnw hfny, hfny⟩
  · obtain ⟨y, hyX, hηy⟩ := (hβ η).mp hηβ
    obtain ⟨_, n, hnw, hfny⟩ := (hXspec y).mp hyX
    exact ⟨n, y, hnw, hfny, hηy⟩

/-- The intersection of `lam` many clubs in `μ` is a club in `μ` when `HasCfGtZ μ lam`. -/
private lemma inter_lambda_clubs_isClub {w lam μ F : M} (hw : IsOmegaZ w)
    (hinf : SubZ w lam) (hμ_ord : IsOrdZ μ) (hμ_lim : ∀ β s : M, MemZ β μ → IsSuccZ s β → MemZ s μ)
    (hcf : HasCfGtZ μ lam)
    (hF_tot : ∀ α : M, MemZ α lam → ∃ E : M, PairInZ F α E)
    (hF_uniq : ∀ α E₁ E₂ : M, MemZ α lam → PairInZ F α E₁ → PairInZ F α E₂ → E₁ = E₂)
    (hF_club : ∀ α E : M, MemZ α lam → PairInZ F α E → IsClubZ E μ) :
    ∃ D : M, IsClubZ D μ ∧ ∀ β : M, MemZ β D ↔ MemZ β μ ∧ ∀ α E : M, MemZ α lam → PairInZ F α E → MemZ β E := by
  let inAllF : SFormula := all 20 (all 21 ((mem 20 2 ⊓ pairIn 3 20 21) ⟹ mem 0 21))
  have hSafeInAll : Safe inAllF :=
    safe_all (safe_all (safe_imp
      (safe_inf (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))
        (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))))
  let vLF : ℕ → M := Function.update (Function.update (fun _ => lam) 2 lam) 3 F
  obtain ⟨D, hD⟩ := ax_sep hM inAllF 0 (by omega) hSafeInAll μ vLF
  have hDspec : ∀ β : M, MemZ β D ↔ MemZ β μ ∧ ∀ α E : M, MemZ α lam → PairInZ F α E → MemZ β E := fun β => by
    rw [hD β]
    simp only [inAllF, realize_all, Formula.realize_imp, Formula.realize_inf, realize_mem,
      r_pairIn (f := 3) (a := 20) (b := 21) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
    simp only [vLF, Function.update_self,
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 21),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 0),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 21),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 0),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 21),
      Function.update_of_ne (by omega : (20 : ℕ) ≠ 21)]
    refine and_congr_right fun _ => ⟨fun h α E h1 h2 => h α E ⟨h1, h2⟩, fun h α E ⟨h1, h2⟩ => h α E h1 h2⟩
  refine ⟨D, ⟨fun β hβ => ((hDspec β).mp hβ).1, ?_, ?_⟩, hDspec⟩
  · -- Unboundedness of `D`! Given `γ ∈ μ`, build `f : ω → μ` by `f(0) = γ + 1`,
    -- `f(n+1) = ⋃_{α ∈ lam} min {ξ ∈ F(α) | f(n) ∈ ξ}`!
    intro γ hγμ
    obtain ⟨γs, hγs⟩ := exists_succ hM γ
    have hγsμ : MemZ γs μ := hμ_lim γ γs hγμ hγs
    -- Helper: for any `x ∈ μ` and `α ∈ lam`, unique `η = min {ξ ∈ F(α) | x ∈ ξ}`!
    let nextInF (a x y : ℕ) : SFormula :=
      ex 20 (pairIn 3 a 20 ⊓ mem y 20 ⊓ mem x y ⊓ all 21 ((mem 21 20 ⊓ mem x 21) ⟹ ∼(mem 21 y)))
    have hSafeNext : ∀ a x y : ℕ, SafeVar a → SafeVar x → SafeVar y → Safe (nextInF a x y) :=
      fun _ _ _ ha hx hy =>
        safe_ex (safe_inf (safe_inf (safe_inf
          (safe_pairIn (Or.inl (by omega)) ha (Or.inl (by omega)))
          (safe_mem hy (Or.inl (by omega))))
          (safe_mem hx hy))
          (safe_all (safe_imp (safe_inf (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))
            (safe_mem hx (Or.inl (by omega))))
            (safe_not (safe_mem (Or.inl (by omega)) hy)))))
    have hex_next : ∀ x α : M, MemZ x μ → MemZ α lam →
        ∃ η : M, (∃ E : M, PairInZ F α E ∧ MemZ η E ∧ MemZ x η ∧
          ∀ z : M, MemZ z E → MemZ x z → ¬ MemZ z η) ∧
        ∀ η' : M, (∃ E : M, PairInZ F α E ∧ MemZ η' E ∧ MemZ x η' ∧
          ∀ z : M, MemZ z E → MemZ x z → ¬ MemZ z η') → η' = η := by
      intro x α hxμ hαl
      obtain ⟨E, hFE⟩ := hF_tot α hαl
      have hE := hF_club α E hαl hFE
      obtain ⟨ξ₀, hξ₀E, hxξ₀⟩ := hE.2.1 x hxμ
      obtain ⟨A, hA⟩ := ax_sep hM (mem 2 0) 0 (by omega)
        (safe_mem (Or.inl (by omega)) (Or.inl (by omega))) E (Function.update (fun _ => x) 2 x)
      have hAspec : ∀ z : M, MemZ z A ↔ MemZ z E ∧ MemZ x z := fun z => by
        rw [hA z]; simp [realize_mem]
      obtain ⟨η, hηA, hηmin⟩ := ord_min_set hM A (fun z hz => ord_mem hμ_ord (hE.1 z ((hAspec z).mp hz).1))
        ⟨ξ₀, (hAspec ξ₀).mpr ⟨hξ₀E, hxξ₀⟩⟩
      obtain ⟨hηE, hxη⟩ := (hAspec η).mp hηA
      refine ⟨η, ⟨E, hFE, hηE, hxη, fun z hzE hxz => hηmin z ((hAspec z).mpr ⟨hzE, hxz⟩)⟩, ?_⟩
      rintro η' ⟨E', hFE', hη'E', hxη', hη'min⟩
      rw [hF_uniq α E' E hαl hFE' hFE] at hη'E' hη'min
      rcases ord_trichotomy hM (ord_mem hμ_ord (hE.1 η' hη'E')) (ord_mem hμ_ord (hE.1 η hηE)) with h | h | h
      · exact absurd h (hηmin η' ((hAspec η').mpr ⟨hη'E', hxη'⟩))
      · exact h
      · exact absurd h (hη'min η hηE hxη)
    -- Step formula `stepF(0=x, 1=y)` with params `2=lam, 3=F, 4=μ`:
    -- `(x ∈ μ ∧ ∀ z, z ∈ y ↔ ∃ α ∈ lam, ∃ η, nextInF α x η ∧ z ∈ η) ∨ (¬ x ∈ μ ∧ y = x)`
    let supF : SFormula := all 22 (mem 22 1 ⇔ ex 23 (ex 24 (mem 23 2 ⊓ nextInF 23 0 24 ⊓ mem 22 24)))
    let stepF : SFormula := (mem 0 4 ⊓ supF) ⊔ (∼(mem 0 4) ⊓ eq 1 0)
    have hSafeStep : Safe stepF :=
      safe_sup
        (safe_inf (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))
          (safe_all (safe_iff (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))
            (safe_ex (safe_ex (safe_inf (safe_inf (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))
              (hSafeNext 23 0 24 (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
              (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))))))))
        (safe_inf (safe_not (safe_mem (Or.inl (by omega)) (Or.inl (by omega))))
          (safe_eq (Or.inl (by omega)) (Or.inl (by omega))))
    let vst : ℕ → M := Function.update vLF 4 μ
    let IsNext (α x η : M) : Prop :=
      ∃ E : M, PairInZ F α E ∧ MemZ η E ∧ MemZ x η ∧ ∀ z : M, MemZ z E → MemZ x z → ¬ MemZ z η
    have hstep_iff : ∀ x y : M, Formula.Realize stepF (Function.update (Function.update vst 0 x) 1 y) ↔
        (MemZ x μ ∧ ∀ z : M, MemZ z y ↔ ∃ α η : M, MemZ α lam ∧ IsNext α x η ∧ MemZ z η) ∨
        (¬ MemZ x μ ∧ y = x) := fun x y => by
      simp only [stepF, supF, nextInF, IsNext, Formula.realize_sup, Formula.realize_inf,
        Formula.realize_not, realize_all, realize_ex, Formula.realize_iff, Formula.realize_imp,
        realize_mem, realize_eq,
        r_pairIn (f := 3) (a := 23) (b := 20) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
      simp only [vst, vLF, Function.update_self,
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 1),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 21),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 22),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 23),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 24),
        Function.update_of_ne (by omega : (1 : ℕ) ≠ 22),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 0),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 1),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 3),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 4),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 22),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 23),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 24),
        Function.update_of_ne (by omega : (3 : ℕ) ≠ 0),
        Function.update_of_ne (by omega : (3 : ℕ) ≠ 1),
        Function.update_of_ne (by omega : (3 : ℕ) ≠ 4),
        Function.update_of_ne (by omega : (3 : ℕ) ≠ 20),
        Function.update_of_ne (by omega : (3 : ℕ) ≠ 22),
        Function.update_of_ne (by omega : (3 : ℕ) ≠ 23),
        Function.update_of_ne (by omega : (3 : ℕ) ≠ 24),
        Function.update_of_ne (by omega : (4 : ℕ) ≠ 0),
        Function.update_of_ne (by omega : (4 : ℕ) ≠ 1),
        Function.update_of_ne (by omega : (20 : ℕ) ≠ 21),
        Function.update_of_ne (by omega : (22 : ℕ) ≠ 23),
        Function.update_of_ne (by omega : (22 : ℕ) ≠ 24),
        Function.update_of_ne (by omega : (23 : ℕ) ≠ 20),
        Function.update_of_ne (by omega : (23 : ℕ) ≠ 24),
        Function.update_of_ne (by omega : (24 : ℕ) ≠ 20),
        Function.update_of_ne (by omega : (24 : ℕ) ≠ 21)]
      refine or_congr_left (and_congr_right fun _ => forall_congr' fun z => iff_congr Iff.rfl
        (exists_congr fun α => exists_congr fun η => ?_))
      constructor
      · rintro ⟨⟨hαl, E, ⟨⟨hFE, hηE⟩, hxη⟩, hmin⟩, hzη⟩
        exact ⟨hαl, ⟨E, hFE, hηE, hxη, fun w h1 h2 => hmin w ⟨h1, h2⟩⟩, hzη⟩
      · rintro ⟨hαl, ⟨E, hFE, hηE, hxη, hmin⟩, hzη⟩
        exact ⟨⟨hαl, E, ⟨⟨hFE, hηE⟩, hxη⟩, fun w ⟨h1, h2⟩ => hmin w h1 h2⟩, hzη⟩
    -- Prove every `x ∈ μ` has a unique supremum `y ∈ μ`!
    have hex_sup : ∀ x : M, MemZ x μ →
        ∃ y : M, MemZ y μ ∧ ∀ z : M, MemZ z y ↔ ∃ α η : M, MemZ α lam ∧ IsNext α x η ∧ MemZ z η := by
      intro x hxμ
      let nxF : SFormula := nextInF 0 4 1
      have hSafeNx : Safe nxF :=
        hSafeNext 0 4 1 (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      let vnx : ℕ → M := Function.update vLF 4 x
      have hnx : ∀ α η : M, Formula.Realize nxF (Function.update (Function.update vnx 0 α) 1 η) ↔
          IsNext α x η := fun α η => by
        simp only [nxF, nextInF, IsNext, realize_ex, realize_all, Formula.realize_inf,
          Formula.realize_imp, Formula.realize_not, realize_mem,
          r_pairIn (f := 3) (a := 0) (b := 20) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
        simp only [vnx, vLF, Function.update_self,
          Function.update_of_ne (by omega : (0 : ℕ) ≠ 1),
          Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
          Function.update_of_ne (by omega : (1 : ℕ) ≠ 20),
          Function.update_of_ne (by omega : (1 : ℕ) ≠ 21),
          Function.update_of_ne (by omega : (3 : ℕ) ≠ 0),
          Function.update_of_ne (by omega : (3 : ℕ) ≠ 1),
          Function.update_of_ne (by omega : (3 : ℕ) ≠ 4),
          Function.update_of_ne (by omega : (3 : ℕ) ≠ 20),
          Function.update_of_ne (by omega : (4 : ℕ) ≠ 0),
          Function.update_of_ne (by omega : (4 : ℕ) ≠ 1),
          Function.update_of_ne (by omega : (4 : ℕ) ≠ 20),
          Function.update_of_ne (by omega : (4 : ℕ) ≠ 21),
          Function.update_of_ne (by omega : (20 : ℕ) ≠ 21)]
        refine exists_congr fun E => ?_
        constructor
        · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨h1, h2, h3, fun w a b => h4 w ⟨a, b⟩⟩
        · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨⟨h1, h2⟩, h3⟩, fun w ⟨a, b⟩ => h4 w a b⟩
      have hnx_uniq : ∀ α : M, MemZ α lam →
          ∃ η : M, Formula.Realize nxF (Function.update (Function.update vnx 0 α) 1 η) ∧
            ∀ η' : M, Formula.Realize nxF (Function.update (Function.update vnx 0 α) 1 η') → η' = η := by
        intro α hαl
        obtain ⟨η, hη, hηu⟩ := hex_next x α hxμ hαl
        exact ⟨η, (hnx α η).mpr hη, fun η' hη' => hηu η' ((hnx α η').mp hη')⟩
      obtain ⟨g, _, hg⟩ := ax_graph hM nxF hSafeNx lam vnx hnx_uniq
      obtain ⟨R, hR⟩ := ax_repl_exact hM nxF hSafeNx lam vnx hnx_uniq
      obtain ⟨y, hy⟩ := ax_union hM R
      have hg_fun : IsFunZ g lam μ := by
        refine ⟨fun α hαl => ?_, fun α η1 η2 hαl p1 p2 => ?_⟩
        · obtain ⟨η, hη, _⟩ := hnx_uniq α hαl
          obtain ⟨E, hFE, hηE, _, _⟩ := (hnx α η).mp hη
          exact ⟨η, (hF_club α E hαl hFE).1 η hηE, (hg α η).mpr ⟨hαl, hη⟩⟩
        · obtain ⟨_, _, hu⟩ := hnx_uniq α hαl
          exact (hu η1 ((hg α η1).mp p1).2).trans (hu η2 ((hg α η2).mp p2).2).symm
      obtain ⟨δ, hδμ, hδb⟩ := hcf g hg_fun
      have hy_ord : IsOrdZ y := ord_union (fun η hηR => by
        obtain ⟨α, hαl, hη⟩ := (hR η).mp hηR
        obtain ⟨E, hFE, hηE, _, _⟩ := (hnx α η).mp hη
        exact ord_mem hμ_ord ((hF_club α E hαl hFE).1 η hηE)) hy
      have hy_sub_δ : SubZ y δ := fun z hz => by
        obtain ⟨η, hηR, hzη⟩ := (hy z).mp hz
        obtain ⟨α, hαl, hη⟩ := (hR η).mp hηR
        exact (ord_mem hμ_ord hδμ).1 η (hδb α η hαl ((hg α η).mpr ⟨hαl, hη⟩)) z hzη
      have hyμ : MemZ y μ := by
        rcases (ord_sub_iff hM hy_ord (ord_mem hμ_ord hδμ)).mp hy_sub_δ with rfl | hlt
        · exact hδμ
        · exact hμ_ord.1 δ hδμ y hlt
      refine ⟨y, hyμ, fun z => ?_⟩
      rw [hy z]
      constructor
      · rintro ⟨η, hηR, hzη⟩
        obtain ⟨α, hαl, hη⟩ := (hR η).mp hηR
        exact ⟨α, η, hαl, (hnx α η).mp hη, hzη⟩
      · rintro ⟨α, η, hαl, hη, hzη⟩
        exact ⟨η, (hR η).mpr ⟨α, hαl, (hnx α η).mpr hη⟩, hzη⟩
    -- Run `omega_rec`!
    obtain ⟨f, hftot, hfuniq, hf0, hfstep⟩ := omega_rec hM hw stepF hSafeStep vst γs fun x => by
      by_cases hxμ : MemZ x μ
      · obtain ⟨y, _, hy⟩ := hex_sup x hxμ
        refine ⟨y, (hstep_iff x y).mpr (Or.inl ⟨hxμ, hy⟩), fun y' hy' => ?_⟩
        rcases (hstep_iff x y').mp hy' with ⟨_, hy'⟩ | ⟨hnot, _⟩
        · exact ax_ext hM y' y fun z => by rw [hy' z, hy z]
        · exact absurd hxμ hnot
      · refine ⟨x, (hstep_iff x x).mpr (Or.inr ⟨hxμ, rfl⟩), fun y' hy' => ?_⟩
        rcases (hstep_iff x y').mp hy' with ⟨hxμ', _⟩ | ⟨_, rfl⟩
        · exact absurd hxμ' hxμ
        · rfl
    -- Prove by `omega_ind` that `∀ n ∈ w, f(n) ∈ μ`!
    have hf_in_μ : ∀ n y : M, MemZ n w → PairInZ f n y → MemZ y μ := by
      let inμF : SFormula := all 20 (pairIn 2 0 20 ⟹ mem 20 3)
      have hSafeInμ : Safe inμF :=
        safe_all (safe_imp (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
          (safe_mem (Or.inl (by omega)) (Or.inl (by omega))))
      let vfμ : ℕ → M := Function.update (Function.update (fun _ => w) 2 f) 3 μ
      have hinμ : ∀ n : M, Formula.Realize inμF (Function.update vfμ 0 n) ↔
          ∀ y : M, PairInZ f n y → MemZ y μ := fun n => by
        simp only [inμF, realize_all, Formula.realize_imp, realize_mem,
          r_pairIn (f := 2) (a := 0) (b := 20) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
        simp [vfμ]
      intro n y hnw hfny
      refine (hinμ n).mp (omega_ind hM hw inμF hSafeInμ vfμ ?_ ?_ n hnw) y hfny
      · intro e he
        refine (hinμ e).mpr fun y hfy => ?_
        obtain ⟨e', he', he'w⟩ := hw.1.1
        rw [hfuniq e y γs (emp_unique hM he he' ▸ he'w) hfy (hf0 e he)]
        exact hγsμ
      · intro n s hnw hs ih
        have ih' := (hinμ n).mp ih
        refine (hinμ s).mpr fun y₂ hfsy₂ => ?_
        obtain ⟨y₁, hfny₁⟩ := hftot n hnw
        have hy₁μ : MemZ y₁ μ := ih' y₁ hfny₁
        obtain ⟨y', hy'μ, hy'spec⟩ := hex_sup y₁ hy₁μ
        rcases (hstep_iff y₁ y₂).mp (hfstep n s y₁ y₂ hnw hs hfny₁ hfsy₂) with ⟨_, hy₂spec⟩ | ⟨hnot, _⟩
        · rw [ax_ext hM y₂ y' (fun z => by rw [hy₂spec z, hy'spec z])]; exact hy'μ
        · exact absurd hy₁μ hnot
    have hf_fun : IsFunZ f w μ :=
      ⟨fun n hnw => by obtain ⟨y, hfy⟩ := hftot n hnw; exact ⟨y, hf_in_μ n y hnw hfy, hfy⟩, hfuniq⟩
    obtain ⟨δb, hδbμ, hδb⟩ := omega_fun_bounded hM hw hinf hcf ⟨γ, hγμ⟩ hf_fun
    -- Let `X = ran(f)` and `δ = ⋃ X`.
    let ranF : SFormula := ex 20 (mem 20 2 ⊓ pairIn 3 20 0)
    have hSafeRan : Safe ranF :=
      safe_ex (safe_inf (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))
        (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
    let vwf : ℕ → M := Function.update (Function.update (fun _ => w) 2 w) 3 f
    obtain ⟨X, hX⟩ := ax_sep hM ranF 0 (by omega) hSafeRan μ vwf
    have hXspec : ∀ y : M, MemZ y X ↔ MemZ y μ ∧ ∃ n : M, MemZ n w ∧ PairInZ f n y := fun y => by
      rw [hX y]
      simp only [ranF, realize_ex, Formula.realize_inf, realize_mem,
        r_pairIn (f := 3) (a := 20) (b := 0) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
      simp [vwf]
    obtain ⟨δ, hδ⟩ := ax_union hM X
    have hδ_ord : IsOrdZ δ := ord_union (fun y hy => ord_mem hμ_ord ((hXspec y).mp hy).1) hδ
    have hδ_sub : SubZ δ δb := fun z hz => by
      obtain ⟨y, hyX, hzy⟩ := (hδ z).mp hz
      obtain ⟨_, n, hnw, hfny⟩ := (hXspec y).mp hyX
      exact (ord_mem hμ_ord hδbμ).1 y (hδb n y hnw hfny) z hzy
    have hδμ : MemZ δ μ := by
      rcases (ord_sub_iff hM hδ_ord (ord_mem hμ_ord hδbμ)).mp hδ_sub with rfl | hlt
      · exact hδbμ
      · exact hμ_ord.1 δb hδbμ δ hlt
    obtain ⟨e0, he0, he0w⟩ := hw.1.1
    have hγsX : MemZ γs X := (hXspec γs).mpr ⟨hγsμ, e0, he0w, hf0 e0 he0⟩
    have hγδ : MemZ γ δ := (hδ γ).mpr ⟨γs, hγsX, (hγs γ).mpr (Or.inr rfl)⟩
    -- Show `δ ∈ D`, i.e., for every `α ∈ lam` and `PairInZ F α E`, `δ ∈ E`!
    have hδD : MemZ δ D := by
      refine (hDspec δ).mpr ⟨hδμ, fun α E hαl hFE => ?_⟩
      have hE := hF_club α E hαl hFE
      -- Form `Y = {η ∈ E | ∃ n ∈ w, ∃ x, PairInZ f n x ∧ IsNext α x η}`!
      let ySetF : SFormula := ex 23 (ex 24 (mem 23 2 ⊓ pairIn 4 23 24 ⊓ nextInF 5 24 0))
      have hSafeY : Safe ySetF :=
        safe_ex (safe_ex (safe_inf (safe_inf (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))
          (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
          (hSafeNext 5 24 0 (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
      let vY : ℕ → M := Function.update (Function.update (Function.update (Function.update (fun _ => w) 2 w) 3 F) 4 f) 5 α
      obtain ⟨Y, hY⟩ := ax_sep hM ySetF 0 (by omega) hSafeY E vY
      have hYspec : ∀ η : M, MemZ η Y ↔ MemZ η E ∧ ∃ n x : M, MemZ n w ∧ PairInZ f n x ∧ IsNext α x η := fun η => by
        rw [hY η]
        simp only [ySetF, nextInF, IsNext, realize_ex, realize_all, Formula.realize_inf,
          Formula.realize_imp, Formula.realize_not, realize_mem,
          r_pairIn (f := 4) (a := 23) (b := 24) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
          r_pairIn (f := 3) (a := 5) (b := 20) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
        simp only [vY, Function.update_self,
          Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
          Function.update_of_ne (by omega : (0 : ℕ) ≠ 21),
          Function.update_of_ne (by omega : (0 : ℕ) ≠ 23),
          Function.update_of_ne (by omega : (0 : ℕ) ≠ 24),
          Function.update_of_ne (by omega : (2 : ℕ) ≠ 0),
          Function.update_of_ne (by omega : (2 : ℕ) ≠ 3),
          Function.update_of_ne (by omega : (2 : ℕ) ≠ 4),
          Function.update_of_ne (by omega : (2 : ℕ) ≠ 5),
          Function.update_of_ne (by omega : (2 : ℕ) ≠ 23),
          Function.update_of_ne (by omega : (2 : ℕ) ≠ 24),
          Function.update_of_ne (by omega : (3 : ℕ) ≠ 0),
          Function.update_of_ne (by omega : (3 : ℕ) ≠ 4),
          Function.update_of_ne (by omega : (3 : ℕ) ≠ 5),
          Function.update_of_ne (by omega : (3 : ℕ) ≠ 20),
          Function.update_of_ne (by omega : (3 : ℕ) ≠ 23),
          Function.update_of_ne (by omega : (3 : ℕ) ≠ 24),
          Function.update_of_ne (by omega : (4 : ℕ) ≠ 0),
          Function.update_of_ne (by omega : (4 : ℕ) ≠ 5),
          Function.update_of_ne (by omega : (4 : ℕ) ≠ 23),
          Function.update_of_ne (by omega : (4 : ℕ) ≠ 24),
          Function.update_of_ne (by omega : (5 : ℕ) ≠ 0),
          Function.update_of_ne (by omega : (5 : ℕ) ≠ 20),
          Function.update_of_ne (by omega : (5 : ℕ) ≠ 23),
          Function.update_of_ne (by omega : (5 : ℕ) ≠ 24),
          Function.update_of_ne (by omega : (20 : ℕ) ≠ 21),
          Function.update_of_ne (by omega : (23 : ℕ) ≠ 24),
          Function.update_of_ne (by omega : (24 : ℕ) ≠ 20),
          Function.update_of_ne (by omega : (24 : ℕ) ≠ 21)]
        refine and_congr_right fun _ => exists_congr fun n => exists_congr fun x => ?_
        constructor
        · rintro ⟨⟨hnw, hfnx⟩, E', ⟨⟨hFE', hηE'⟩, hxη⟩, hmin⟩
          exact ⟨hnw, hfnx, E', hFE', hηE', hxη, fun w a b => hmin w ⟨a, b⟩⟩
        · rintro ⟨hnw, hfnx, E', hFE', hηE', hxη, hmin⟩
          exact ⟨⟨hnw, hfnx⟩, E', ⟨⟨hFE', hηE'⟩, hxη⟩, fun w ⟨a, b⟩ => hmin w a b⟩
      obtain ⟨η₀, hη₀, _⟩ := hex_next γs α hγsμ hαl
      have hη₀E : MemZ η₀ E := by
        obtain ⟨E', hFE', hη₀E', _, _⟩ := hη₀
        rw [hF_uniq α E' E hαl hFE' hFE] at hη₀E'; exact hη₀E'
      have hYne : ∃ η : M, MemZ η Y := ⟨η₀, (hYspec η₀).mpr ⟨hη₀E, e0, γs, he0w, hf0 e0 he0, hη₀⟩⟩
      have hδ_is_UY : IsUnionZ δ Y := fun z => by
        constructor
        · intro hzδ
          obtain ⟨x, hxX, hzx⟩ := (hδ z).mp hzδ
          obtain ⟨hxμ, n, hnw, hfnx⟩ := (hXspec x).mp hxX
          obtain ⟨η, hη, _⟩ := hex_next x α hxμ hαl
          have ⟨E', hFE', hηE', hxη, _⟩ := hη
          have hηE : MemZ η E := by rw [hF_uniq α E' E hαl hFE' hFE] at hηE'; exact hηE'
          exact ⟨η, (hYspec η).mpr ⟨hηE, n, x, hnw, hfnx, hη⟩, (ord_mem hμ_ord (hE.1 η hηE)).1 x hxη z hzx⟩
        · rintro ⟨η, hηY, hzη⟩
          obtain ⟨_, n, x, hnw, hfnx, hη⟩ := (hYspec η).mp hηY
          obtain ⟨s, hs, hsw⟩ := hw.1.2 n hnw
          obtain ⟨y, hfsy⟩ := hftot s hsw
          have hxμ : MemZ x μ := hf_in_μ n x hnw hfnx
          rcases (hstep_iff x y).mp (hfstep n s x y hnw hs hfnx hfsy) with ⟨_, hyspec⟩ | ⟨hnot, _⟩
          · exact (hδ z).mpr ⟨y, (hXspec y).mpr ⟨hf_in_μ s y hsw hfsy, s, hsw, hfsy⟩,
              (hyspec z).mpr ⟨α, η, hαl, hη, hzη⟩⟩
          · exact absurd hxμ hnot
      exact hE.2.2 Y δ (fun η hη => ((hYspec η).mp hη).1) hYne hδ_is_UY hδμ
    exact ⟨δ, hδD, hγδ⟩
  · -- Closedness of `D`!
    intro x u hxsub hxne hu huμ
    refine (hDspec u).mpr ⟨huμ, fun α E hαl hFE => ?_⟩
    exact (hF_club α E hαl hFE).2.2 x u (fun z hz => ((hDspec z).mp (hxsub z hz)).2 α E hαl hFE) hxne hu huμ

end Part5

section UlamFormulas

private noncomputable def ulamMemF (β α ξ : ℕ) : SFormula :=
  mem β 2 ⊓ mem ξ β ⊓ ex 20 (pairIn 3 β 20 ⊓ pairIn 20 ξ α)

private noncomputable def isUlamCellF (A α ξ : ℕ) : SFormula :=
  all 21 (mem 21 A ⇔ ulamMemF 21 α ξ)

private noncomputable def cellStatF (α ξ : ℕ) : SFormula :=
  ex 25 (isUlamCellF 25 α ξ ⊓ isStationaryF 25 4)

private noncomputable def isMinAlphaF (ξ α : ℕ) : SFormula :=
  mem α 5 ⊓ cellStatF α ξ ⊓ all 26 ((mem 26 5 ⊓ cellStatF 26 ξ) ⟹ ∼(mem 26 α))

private lemma safe_ulamMemF {β α ξ : ℕ} (hβ : SafeVar β) (hα : SafeVar α) (hξ : SafeVar ξ) :
    Safe (ulamMemF β α ξ) :=
  safe_inf (safe_inf (safe_mem hβ (Or.inl (by omega))) (safe_mem hξ hβ))
    (safe_ex (safe_inf (safe_pairIn (Or.inl (by omega)) hβ (Or.inl (by omega)))
      (safe_pairIn (Or.inl (by omega)) hξ hα)))

private lemma safe_isUlamCellF {A α ξ : ℕ} (hA : SafeVar A) (hα : SafeVar α) (hξ : SafeVar ξ) :
    Safe (isUlamCellF A α ξ) :=
  safe_all (safe_iff (safe_mem (Or.inl (by omega)) hA)
    (safe_ulamMemF (Or.inl (by omega)) hα hξ))

private lemma safe_cellStatF {α ξ : ℕ} (hα : SafeVar α) (hξ : SafeVar ξ) :
    Safe (cellStatF α ξ) :=
  safe_ex (safe_inf (safe_isUlamCellF (Or.inl (by omega)) hα hξ)
    (safe_isStationaryF (Or.inl (by omega)) (Or.inl (by omega))))

private lemma safe_isMinAlphaF {ξ α : ℕ} (hξ : SafeVar ξ) (hα : SafeVar α) :
    Safe (isMinAlphaF ξ α) :=
  safe_inf (safe_inf (safe_mem hα (Or.inl (by omega))) (safe_cellStatF hα hξ))
    (safe_all (safe_imp (safe_inf (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))
      (safe_cellStatF (Or.inl (by omega)) hξ))
      (safe_not (safe_mem (Or.inl (by omega)) hα))))

end UlamFormulas

section Part5Ulam

variable {M : Type u} [setLang.Structure M]

private def InUlam (Scof Finj α ξ β : M) : Prop :=
  MemZ β Scof ∧ MemZ ξ β ∧ ∃ f : M, PairInZ Finj β f ∧ PairInZ f ξ α

private def CellStat (Scof Finj μ α ξ : M) : Prop :=
  ∃ A : M, (∀ β : M, MemZ β A ↔ InUlam Scof Finj α ξ β) ∧ IsStationaryZ A μ

private def IsMinAlpha (Scof Finj lam μ ξ α : M) : Prop :=
  MemZ α lam ∧ CellStat Scof Finj μ α ξ ∧
  ∀ α' : M, MemZ α' lam → CellStat Scof Finj μ α' ξ → ¬ MemZ α' α

variable (hM : M ⊨ ZFC)
include hM

private lemma ulam_hex_cell (Scof Finj α ξ : M) :
    ∃ A : M, ∀ β : M, MemZ β A ↔ InUlam Scof Finj α ξ β := by
  let vSF : ℕ → M := Function.update (Function.update (fun _ => Scof) 2 Scof) 3 Finj
  let cellF : SFormula := mem 4 0 ⊓ ex 20 (pairIn 3 0 20 ⊓ pairIn 20 4 5)
  have hSafeCell : Safe cellF :=
    safe_inf (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))
      (safe_ex (safe_inf (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
        (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
  let vc : ℕ → M := Function.update (Function.update vSF 4 ξ) 5 α
  obtain ⟨A, hA⟩ := ax_sep hM cellF 0 (by omega) hSafeCell Scof vc
  refine ⟨A, fun β => ?_⟩
  rw [hA β]
  simp only [cellF, InUlam, realize_ex, Formula.realize_inf, realize_mem,
    r_pairIn (f := 3) (a := 0) (b := 20) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := 20) (a := 4) (b := 5) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  simp [vc, vSF]

/-- Steps 2–3 of Ulam's proof: find a row `α* ∈ lam` whose stationary cells occur on an unbounded set `I* ⊆ μ`. -/
private lemma ulam_find_unbounded_row [Nonempty M]
    {w lam μ Scof Finj : M} (hw : IsOmegaZ w)
    (hlam : IsCardZ lam) (hinf : SubZ w lam) (hμ : IsHartogsZ μ lam)
    (hμ_lim : ∀ β s : M, MemZ β μ → IsSuccZ s β → MemZ s μ) (hcf : HasCfGtZ μ lam)
    (hScofSpec : ∀ β : M, MemZ β Scof ↔ MemZ β μ ∧ IsCofOmegaZ β)
    (hFinj_tot : ∀ β : M, MemZ β μ → ∃ f : M, PairInZ Finj β f)
    (hFinj_inj : ∀ β f : M, MemZ β μ → PairInZ Finj β f → IsInjZ f β lam) :
    ∃ αstar Istar : M,
      MemZ αstar lam ∧
      (∀ ξ : M, MemZ ξ Istar → MemZ ξ μ ∧ CellStat Scof Finj μ αstar ξ) ∧
      (∀ γ : M, MemZ γ μ → ∃ ξ : M, MemZ ξ Istar ∧ MemZ γ ξ) := by
  let vSF : ℕ → M := Function.update (Function.update (fun _ => μ) 2 Scof) 3 Finj
  -- Step 2: For every `ξ ∈ μ`, there exists `α ∈ lam` such that `A(α, ξ)` is stationary in `μ`!
  obtain ⟨Pμ, hPμ⟩ := ax_powerset hM μ
  have hex_stat_α : ∀ ξ : M, MemZ ξ μ →
      ∃ α : M, MemZ α lam ∧ ∀ A : M, (∀ β : M, MemZ β A ↔ InUlam Scof Finj α ξ β) → IsStationaryZ A μ := by
    intro ξ hξμ
    by_contra hnone
    -- For every `α ∈ lam`, there is a club `E ∈ Pμ` disjoint from `A(α, ξ)`!
    let disjClubF : SFormula :=
      isClubF 1 4 ⊓ all 22 (mem 22 1 ⟹ ∼(ulamMemF 22 0 5))
    have hSafeDC : Safe disjClubF :=
      safe_inf (safe_isClubF (Or.inl (by omega)) (Or.inl (by omega)))
        (safe_all (safe_imp (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))
          (safe_not (safe_ulamMemF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))))
    let vdc : ℕ → M := Function.update (Function.update vSF 4 μ) 5 ξ
    have hdc : ∀ α E : M, Formula.Realize disjClubF (Function.update (Function.update vdc 0 α) 1 E) ↔
        IsClubZ E μ ∧ ∀ β : M, MemZ β E → ¬ InUlam Scof Finj α ξ β := fun α E => by
      simp only [disjClubF, ulamMemF, InUlam, Formula.realize_inf, realize_all, Formula.realize_imp,
        Formula.realize_not, realize_ex, realize_mem,
        r_isClubF (E := 1) (μ := 4) _ (Or.inl (by omega)) (Or.inl (by omega)),
        r_pairIn (f := 3) (a := 22) (b := 20) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_pairIn (f := 20) (a := 5) (b := 0) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
      simp only [vdc, vSF, Function.update_self,
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 1),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 22),
        Function.update_of_ne (by omega : (1 : ℕ) ≠ 22),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 0),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 1),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 3),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 4),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 5),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 22),
        Function.update_of_ne (by omega : (3 : ℕ) ≠ 0),
        Function.update_of_ne (by omega : (3 : ℕ) ≠ 1),
        Function.update_of_ne (by omega : (3 : ℕ) ≠ 4),
        Function.update_of_ne (by omega : (3 : ℕ) ≠ 5),
        Function.update_of_ne (by omega : (3 : ℕ) ≠ 20),
        Function.update_of_ne (by omega : (3 : ℕ) ≠ 22),
        Function.update_of_ne (by omega : (4 : ℕ) ≠ 0),
        Function.update_of_ne (by omega : (4 : ℕ) ≠ 1),
        Function.update_of_ne (by omega : (4 : ℕ) ≠ 5),
        Function.update_of_ne (by omega : (5 : ℕ) ≠ 0),
        Function.update_of_ne (by omega : (5 : ℕ) ≠ 1),
        Function.update_of_ne (by omega : (5 : ℕ) ≠ 20),
        Function.update_of_ne (by omega : (5 : ℕ) ≠ 22),
        Function.update_of_ne (by omega : (22 : ℕ) ≠ 20), and_assoc]
    obtain ⟨Fclub, hFc_fun, hFc_spec⟩ := ax_choice_fun hM disjClubF hSafeDC lam Pμ vdc fun α hαl => by
      obtain ⟨A, hA⟩ := ulam_hex_cell hM Scof Finj α ξ
      have hnot : ¬ IsStationaryZ A μ := fun hs => hnone ⟨α, hαl, fun A' hA' => by
        rw [ax_ext hM A' A (fun β => by rw [hA' β, hA β])]; exact hs⟩
      have hAsub : SubZ A μ := fun β hβ => ((hScofSpec β).mp ((hA β).mp hβ).1).1
      have hnoClub : ¬ ∀ E : M, IsClubZ E μ → ∃ β : M, MemZ β A ∧ MemZ β E := fun h => hnot ⟨hAsub, h⟩
      push Not at hnoClub
      obtain ⟨E, hEclub, hEdisj⟩ := hnoClub
      exact ⟨E, (hPμ E).mpr hEclub.1, (hdc α E).mpr ⟨hEclub, fun β hβE hu => hEdisj β ((hA β).mpr hu) hβE⟩⟩
    obtain ⟨D, hDclub, hDspec⟩ := inter_lambda_clubs_isClub hM hw hinf hμ.1 hμ_lim hcf
      (fun α hαl => by obtain ⟨E, _, hFE⟩ := hFc_fun.1 α hαl; exact ⟨E, hFE⟩)
      hFc_fun.2 (fun α E hαl hFE => ((hdc α E).mp (hFc_spec α E hαl hFE).2).1)
    obtain ⟨β, hβμ, hβcof, hξβ, hβD⟩ := cofOmega_tail_stationary hM hw hinf hμ.1 hcf hξμ hDclub
    obtain ⟨f, hFβf⟩ := hFinj_tot β hβμ
    have hfinj : IsInjZ f β lam := hFinj_inj β f hβμ hFβf
    obtain ⟨α, hαl, hfξα⟩ := hfinj.1.1 ξ hξβ
    obtain ⟨E, _, hFE⟩ := hFc_fun.1 α hαl
    have hβE : MemZ β E := ((hDspec β).mp hβD).2 α E hαl hFE
    exact ((hdc α E).mp (hFc_spec α E hαl hFE).2).2 β hβE ⟨(hScofSpec β).mpr ⟨hβμ, hβcof⟩, hξβ, f, hFβf, hfξα⟩
  -- Step 3: Define `α(ξ) = min {α ∈ lam | A(α, ξ) is stationary in μ}` and find `α* ∈ lam` with `I_{α*}` unbounded!
  let vma : ℕ → M := Function.update (Function.update vSF 4 μ) 5 lam
  have hcs_real : ∀ (w' : ℕ → M) {α ξ : ℕ},
      α < 20 → ξ < 20 → α ≠ 2 → α ≠ 3 → α ≠ 4 → ξ ≠ 2 → ξ ≠ 3 → ξ ≠ 4 →
      w' 2 = Scof → w' 3 = Finj → w' 4 = μ →
      (Formula.Realize (cellStatF α ξ) w' ↔ CellStat Scof Finj μ (w' α) (w' ξ)) := by
    intro w' α ξ hα hξ ha2 ha3 ha4 hx2 hx3 hx4 hw2 hw3 hw4
    simp only [cellStatF, isUlamCellF, ulamMemF, CellStat, InUlam, realize_ex, realize_all,
      Formula.realize_inf, Formula.realize_iff, realize_mem,
      r_isStationaryF (A := 25) (μ := 4) _ (Or.inl (by omega)) (Or.inl (by omega)),
      r_pairIn (f := 3) (a := 21) (b := 20) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_pairIn (f := 20) (a := ξ) (b := α) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
    simp only [Function.update_self,
      Function.update_of_ne (by omega : α ≠ 20),
      Function.update_of_ne (by omega : α ≠ 21),
      Function.update_of_ne (by omega : α ≠ 25),
      Function.update_of_ne (by omega : ξ ≠ 20),
      Function.update_of_ne (by omega : ξ ≠ 21),
      Function.update_of_ne (by omega : ξ ≠ 25),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 21),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 25),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 21),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 25),
      Function.update_of_ne (by omega : (4 : ℕ) ≠ 25),
      Function.update_of_ne (by omega : (21 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (25 : ℕ) ≠ 21),
      hw2, hw3, hw4, and_assoc]
  have hcs_real26 : ∀ (w' : ℕ → M) {ξ : ℕ},
      ξ < 20 → ξ ≠ 2 → ξ ≠ 3 → ξ ≠ 4 →
      w' 2 = Scof → w' 3 = Finj → w' 4 = μ →
      (Formula.Realize (cellStatF 26 ξ) w' ↔ CellStat Scof Finj μ (w' 26) (w' ξ)) := by
    intro w' ξ hξ hx2 hx3 hx4 hw2 hw3 hw4
    simp only [cellStatF, isUlamCellF, ulamMemF, CellStat, InUlam, realize_ex, realize_all,
      Formula.realize_inf, Formula.realize_iff, realize_mem,
      r_isStationaryF (A := 25) (μ := 4) _ (Or.inl (by omega)) (Or.inl (by omega)),
      r_pairIn (f := 3) (a := 21) (b := 20) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_pairIn (f := 20) (a := ξ) (b := 26) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
    simp only [Function.update_self,
      Function.update_of_ne (by omega : (26 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (26 : ℕ) ≠ 21),
      Function.update_of_ne (by omega : (26 : ℕ) ≠ 25),
      Function.update_of_ne (by omega : ξ ≠ 20),
      Function.update_of_ne (by omega : ξ ≠ 21),
      Function.update_of_ne (by omega : ξ ≠ 25),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 21),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 25),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 21),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 25),
      Function.update_of_ne (by omega : (4 : ℕ) ≠ 25),
      Function.update_of_ne (by omega : (21 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (25 : ℕ) ≠ 21),
      hw2, hw3, hw4, and_assoc]
  have hma_iff : ∀ ξ α : M, Formula.Realize (isMinAlphaF 0 1) (Function.update (Function.update vma 0 ξ) 1 α) ↔
      IsMinAlpha Scof Finj lam μ ξ α := fun ξ α => by
    simp only [isMinAlphaF, IsMinAlpha, Formula.realize_inf, realize_all, Formula.realize_imp,
      Formula.realize_not, realize_mem]
    rw [hcs_real _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by simp [vma, vSF]) (by simp [vma, vSF]) (by simp [vma, vSF])]
    simp only [vma, vSF, Function.update_self,
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 1),
      Function.update_of_ne (by omega : (1 : ℕ) ≠ 26),
      Function.update_of_ne (by omega : (5 : ℕ) ≠ 0),
      Function.update_of_ne (by omega : (5 : ℕ) ≠ 1),
      Function.update_of_ne (by omega : (5 : ℕ) ≠ 26), and_assoc]
    refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun α' => ?_
    rw [hcs_real26 _ (by omega) (by omega) (by omega) (by omega)
      (by simp) (by simp) (by simp)]
    simp only [Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 26),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 1)]
    exact ⟨fun h h1 h2 => h ⟨h1, h2⟩, fun h ⟨h1, h2⟩ => h h1 h2⟩
  have hex_min_α : ∀ ξ : M, MemZ ξ μ → ∃ α : M, IsMinAlpha Scof Finj lam μ ξ α := by
    intro ξ hξμ
    obtain ⟨α₀, hα₀l, hα₀s⟩ := hex_stat_α ξ hξμ
    obtain ⟨A₀, hA₀⟩ := ulam_hex_cell hM Scof Finj α₀ ξ
    let vξ : ℕ → M := Function.update vma 1 ξ
    obtain ⟨B, hB⟩ := ax_sep hM (cellStatF 0 1) 0 (by omega)
      (safe_cellStatF (Or.inl (by omega)) (Or.inl (by omega))) lam vξ
    have hBspec : ∀ α : M, MemZ α B ↔ MemZ α lam ∧ CellStat Scof Finj μ α ξ := fun α => by
      rw [hB α, hcs_real _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by simp [vξ, vma, vSF]) (by simp [vξ, vma, vSF]) (by simp [vξ, vma, vSF])]
      simp [vξ]
    obtain ⟨α, hαB, hαmin⟩ := ord_min_set hM B (fun a ha => ord_mem hlam.1 ((hBspec a).mp ha).1)
      ⟨α₀, (hBspec α₀).mpr ⟨hα₀l, A₀, hA₀, hα₀s A₀ hA₀⟩⟩
    obtain ⟨hαl, hcs⟩ := (hBspec α).mp hαB
    exact ⟨α, hαl, hcs, fun α' hα'l hcs' => hαmin α' ((hBspec α').mpr ⟨hα'l, hcs'⟩)⟩
  -- Prove there exists `α* ∈ lam` such that `I* = {ξ ∈ μ | IsMinAlpha ξ α*}` is unbounded in `μ`!
  have hex_unb : ∃ αstar : M, MemZ αstar lam ∧
      ∀ γ : M, MemZ γ μ → ∃ ξ : M, MemZ ξ μ ∧ MemZ γ ξ ∧ IsMinAlpha Scof Finj lam μ ξ αstar := by
    by_contra hbdd
    let bndF2 : SFormula := all 27 (mem 27 1 ⇔ ex 6 (mem 6 4 ⊓ isMinAlphaF 6 0 ⊓ mem 27 6))
    have hSafeBnd : Safe bndF2 :=
      safe_all (safe_iff (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))
        (safe_ex (safe_inf (safe_inf (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))
          (safe_isMinAlphaF (Or.inl (by omega)) (Or.inl (by omega))))
          (safe_mem (Or.inl (by omega)) (Or.inl (by omega))))))
    have hbnd_iff : ∀ α u : M, Formula.Realize bndF2 (Function.update (Function.update vma 0 α) 1 u) ↔
        ∀ z : M, MemZ z u ↔ ∃ ξ : M, MemZ ξ μ ∧ IsMinAlpha Scof Finj lam μ ξ α ∧ MemZ z ξ := fun α u => by
      simp only [bndF2, realize_all, realize_ex, Formula.realize_iff, Formula.realize_inf, realize_mem]
      refine forall_congr' fun z => iff_congr ?_ (exists_congr fun ξ => ?_)
      · simp [Function.update_self]
      · have hma6 : Formula.Realize (isMinAlphaF 6 0)
            (Function.update (Function.update (Function.update (Function.update vma 0 α) 1 u) 27 z) 6 ξ) ↔
            IsMinAlpha Scof Finj lam μ ξ α := by
          simp only [isMinAlphaF, IsMinAlpha, Formula.realize_inf, realize_all, Formula.realize_imp,
            Formula.realize_not, realize_mem]
          rw [hcs_real _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by simp [vma, vSF]) (by simp [vma, vSF]) (by simp [vma, vSF])]
          simp only [vma, vSF, Function.update_self,
            Function.update_of_ne (by omega : (0 : ℕ) ≠ 1),
            Function.update_of_ne (by omega : (0 : ℕ) ≠ 6),
            Function.update_of_ne (by omega : (0 : ℕ) ≠ 26),
            Function.update_of_ne (by omega : (0 : ℕ) ≠ 27),
            Function.update_of_ne (by omega : (5 : ℕ) ≠ 0),
            Function.update_of_ne (by omega : (5 : ℕ) ≠ 1),
            Function.update_of_ne (by omega : (5 : ℕ) ≠ 6),
            Function.update_of_ne (by omega : (5 : ℕ) ≠ 26),
            Function.update_of_ne (by omega : (5 : ℕ) ≠ 27), and_assoc]
          refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun α' => ?_
          rw [hcs_real26 _ (by omega) (by omega) (by omega) (by omega)
            (by simp) (by simp) (by simp)]
          simp only [Function.update_self, Function.update_of_ne (by omega : (6 : ℕ) ≠ 26)]
          exact ⟨fun h h1 h2 => h ⟨h1, h2⟩, fun h ⟨h1, h2⟩ => h h1 h2⟩
        rw [hma6]
        simp [vma, vSF, and_assoc]
    obtain ⟨g, _, hg⟩ := ax_graph hM bndF2 hSafeBnd lam vma fun α _ => by
      let vα : ℕ → M := Function.update vma 1 α
      obtain ⟨Iα, hIα⟩ := ax_sep hM (isMinAlphaF 0 1) 0 (by omega)
        (safe_isMinAlphaF (Or.inl (by omega)) (Or.inl (by omega))) μ vα
      have hIαspec : ∀ ξ : M, MemZ ξ Iα ↔ MemZ ξ μ ∧ IsMinAlpha Scof Finj lam μ ξ α := fun ξ => by
        rw [hIα ξ]
        have h1 : Function.update vα 0 ξ = Function.update (Function.update vma 0 ξ) 1 α := by
          ext n; by_cases h0 : n = 0 <;> by_cases h1 : n = 1 <;> simp [vα, h0, h1]
        rw [h1, hma_iff]
      obtain ⟨u, hu⟩ := ax_union hM Iα
      have huspec : ∀ z : M, MemZ z u ↔ ∃ ξ : M, MemZ ξ μ ∧ IsMinAlpha Scof Finj lam μ ξ α ∧ MemZ z ξ := fun z => by
        rw [hu z]
        exact ⟨fun ⟨ξ, hξI, hzξ⟩ => ⟨ξ, ((hIαspec ξ).mp hξI).1, ((hIαspec ξ).mp hξI).2, hzξ⟩,
          fun ⟨ξ, hξμ, hma, hzξ⟩ => ⟨ξ, (hIαspec ξ).mpr ⟨hξμ, hma⟩, hzξ⟩⟩
      exact ⟨u, (hbnd_iff α u).mpr huspec, fun u' hu' => ax_ext hM u' u fun z => by
        rw [(hbnd_iff α u').mp hu' z, huspec z]⟩
    have hg_fun : IsFunZ g lam μ := by
      refine ⟨fun α hαl => ?_, fun α u1 u2 _ p1 p2 => ax_ext hM u1 u2 fun z => by
        rw [(hbnd_iff α u1).mp ((hg α u1).mp p1).2 z, (hbnd_iff α u2).mp ((hg α u2).mp p2).2 z]⟩
      have hnot_unb : ¬ ∀ γ : M, MemZ γ μ → ∃ ξ : M, MemZ ξ μ ∧ MemZ γ ξ ∧ IsMinAlpha Scof Finj lam μ ξ α :=
        fun h => hbdd ⟨α, hαl, h⟩
      push Not at hnot_unb
      obtain ⟨γ, hγμ, hγbnd⟩ := hnot_unb
      let vα : ℕ → M := Function.update vma 1 α
      obtain ⟨Iα, hIα⟩ := ax_sep hM (isMinAlphaF 0 1) 0 (by omega)
        (safe_isMinAlphaF (Or.inl (by omega)) (Or.inl (by omega))) μ vα
      have hIαspec : ∀ ξ : M, MemZ ξ Iα ↔ MemZ ξ μ ∧ IsMinAlpha Scof Finj lam μ ξ α := fun ξ => by
        rw [hIα ξ]
        have h1 : Function.update vα 0 ξ = Function.update (Function.update vma 0 ξ) 1 α := by
          ext n; by_cases h0 : n = 0 <;> by_cases h1 : n = 1 <;> simp [vα, h0, h1]
        rw [h1, hma_iff]
      obtain ⟨u, hu⟩ := ax_union hM Iα
      have hu_ord : IsOrdZ u := ord_union (fun ξ hξ => ord_mem hμ.1 ((hIαspec ξ).mp hξ).1) hu
      have hu_sub_γ : SubZ u γ := fun z hz => by
        obtain ⟨ξ, hξI, hzξ⟩ := (hu z).mp hz
        obtain ⟨hξμ, hma⟩ := (hIαspec ξ).mp hξI
        rcases ord_trichotomy hM (ord_mem hμ.1 hγμ) (ord_mem hμ.1 hξμ) with hlt | heq | hgt
        · exact absurd hma (hγbnd ξ hξμ hlt)
        · exact heq ▸ hzξ
        · exact (ord_mem hμ.1 hγμ).1 ξ hgt z hzξ
      have huμ : MemZ u μ := by
        rcases (ord_sub_iff hM hu_ord (ord_mem hμ.1 hγμ)).mp hu_sub_γ with rfl | hlt
        · exact hγμ
        · exact hμ.1.1 γ hγμ u hlt
      exact ⟨u, huμ, (hg α u).mpr ⟨hαl, (hbnd_iff α u).mpr fun z => by
        rw [hu z]
        exact ⟨fun ⟨ξ, hξI, hzξ⟩ => ⟨ξ, ((hIαspec ξ).mp hξI).1, ((hIαspec ξ).mp hξI).2, hzξ⟩,
          fun ⟨ξ, hξμ, hma, hzξ⟩ => ⟨ξ, (hIαspec ξ).mpr ⟨hξμ, hma⟩, hzξ⟩⟩⟩⟩
    obtain ⟨δ, hδμ, hδb⟩ := hcf g hg_fun
    obtain ⟨δs, hδs⟩ := exists_succ hM δ
    have hδsμ : MemZ δs μ := hμ_lim δ δs hδμ hδs
    obtain ⟨α, hma⟩ := hex_min_α δs hδsμ
    obtain ⟨u, _, hgau⟩ := hg_fun.1 α hma.1
    have huδ : MemZ u δ := hδb α u hma.1 hgau
    have hδu : MemZ δ u := ((hbnd_iff α u).mp ((hg α u).mp hgau).2 δ).mpr
      ⟨δs, hδsμ, hma, (hδs δ).mpr (Or.inr rfl)⟩
    exact mem_asymm hM huδ hδu
  obtain ⟨αstar, hαstar_l, hαstar_unb⟩ := hex_unb
  let vαs : ℕ → M := Function.update vma 1 αstar
  obtain ⟨Istar, hIstar⟩ := ax_sep hM (isMinAlphaF 0 1) 0 (by omega)
    (safe_isMinAlphaF (Or.inl (by omega)) (Or.inl (by omega))) μ vαs
  have hIstarSpec : ∀ ξ : M, MemZ ξ Istar ↔ MemZ ξ μ ∧ IsMinAlpha Scof Finj lam μ ξ αstar := fun ξ => by
    rw [hIstar ξ]
    have h1 : Function.update vαs 0 ξ = Function.update (Function.update vma 0 ξ) 1 αstar := by
      ext n; by_cases h0 : n = 0 <;> by_cases h1 : n = 1 <;> simp [vαs, h0, h1]
    rw [h1, hma_iff]
  exact ⟨αstar, Istar, hαstar_l,
    fun ξ hξI => ⟨((hIstarSpec ξ).mp hξI).1, ((hIstarSpec ξ).mp hξI).2.2.1⟩,
    fun γ hγμ => by
      obtain ⟨ξ, hξμ, hγξ, hma⟩ := hαstar_unb γ hγμ
      exact ⟨ξ, (hIstarSpec ξ).mpr ⟨hξμ, hma⟩, hγξ⟩⟩

/-- Main theorem of Part 5: Ulam's Stationary Splitting Theorem on Hartogs successors in `ZFC`. -/
private lemma ulam_main [Nonempty M]
    (w lam κ : M) (hw : IsOmegaZ w)
    (hlam : IsCardZ lam) (hinf : SubZ w lam)
    (hκ_ord : IsOrdZ κ) (hκ_ne : ∃ z : M, MemZ z κ) (hκ_le : SubZ κ lam) :
    ∃ μ S : M, IsHartogsZ μ lam ∧ HasCfGtZ μ lam ∧ IsStatPartitionZ S κ μ := by
  obtain ⟨μ, hμ⟩ := exists_hartogs hM lam
  have ⟨hlam_lt_μ, hμ_lim⟩ := hartogs_limit_and_gt hM hw hlam hinf hμ
  have hcf : HasCfGtZ μ lam := hartogs_hasCfGt hM hw hlam hinf hμ
  -- Form `Scof = {β ∈ μ | IsCofOmegaZ β}`!
  obtain ⟨Scof, hScof⟩ := ax_sep hM (isCofOmegaF 0) 0 (by omega)
    (safe_isCofOmegaF (Or.inl (by omega))) μ (fun _ => μ)
  have hScofSpec : ∀ β : M, MemZ β Scof ↔ MemZ β μ ∧ IsCofOmegaZ β := fun β => by
    rw [hScof β, r_isCofOmegaF (β := 0) _ (Or.inl (by omega))]; simp
  -- Step 1: Pick a family `Finj` of injections `f_β : β ↪ lam` for `β ∈ μ` via `ax_choice_fun`!
  obtain ⟨Pμl, hPμl⟩ := exists_cartProd hM μ lam
  obtain ⟨Uinj, hUinj⟩ := ax_powerset hM Pμl
  let injChF : SFormula := isInjection 1 0 2
  have hSafeInjCh : Safe injChF :=
    safe_isInjection (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
  let vlam : ℕ → M := Function.update (fun _ => lam) 2 lam
  have hinjCh : ∀ β f : M, Formula.Realize injChF (Function.update (Function.update vlam 0 β) 1 f) ↔
      IsInjZ f β lam := fun β f => by
    simp only [injChF, r_isInjection (f := 1) (x := 0) (y := 2) _
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]
    simp [vlam]
  obtain ⟨Finj, hFinj_fun, hFinj_spec⟩ := ax_choice_fun hM injChF hSafeInjCh μ Uinj vlam fun β hβμ => by
    obtain ⟨f, hfsub, hfinj⟩ := exists_inj_subset_prod hM (hμ.1.1 β hβμ) hPμl (hμ.2.2 β hβμ)
    exact ⟨f, (hUinj f).mpr hfsub, (hinjCh β f).mpr hfinj⟩
  let vSF : ℕ → M := Function.update (Function.update (fun _ => μ) 2 Scof) 3 Finj
  -- Row disjointness of the Ulam matrix!
  have hrow_disj : ∀ α ξ₁ ξ₂ β : M, ξ₁ ≠ ξ₂ → ¬ (InUlam Scof Finj α ξ₁ β ∧ InUlam Scof Finj α ξ₂ β) := by
    intro α ξ₁ ξ₂ β hne ⟨⟨hβS, hξ1β, f1, hF1, hf1⟩, ⟨_, hξ2β, f2, hF2, hf2⟩⟩
    have hβμ : MemZ β μ := ((hScofSpec β).mp hβS).1
    have hfeq : f1 = f2 := hFinj_fun.2 β f1 f2 hβμ hF1 hF2
    rw [hfeq] at hf1
    have hfinj : IsInjZ f2 β lam := (hinjCh β f2).mp (hFinj_spec β f2 hβμ hF2).2
    exact hne (hfinj.2 ξ₁ ξ₂ α hξ1β hξ2β hf1 hf2)
  -- Steps 2–3: Obtain unbounded stationary row `α* ∈ lam` and `I* ⊆ μ`!
  obtain ⟨αstar, Istar, _, hIstar_prop, hIstar_unb⟩ :=
    ulam_find_unbounded_row hM hw hlam hinf hμ hμ_lim hcf hScofSpec
      (fun β hβμ => by obtain ⟨f, _, hf⟩ := hFinj_fun.1 β hβμ; exact ⟨f, hf⟩)
      (fun β f hβμ hf => (hinjCh β f).mp (hFinj_spec β f hβμ hf).2)
  -- Step 4: Collapse `(I*, ∈)` to get an injection `h : κ ↪ I*`!
  obtain ⟨I2, hI2⟩ := exists_cartProd hM Istar Istar
  let memPairF : SFormula := ex 20 (ex 21 (isPair 0 20 21 ⊓ mem 20 21))
  have hSafeMP : Safe memPairF :=
    safe_ex (safe_ex (safe_inf (safe_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
      (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))))
  obtain ⟨Rin, hRin⟩ := ax_sep hM memPairF 0 (by omega) hSafeMP I2 (fun _ => μ)
  have hRinSpec : ∀ x y : M, MemZ x Istar → MemZ y Istar → (PairInZ Rin x y ↔ MemZ x y) := by
    intro x y hxI hyI
    constructor
    · rintro ⟨p, hp, hpR⟩
      have hmp := ((hRin p).mp hpR).2
      simp only [memPairF, realize_ex, Formula.realize_inf, realize_mem,
        r_isPair (z := 0) (a := 20) (b := 21) _ (by omega)
          ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩] at hmp
      simp only [Function.update_self,
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 21),
        Function.update_of_ne (by omega : (20 : ℕ) ≠ 21)] at hmp
      obtain ⟨x', y', hp', hx'y'⟩ := hmp
      obtain ⟨rfl, rfl⟩ := kpair_inj hM hp hp'
      exact hx'y'
    · intro hxy
      obtain ⟨p, hp⟩ := exists_kpair hM x y
      refine ⟨p, hp, (hRin p).mpr ⟨(hI2 p).mpr ⟨x, y, hxI, hyI, hp⟩, ?_⟩⟩
      simp only [memPairF, realize_ex, Formula.realize_inf, realize_mem,
        r_isPair (z := 0) (a := 20) (b := 21) _ (by omega)
          ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩]
      exact ⟨x, y, by simp [hp, hxy]⟩
  have hwoI : IsWO Istar Rin := by
    refine ⟨fun x hx h => mem_irrefl hM x ((hRinSpec x x hx hx).mp h),
      fun x y z hx hy hz h1 h2 => (hRinSpec x z hx hz).mpr
        ((ord_mem hμ.1 (hIstar_prop z hz).1).1 y ((hRinSpec y z hy hz).mp h2) x ((hRinSpec x y hx hy).mp h1)),
      fun x y hx hy hne => ?_,
      fun X hXsub hXne => ?_⟩
    · rcases ord_trichotomy hM (ord_mem hμ.1 (hIstar_prop x hx).1)
        (ord_mem hμ.1 (hIstar_prop y hy).1) with h | h | h
      · exact Or.inl ((hRinSpec x y hx hy).mpr h)
      · exact absurd h hne
      · exact Or.inr ((hRinSpec y x hy hx).mpr h)
    · obtain ⟨m, hmX, hmin⟩ := ord_min_set hM X (fun z hz => ord_mem hμ.1 (hIstar_prop z (hXsub z hz)).1) hXne
      exact ⟨m, hmX, fun y hyX hrm => hmin y hyX ((hRinSpec y m (hXsub y hyX) (hXsub m hmX)).mp hrm)⟩
  obtain ⟨θ, ⟨hθ_ord, e, he_inj, he_surj, _⟩, _⟩ := exists_iso_ordinal_of_wellOrder hM hwoI
  -- Show `SubZ lam θ` (hence `SubZ κ θ`) because `Istar` is unbounded in `μ` and `HasCfGtZ μ lam`!
  have hlam_sub_θ : SubZ lam θ := by
    rcases ord_trichotomy hM hlam.1 hθ_ord with hlt | heq | hgt
    · exact hθ_ord.1 lam hlt
    · rw [heq]; exact fun _ hx => hx
    · exfalso
      obtain ⟨ξ₀, hξ₀I, _⟩ := hIstar_unb lam hlam_lt_μ
      have hξ₀μ : MemZ ξ₀ μ := (hIstar_prop ξ₀ hξ₀I).1
      let invExtF : SFormula :=
        (mem 0 2 ⊓ mem 1 3 ⊓ pairIn 4 1 0) ⊔ (∼(mem 0 2) ⊓ eq 1 5)
      have hSafeIE : Safe invExtF :=
        safe_sup
          (safe_inf (safe_inf (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))
            (safe_mem (Or.inl (by omega)) (Or.inl (by omega))))
            (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
          (safe_inf (safe_not (safe_mem (Or.inl (by omega)) (Or.inl (by omega))))
            (safe_eq (Or.inl (by omega)) (Or.inl (by omega))))
      let vie : ℕ → M := Function.update (Function.update (Function.update (Function.update (fun _ => lam) 2 θ) 3 Istar) 4 e) 5 ξ₀
      have hie : ∀ α x : M, Formula.Realize invExtF (Function.update (Function.update vie 0 α) 1 x) ↔
          (MemZ α θ ∧ MemZ x Istar ∧ PairInZ e x α) ∨ (¬ MemZ α θ ∧ x = ξ₀) := fun α x => by
        simp only [invExtF, Formula.realize_sup, Formula.realize_inf, Formula.realize_not,
          realize_mem, realize_eq,
          r_pairIn (f := 4) (a := 1) (b := 0) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
        simp [vie, and_assoc]
      obtain ⟨g, _, hg⟩ := ax_graph hM invExtF hSafeIE lam vie fun α _ => by
        by_cases hαθ : MemZ α θ
        · obtain ⟨x, hxI, hxα⟩ := he_surj α hαθ
          refine ⟨x, (hie α x).mpr (Or.inl ⟨hαθ, hxI, hxα⟩), fun x' hx' => ?_⟩
          rcases (hie α x').mp hx' with ⟨_, hx'I, hx'α⟩ | ⟨hnot, _⟩
          · exact he_inj.2 x' x α hx'I hxI hx'α hxα
          · exact absurd hαθ hnot
        · refine ⟨ξ₀, (hie α ξ₀).mpr (Or.inr ⟨hαθ, rfl⟩), fun x' hx' => ?_⟩
          rcases (hie α x').mp hx' with ⟨hαθ', _⟩ | ⟨_, rfl⟩
          · exact absurd hαθ' hαθ
          · rfl
      have hg_fun : IsFunZ g lam μ := by
        refine ⟨fun α hαl => ?_, fun α x1 x2 _ p1 p2 => ?_⟩
        · by_cases hαθ : MemZ α θ
          · obtain ⟨x, hxI, hxα⟩ := he_surj α hαθ
            exact ⟨x, (hIstar_prop x hxI).1, (hg α x).mpr ⟨hαl, (hie α x).mpr (Or.inl ⟨hαθ, hxI, hxα⟩)⟩⟩
          · exact ⟨ξ₀, hξ₀μ, (hg α ξ₀).mpr ⟨hαl, (hie α ξ₀).mpr (Or.inr ⟨hαθ, rfl⟩)⟩⟩
        · rcases (hie α x1).mp ((hg α x1).mp p1).2 with ⟨h1, hx1, he1⟩ | ⟨h1, rfl⟩
          · rcases (hie α x2).mp ((hg α x2).mp p2).2 with ⟨_, hx2, he2⟩ | ⟨h2, _⟩
            · exact he_inj.2 x1 x2 α hx1 hx2 he1 he2
            · exact absurd h1 h2
          · rcases (hie α x2).mp ((hg α x2).mp p2).2 with ⟨h2, _⟩ | ⟨_, rfl⟩
            · exact absurd h2 h1
            · rfl
      obtain ⟨δ, hδμ, hδb⟩ := hcf g hg_fun
      obtain ⟨ξ, hξI, hδξ⟩ := hIstar_unb δ hδμ
      obtain ⟨α, hαθ, heξα⟩ := he_inj.1.1 ξ hξI
      have hαl : MemZ α lam := hlam.1.1 θ hgt α hαθ
      have hξδ : MemZ ξ δ := hδb α ξ hαl ((hg α ξ).mpr ⟨hαl, (hie α ξ).mpr (Or.inl ⟨hαθ, hξI, heξα⟩)⟩)
      exact mem_asymm hM hδξ hξδ
  have hκ_sub_θ : SubZ κ θ := fun γ hγ => hlam_sub_θ γ (hκ_le γ hγ)
  -- Build injection `h = e⁻¹ ↾ κ : κ ↪ Istar`!
  let invκF : SFormula := mem 1 2 ⊓ pairIn 3 1 0
  have hSafeIK : Safe invκF :=
    safe_inf (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))
      (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
  let vIe : ℕ → M := Function.update (Function.update (fun _ => κ) 2 Istar) 3 e
  have hik : ∀ γ ξ : M, Formula.Realize invκF (Function.update (Function.update vIe 0 γ) 1 ξ) ↔
      MemZ ξ Istar ∧ PairInZ e ξ γ := fun γ ξ => by
    simp only [invκF, Formula.realize_inf, realize_mem,
      r_pairIn (f := 3) (a := 1) (b := 0) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
    simp [vIe]
  obtain ⟨h, _, hh⟩ := ax_graph hM invκF hSafeIK κ vIe fun γ hγκ => by
    obtain ⟨ξ, hξI, heξγ⟩ := he_surj γ (hκ_sub_θ γ hγκ)
    refine ⟨ξ, (hik γ ξ).mpr ⟨hξI, heξγ⟩, fun ξ' hξ' => ?_⟩
    obtain ⟨hξ'I, heξ'γ⟩ := (hik γ ξ').mp hξ'
    exact he_inj.2 ξ' ξ γ hξ'I hξI heξ'γ heξγ
  have hh_inj : IsInjZ h κ Istar := by
    refine ⟨⟨fun γ hγκ => ?_, fun γ ξ1 ξ2 _ p1 p2 => ?_⟩, fun γ1 γ2 ξ _ _ p1 p2 => ?_⟩
    · obtain ⟨ξ, hξI, heξγ⟩ := he_surj γ (hκ_sub_θ γ hγκ)
      exact ⟨ξ, hξI, (hh γ ξ).mpr ⟨hγκ, (hik γ ξ).mpr ⟨hξI, heξγ⟩⟩⟩
    · obtain ⟨h1, he1⟩ := (hik γ ξ1).mp ((hh γ ξ1).mp p1).2
      obtain ⟨h2, he2⟩ := (hik γ ξ2).mp ((hh γ ξ2).mp p2).2
      exact he_inj.2 ξ1 ξ2 γ h1 h2 he1 he2
    · obtain ⟨h1, he1⟩ := (hik γ1 ξ).mp ((hh γ1 ξ).mp p1).2
      obtain ⟨_, he2⟩ := (hik γ2 ξ).mp ((hh γ2 ξ).mp p2).2
      exact he_inj.1.2 ξ γ1 γ2 h1 he1 he2
  -- Step 5: Form `Rem = {β ∈ Scof | ∀ γ ∈ κ, ∀ ξ, PairInZ h γ ξ → ¬ InUlam Scof Finj αstar ξ β}`
  -- and define `S` on `κ`: `S(0) = A(αstar, h(0)) ∪ Rem`, `S(γ) = A(αstar, h(γ))` for `γ ≠ 0`!
  let hitAnyF : SFormula := ex 22 (ex 23 (mem 22 4 ⊓ pairIn 5 22 23 ⊓ ulamMemF 0 6 23))
  have hSafeHitAny : Safe hitAnyF :=
    safe_ex (safe_ex (safe_inf (safe_inf (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))
      (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (safe_ulamMemF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
  let vrem : ℕ → M := Function.update (Function.update (Function.update vSF 4 κ) 5 h) 6 αstar
  obtain ⟨Rem, hRem⟩ := ax_sep hM (∼hitAnyF) 0 (by omega) (safe_not hSafeHitAny) Scof vrem
  have hRemSpec : ∀ β : M, MemZ β Rem ↔
      MemZ β Scof ∧ ¬ ∃ γ ξ : M, MemZ γ κ ∧ PairInZ h γ ξ ∧ InUlam Scof Finj αstar ξ β := fun β => by
    rw [hRem β]
    simp only [hitAnyF, ulamMemF, InUlam, Formula.realize_not, realize_ex, Formula.realize_inf,
      realize_mem,
      r_pairIn (f := 5) (a := 22) (b := 23) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_pairIn (f := 3) (a := 0) (b := 20) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_pairIn (f := 20) (a := 23) (b := 6) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
    simp only [vrem, vSF, Function.update_self,
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 22),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 23),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 0),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 3),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 4),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 5),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 6),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 22),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 23),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 0),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 4),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 5),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 6),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 22),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 23),
      Function.update_of_ne (by omega : (4 : ℕ) ≠ 0),
      Function.update_of_ne (by omega : (4 : ℕ) ≠ 5),
      Function.update_of_ne (by omega : (4 : ℕ) ≠ 6),
      Function.update_of_ne (by omega : (4 : ℕ) ≠ 22),
      Function.update_of_ne (by omega : (4 : ℕ) ≠ 23),
      Function.update_of_ne (by omega : (5 : ℕ) ≠ 0),
      Function.update_of_ne (by omega : (5 : ℕ) ≠ 6),
      Function.update_of_ne (by omega : (5 : ℕ) ≠ 22),
      Function.update_of_ne (by omega : (5 : ℕ) ≠ 23),
      Function.update_of_ne (by omega : (6 : ℕ) ≠ 0),
      Function.update_of_ne (by omega : (6 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (6 : ℕ) ≠ 22),
      Function.update_of_ne (by omega : (6 : ℕ) ≠ 23),
      Function.update_of_ne (by omega : (22 : ℕ) ≠ 23),
      Function.update_of_ne (by omega : (23 : ℕ) ≠ 20), and_assoc]
  obtain ⟨e0, he0, _⟩ := hw.1.1
  have he0κ : MemZ e0 κ := emp_mem_of_ord_ne hM hκ_ord he0 hκ_ne
  -- Build `S` by `ax_graph` on `κ`!
  let partF : SFormula :=
    all 21 (mem 21 1 ⇔
      (ex 22 (pairIn 5 0 22 ⊓ ulamMemF 21 6 22) ⊔ (eq 0 7 ⊓ mem 21 8)))
  have hSafePart : Safe partF :=
    safe_all (safe_iff (safe_mem (Or.inl (by omega)) (Or.inl (by omega)))
      (safe_sup
        (safe_ex (safe_inf (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
          (safe_ulamMemF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (safe_inf (safe_eq (Or.inl (by omega)) (Or.inl (by omega)))
          (safe_mem (Or.inl (by omega)) (Or.inl (by omega))))))
  let vpart : ℕ → M := Function.update (Function.update vrem 7 e0) 8 Rem
  have hpart : ∀ γ A : M, Formula.Realize partF (Function.update (Function.update vpart 0 γ) 1 A) ↔
      ∀ β : M, MemZ β A ↔ (∃ ξ : M, PairInZ h γ ξ ∧ InUlam Scof Finj αstar ξ β) ∨ (γ = e0 ∧ MemZ β Rem) := fun γ A => by
    simp only [partF, ulamMemF, InUlam, realize_all, realize_ex, Formula.realize_iff,
      Formula.realize_sup, Formula.realize_inf, realize_mem, realize_eq,
      r_pairIn (f := 5) (a := 0) (b := 22) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_pairIn (f := 3) (a := 21) (b := 20) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_pairIn (f := 20) (a := 22) (b := 6) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
    simp only [vpart, vrem, vSF, Function.update_self,
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 1),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 21),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 22),
      Function.update_of_ne (by omega : (1 : ℕ) ≠ 21),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 0),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 1),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 3),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 4),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 5),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 6),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 7),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 8),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 21),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 22),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 0),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 1),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 4),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 5),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 6),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 7),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 8),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 21),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 22),
      Function.update_of_ne (by omega : (5 : ℕ) ≠ 0),
      Function.update_of_ne (by omega : (5 : ℕ) ≠ 1),
      Function.update_of_ne (by omega : (5 : ℕ) ≠ 6),
      Function.update_of_ne (by omega : (5 : ℕ) ≠ 7),
      Function.update_of_ne (by omega : (5 : ℕ) ≠ 8),
      Function.update_of_ne (by omega : (5 : ℕ) ≠ 21),
      Function.update_of_ne (by omega : (5 : ℕ) ≠ 22),
      Function.update_of_ne (by omega : (6 : ℕ) ≠ 0),
      Function.update_of_ne (by omega : (6 : ℕ) ≠ 1),
      Function.update_of_ne (by omega : (6 : ℕ) ≠ 7),
      Function.update_of_ne (by omega : (6 : ℕ) ≠ 8),
      Function.update_of_ne (by omega : (6 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (6 : ℕ) ≠ 21),
      Function.update_of_ne (by omega : (6 : ℕ) ≠ 22),
      Function.update_of_ne (by omega : (7 : ℕ) ≠ 0),
      Function.update_of_ne (by omega : (7 : ℕ) ≠ 1),
      Function.update_of_ne (by omega : (7 : ℕ) ≠ 8),
      Function.update_of_ne (by omega : (7 : ℕ) ≠ 21),
      Function.update_of_ne (by omega : (8 : ℕ) ≠ 0),
      Function.update_of_ne (by omega : (8 : ℕ) ≠ 1),
      Function.update_of_ne (by omega : (8 : ℕ) ≠ 21),
      Function.update_of_ne (by omega : (21 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (21 : ℕ) ≠ 22),
      Function.update_of_ne (by omega : (22 : ℕ) ≠ 20), and_assoc]
  obtain ⟨S, _, hS⟩ := ax_graph hM partF hSafePart κ vpart fun γ hγκ => by
    obtain ⟨ξ, _, hhγξ⟩ := hh_inj.1.1 γ hγκ
    obtain ⟨T, hT⟩ := ulam_hex_cell hM Scof Finj αstar ξ
    by_cases hγ0 : γ = e0
    · obtain ⟨A, hA⟩ := exists_bunion hM T Rem
      have hAspec : ∀ β : M, MemZ β A ↔
          (∃ ξ' : M, PairInZ h γ ξ' ∧ InUlam Scof Finj αstar ξ' β) ∨ (γ = e0 ∧ MemZ β Rem) := fun β => by
        rw [hA β, hT β]
        constructor
        · rintro (hu | hr)
          · exact Or.inl ⟨ξ, hhγξ, hu⟩
          · exact Or.inr ⟨hγ0, hr⟩
        · rintro (⟨ξ', hh', hu⟩ | ⟨_, hr⟩)
          · rw [hh_inj.1.2 γ ξ' ξ hγκ hh' hhγξ] at hu; exact Or.inl hu
          · exact Or.inr hr
      exact ⟨A, (hpart γ A).mpr hAspec, fun A' hA' => ax_ext hM A' A fun β => by
        rw [(hpart γ A').mp hA' β, hAspec β]⟩
    · have hTspec : ∀ β : M, MemZ β T ↔
          (∃ ξ' : M, PairInZ h γ ξ' ∧ InUlam Scof Finj αstar ξ' β) ∨ (γ = e0 ∧ MemZ β Rem) := fun β => by
        rw [hT β]
        constructor
        · intro hu; exact Or.inl ⟨ξ, hhγξ, hu⟩
        · rintro (⟨ξ', hh', hu⟩ | ⟨heq, _⟩)
          · rw [hh_inj.1.2 γ ξ' ξ hγκ hh' hhγξ] at hu; exact hu
          · exact absurd heq hγ0
      exact ⟨T, (hpart γ T).mpr hTspec, fun A' hA' => ax_ext hM A' T fun β => by
        rw [(hpart γ A').mp hA' β, hTspec β]⟩
  -- Verify all 5 clauses of `IsStatPartitionZ S κ μ`!
  refine ⟨μ, S, hμ, hcf, ?_, ?_, ?_, ?_, ?_⟩
  · intro γ hγκ
    obtain ⟨ξ, _, hhγξ⟩ := hh_inj.1.1 γ hγκ
    obtain ⟨T, hT⟩ := ulam_hex_cell hM Scof Finj αstar ξ
    by_cases hγ0 : γ = e0
    · obtain ⟨A, hA⟩ := exists_bunion hM T Rem
      refine ⟨A, (hS γ A).mpr ⟨hγκ, (hpart γ A).mpr fun β => ?_⟩⟩
      rw [hA β, hT β]
      constructor
      · rintro (hu | hr)
        · exact Or.inl ⟨ξ, hhγξ, hu⟩
        · exact Or.inr ⟨hγ0, hr⟩
      · rintro (⟨ξ', hh', hu⟩ | ⟨_, hr⟩)
        · rw [hh_inj.1.2 γ ξ' ξ hγκ hh' hhγξ] at hu; exact Or.inl hu
        · exact Or.inr hr
    · refine ⟨T, (hS γ T).mpr ⟨hγκ, (hpart γ T).mpr fun β => ?_⟩⟩
      rw [hT β]
      constructor
      · intro hu; exact Or.inl ⟨ξ, hhγξ, hu⟩
      · rintro (⟨ξ', hh', hu⟩ | ⟨heq, _⟩)
        · rw [hh_inj.1.2 γ ξ' ξ hγκ hh' hhγξ] at hu; exact hu
        · exact absurd heq hγ0
  · intro γ A₁ A₂ _ p1 p2
    exact ax_ext hM A₁ A₂ fun β => by
      rw [(hpart γ A₁).mp ((hS γ A₁).mp p1).2 β, (hpart γ A₂).mp ((hS γ A₂).mp p2).2 β]
  · intro γ A hγκ pγA
    have hAspec := (hpart γ A).mp ((hS γ A).mp pγA).2
    obtain ⟨ξ, hξI, hhγξ⟩ := hh_inj.1.1 γ hγκ
    obtain ⟨_, T, hT, hTstat⟩ := hIstar_prop ξ hξI
    refine ⟨⟨fun β hβA => ?_, fun E hE => ?_⟩, fun β hβA => ?_⟩
    · rcases (hAspec β).mp hβA with ⟨_, _, hu⟩ | ⟨_, hr⟩
      · exact ((hScofSpec β).mp hu.1).1
      · exact ((hScofSpec β).mp ((hRemSpec β).mp hr).1).1
    · obtain ⟨β, hβT, hβE⟩ := hTstat.2 E hE
      exact ⟨β, (hAspec β).mpr (Or.inl ⟨ξ, hhγξ, (hT β).mp hβT⟩), hβE⟩
    · rcases (hAspec β).mp hβA with ⟨_, _, hu⟩ | ⟨_, hr⟩
      · exact ((hScofSpec β).mp hu.1).2
      · exact ((hScofSpec β).mp ((hRemSpec β).mp hr).1).2
  · intro γ₁ γ₂ A₁ A₂ hγ1 hγ2 hne p1 p2 β ⟨hβ1, hβ2⟩
    have h1 := ((hpart γ₁ A₁).mp ((hS γ₁ A₁).mp p1).2 β).mp hβ1
    have h2 := ((hpart γ₂ A₂).mp ((hS γ₂ A₂).mp p2).2 β).mp hβ2
    rcases h1 with ⟨ξ₁, hh1, hu1⟩ | ⟨hγ10, hr1⟩
    · rcases h2 with ⟨ξ₂, hh2, hu2⟩ | ⟨_, hr2⟩
      · have hξne : ξ₁ ≠ ξ₂ := fun heq => hne (hh_inj.2 γ₁ γ₂ ξ₂ hγ1 hγ2 (heq ▸ hh1) hh2)
        exact hrow_disj αstar ξ₁ ξ₂ β hξne ⟨hu1, hu2⟩
      · exact ((hRemSpec β).mp hr2).2 ⟨γ₁, ξ₁, hγ1, hh1, hu1⟩
    · rcases h2 with ⟨ξ₂, hh2, hu2⟩ | ⟨hγ20, _⟩
      · exact ((hRemSpec β).mp hr1).2 ⟨γ₂, ξ₂, hγ2, hh2, hu2⟩
      · exact hne (hγ10.trans hγ20.symm)
  · intro β hβμ hβcof
    have hβS : MemZ β Scof := (hScofSpec β).mpr ⟨hβμ, hβcof⟩
    by_cases hhit : ∃ γ ξ : M, MemZ γ κ ∧ PairInZ h γ ξ ∧ InUlam Scof Finj αstar ξ β
    · obtain ⟨γ, ξ, hγκ, hhγξ, hu⟩ := hhit
      obtain ⟨T, hT⟩ := ulam_hex_cell hM Scof Finj αstar ξ
      by_cases hγ0 : γ = e0
      · obtain ⟨A, hA⟩ := exists_bunion hM T Rem
        have hSγA : PairInZ S γ A := (hS γ A).mpr ⟨hγκ, (hpart γ A).mpr fun β' => by
          rw [hA β', hT β']
          constructor
          · rintro (hu' | hr)
            · exact Or.inl ⟨ξ, hhγξ, hu'⟩
            · exact Or.inr ⟨hγ0, hr⟩
          · rintro (⟨ξ', hh', hu'⟩ | ⟨_, hr⟩)
            · rw [hh_inj.1.2 γ ξ' ξ hγκ hh' hhγξ] at hu'; exact Or.inl hu'
            · exact Or.inr hr⟩
        exact ⟨γ, A, hγκ, hSγA, (hA β).mpr (Or.inl ((hT β).mpr hu))⟩
      · have hSγT : PairInZ S γ T := (hS γ T).mpr ⟨hγκ, (hpart γ T).mpr fun β' => by
          rw [hT β']
          constructor
          · intro hu'; exact Or.inl ⟨ξ, hhγξ, hu'⟩
          · rintro (⟨ξ', hh', hu'⟩ | ⟨heq, _⟩)
            · rw [hh_inj.1.2 γ ξ' ξ hγκ hh' hhγξ] at hu'; exact hu'
            · exact absurd heq hγ0⟩
        exact ⟨γ, T, hγκ, hSγT, (hT β).mpr hu⟩
    · obtain ⟨ξ₀, _, hh0⟩ := hh_inj.1.1 e0 he0κ
      obtain ⟨T₀, hT₀⟩ := ulam_hex_cell hM Scof Finj αstar ξ₀
      obtain ⟨A₀, hA₀⟩ := exists_bunion hM T₀ Rem
      have hS0 : PairInZ S e0 A₀ := (hS e0 A₀).mpr ⟨he0κ, (hpart e0 A₀).mpr fun β' => by
        rw [hA₀ β', hT₀ β']
        constructor
        · rintro (hu' | hr)
          · exact Or.inl ⟨ξ₀, hh0, hu'⟩
          · exact Or.inr ⟨rfl, hr⟩
        · rintro (⟨ξ', hh', hu'⟩ | ⟨_, hr⟩)
          · rw [hh_inj.1.2 e0 ξ' ξ₀ he0κ hh' hh0] at hu'; exact Or.inl hu'
          · exact Or.inr hr⟩
      exact ⟨e0, A₀, he0κ, hS0, (hA₀ β).mpr (Or.inr ((hRemSpec β).mpr ⟨hβS, hhit⟩))⟩

end Part5Ulam

end KunenZFUlamProof

theorem solution {M : Type u} [ContinuumHypothesis.setLang.Structure M]
    [Nonempty M] (hM : M ⊨ ContinuumHypothesis.ZFC)
    (w lam κ : M) (hw : IsOmegaZ w)
    (hlam : IsCardZ lam) (hinf : SubZ w lam)
    (hκ_ord : IsOrdZ κ) (hκ_ne : ∃ z : M, MemZ z κ) (hκ_le : SubZ κ lam) :
    ∃ μ S : M, IsHartogsZ μ lam ∧ HasCfGtZ μ lam ∧ IsStatPartitionZ S κ μ :=
  KunenZFUlamProof.ulam_main hM w lam κ hw hlam hinf hκ_ord hκ_ne hκ_le

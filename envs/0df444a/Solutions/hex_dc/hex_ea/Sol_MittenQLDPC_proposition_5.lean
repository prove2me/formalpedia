-- Prove2me | solution 1 for MittenQLDPC.proposition_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:49:40.453003+00:00
-- url     : https://prove2.me/submissions/9ccf2f4b-b0bf-4e19-98fc-a93fd4304bc0

import Mathlib
import Definitions.hex_74.hex_2d.Def_ZSZLPCodes_BinaryCodes
import Definitions.hex_1f.hex_29.Def_MittenQLDPC_TannerThickness

set_option autoImplicit false

open Matrix Kronecker

noncomputable section

open MittenQLDPC
open ZSZLPCodes
open Equiv Equiv.Perm LeanPool.K5MinorFreeChoosability

namespace PB

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma dartSymm_apply (d : G.Dart) : dartSymm G d = d.symm := rfl

lemma rho_apply (M : PlaneMap G) (d : G.Dart) : (M.rot * dartSymm G) d = M.rot d.symm := rfl

lemma rho_fst (M : PlaneMap G) (d : G.Dart) : ((M.rot * dartSymm G) d).fst = d.snd := by
  rw [rho_apply, M.isRotationSystem.fst_apply]; rfl

lemma rho_ne (M : PlaneMap G) (d : G.Dart) : (M.rot * dartSymm G) d ≠ d := by
  intro h
  have h1 := rho_fst M d
  rw [h] at h1
  exact G.ne_of_adj d.adj h1

lemma k2_symm (M : PlaneMap G) (d : G.Dart)
    (h : (M.rot * dartSymm G) ((M.rot * dartSymm G) d) = d) :
    (M.rot * dartSymm G) d = d.symm := by
  have h1 := rho_fst M d
  have h2 := rho_fst M ((M.rot * dartSymm G) d)
  rw [h] at h2
  apply SimpleGraph.Dart.ext
  exact Prod.ext h1 h2.symm

lemma k2_rot_fix (M : PlaneMap G) (d : G.Dart)
    (h : (M.rot * dartSymm G) ((M.rot * dartSymm G) d) = d) :
    M.rot d = d ∧ M.rot d.symm = d.symm := by
  have hs := k2_symm M d h
  constructor
  · have : (M.rot * dartSymm G) d.symm = M.rot d := by rw [rho_apply, SimpleGraph.Dart.symm_symm]
    rw [← this, ← hs, h]
  · rw [← rho_apply, hs]

lemma rho_side (M : PlaneMap G) (A : V → Prop) (hbip : ∀ u v, G.Adj u v → (A u ↔ ¬ A v))
    (d : G.Dart) : A ((M.rot * dartSymm G) d).fst ↔ ¬ A d.fst := by
  rw [rho_fst]
  have := hbip _ _ d.adj
  tauto

lemma rho3_ne (M : PlaneMap G) (A : V → Prop) (hbip : ∀ u v, G.Adj u v → (A u ↔ ¬ A v))
    (d : G.Dart) :
    (M.rot * dartSymm G) ((M.rot * dartSymm G) ((M.rot * dartSymm G) d)) ≠ d := by
  intro h
  have h1 := rho_side M A hbip ((M.rot * dartSymm G) ((M.rot * dartSymm G) d))
  have h2 := rho_side M A hbip ((M.rot * dartSymm G) d)
  have h3 := rho_side M A hbip d
  rw [h] at h1
  tauto

/-- Darts in the same face orbit. -/
lemma sameCycle_rho_pow (M : PlaneMap G) (d : G.Dart) (k : ℕ) :
    (M.rot * dartSymm G).SameCycle d (((M.rot * dartSymm G) ^ k) d) :=
  ⟨k, by simp⟩

/-- Four distinct darts in the orbit of a non-`K₂` dart. -/
lemma fiber_ge_four (M : PlaneMap G) (A : V → Prop) (hbip : ∀ u v, G.Adj u v → (A u ↔ ¬ A v))
    (d : G.Dart) (hd : (M.rot * dartSymm G) ((M.rot * dartSymm G) d) ≠ d) :
    4 ≤ (Finset.univ.filter (fun e => (M.rot * dartSymm G).SameCycle d e)).card := by
  classical
  set ρ := M.rot * dartSymm G with hρ
  have h01 : d ≠ ρ d := (rho_ne M d).symm
  have h02 : d ≠ ρ (ρ d) := hd.symm
  have h03 : d ≠ ρ (ρ (ρ d)) := (rho3_ne M A hbip d).symm
  have h12 : ρ d ≠ ρ (ρ d) := (rho_ne M (ρ d)).symm
  have h13 : ρ d ≠ ρ (ρ (ρ d)) := fun h => hd (ρ.injective h).symm
  have h23 : ρ (ρ d) ≠ ρ (ρ (ρ d)) := (rho_ne M (ρ (ρ d))).symm
  have hsub : ({d, ρ d, ρ (ρ d), ρ (ρ (ρ d))} : Finset G.Dart) ⊆
      Finset.univ.filter (fun e => ρ.SameCycle d e) := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases he with rfl | rfl | rfl | rfl
    · exact Equiv.Perm.SameCycle.refl _ _
    · exact ⟨1, by simp⟩
    · exact ⟨2, by
        rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by norm_num, zpow_natCast]
        simp [pow_succ, Equiv.Perm.mul_apply]⟩
    · exact ⟨3, by
        rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by norm_num, zpow_natCast]
        simp [pow_succ, Equiv.Perm.mul_apply]⟩
  have hcard : ({d, ρ d, ρ (ρ d), ρ (ρ (ρ d))} : Finset G.Dart).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair h23]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h12, h13⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h01, h02, h03⟩
  rw [← hcard]
  exact Finset.card_le_card hsub

lemma fiber_ge_two (M : PlaneMap G) (d : G.Dart) :
    2 ≤ (Finset.univ.filter (fun e => (M.rot * dartSymm G).SameCycle d e)).card := by
  classical
  have hsub : ({d, (M.rot * dartSymm G) d} : Finset G.Dart) ⊆
      Finset.univ.filter (fun e => (M.rot * dartSymm G).SameCycle d e) := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases he with rfl | rfl
    · exact Equiv.Perm.SameCycle.refl _ _
    · exact ⟨1, by simp⟩
  rw [← Finset.card_pair (rho_ne M d).symm]
  exact Finset.card_le_card hsub

lemma k2_comp (M : PlaneMap G) (d : G.Dart)
    (hK : (M.rot * dartSymm G) ((M.rot * dartSymm G) d) = d) (e : G.Dart)
    (he : (compSetoid M.rot (dartSymm G)).r d e) : e = d ∨ e = d.symm := by
  obtain ⟨hσd, hσs⟩ := k2_rot_fix M d hK
  let S : Set G.Dart := {x | x = d ∨ x = d.symm}
  have hσ : ∀ x, x ∈ S ↔ M.rot x ∈ S := by
    intro x
    constructor
    · rintro (rfl | rfl)
      · left; exact hσd
      · right; exact hσs
    · rintro (h | h)
      · left; exact M.rot.injective (h.trans hσd.symm)
      · right; exact M.rot.injective (h.trans hσs.symm)
  have hα : ∀ x, x ∈ S ↔ dartSymm G x ∈ S := by
    intro x
    simp only [S, Set.mem_setOf_eq, dartSymm_apply]
    constructor
    · rintro (rfl | rfl)
      · right; rfl
      · left; exact SimpleGraph.Dart.symm_symm _
    · rintro (h | h)
      · right; rw [← h, SimpleGraph.Dart.symm_symm]
      · left; exact SimpleGraph.Dart.symm_involutive.injective h
  have key : ∀ a b, Relation.EqvGen (fun a b => b = M.rot a ∨ b = dartSymm G a) a b →
      (a ∈ S ↔ b ∈ S) := by
    intro a b h
    induction h with
    | rel x y hxy =>
      rcases hxy with rfl | rfl
      · exact hσ x
      · exact hα x
    | refl => exact Iff.rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
  exact (key d e he).mp (Or.inl rfl)

lemma rot_zpow_fst (M : PlaneMap G) (a : G.Dart) (i : ℤ) : ((M.rot ^ i) a).fst = a.fst := by
  have hinv : ∀ x : G.Dart, (M.rot⁻¹ x).fst = x.fst := by
    intro x
    have := M.isRotationSystem.fst_apply (M.rot⁻¹ x)
    have e : M.rot (M.rot⁻¹ x) = x := by simp
    rw [e] at this
    exact this.symm
  induction i using Int.induction_on generalizing a with
  | zero => simp
  | succ k ih =>
    rw [_root_.zpow_add_one, Equiv.Perm.mul_apply, ih, M.isRotationSystem.fst_apply]
  | pred k ih =>
    rw [_root_.zpow_sub_one, Equiv.Perm.mul_apply, ih, hinv]

lemma symm_zpow_edge (a : G.Dart) (i : ℤ) : ((dartSymm G ^ i) a).edge = a.edge := by
  have hinv : ∀ x : G.Dart, ((dartSymm G)⁻¹ x).edge = x.edge := by
    intro x
    have h1 : dartSymm G ((dartSymm G)⁻¹ x) = x := by simp
    rw [dartSymm_apply] at h1
    conv_rhs => rw [← h1]
    rw [SimpleGraph.Dart.edge_symm]
  induction i using Int.induction_on generalizing a with
  | zero => simp
  | succ k ih =>
    rw [_root_.zpow_add_one, Equiv.Perm.mul_apply, ih, dartSymm_apply, SimpleGraph.Dart.edge_symm]
  | pred k ih =>
    rw [_root_.zpow_sub_one, Equiv.Perm.mul_apply, ih, hinv]

lemma cycleCount_rot_le (M : PlaneMap G) : cycleCount M.rot ≤ Fintype.card V := by
  classical
  unfold cycleCount numClasses
  let f : Quotient (SameCycle.setoid M.rot) → V :=
    Quotient.lift (fun d : G.Dart => d.fst) (fun a b hab => by
      obtain ⟨i, hi⟩ := hab
      rw [← hi, rot_zpow_fst])
  have hf : Function.Injective f := by
    intro x y hxy
    induction x using Quotient.inductionOn
    induction y using Quotient.inductionOn
    apply Quotient.sound
    exact M.isRotationSystem.sameCycle _ _ hxy
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective f hf

lemma cycleCount_symm_le : cycleCount (dartSymm G) ≤ G.edgeFinset.card := by
  classical
  unfold cycleCount numClasses
  let f : Quotient (SameCycle.setoid (dartSymm G)) → G.edgeSet :=
    Quotient.lift (fun d : G.Dart => (⟨d.edge, d.edge_mem⟩ : G.edgeSet)) (fun a b hab => by
      obtain ⟨i, hi⟩ := hab
      apply Subtype.ext
      simp only
      rw [← hi, symm_zpow_edge])
  have hf : Function.Injective f := by
    intro x y hxy
    induction x using Quotient.inductionOn with
    | h a =>
    induction y using Quotient.inductionOn with
    | h b =>
    apply Quotient.sound
    have h1 : a.edge = b.edge := congrArg Subtype.val hxy
    rcases (SimpleGraph.dart_edge_eq_iff a b).mp h1 with h | h
    · rw [h]
    · rw [h]; exact ⟨1, by simp [dartSymm_apply]⟩
  rw [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective f hf

/-- **Edge bound.** A simple bipartite graph with a plane map (Euler defect `0`) on at least three
vertices has at most `2|V| - 4` edges. -/
theorem edge_bound (A : V → Prop) (hbip : ∀ u v, G.Adj u v → (A u ↔ ¬ A v))
    (hpl : IsPlanar G) (hV : 3 ≤ Fintype.card V) :
    G.edgeFinset.card + 4 ≤ 2 * Fintype.card V := by
  classical
  obtain ⟨M⟩ := hpl
  set ρ := M.rot * dartSymm G with hρ
  set E := G.edgeFinset.card with hE
  have hD : Fintype.card G.Dart = 2 * E := G.dart_card_eq_twice_card_edges
  let s := SameCycle.setoid ρ
  let small : Quotient s → Prop := fun q => ∀ d : G.Dart, Quotient.mk s d = q → ρ (ρ d) = d
  -- fibre sizes
  have hfib : ∀ q : Quotient s, (if small q then 2 else 4) ≤
      (Finset.univ.filter (fun e : G.Dart => Quotient.mk s e = q)).card := by
    intro q
    induction q using Quotient.inductionOn with
    | h d =>
    have hset : Finset.univ.filter (fun e : G.Dart => Quotient.mk s e = Quotient.mk s d) =
        Finset.univ.filter (fun e => ρ.SameCycle d e) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq]
      exact ⟨fun h => Equiv.Perm.SameCycle.symm h, fun h => Equiv.Perm.SameCycle.symm h⟩
    rw [hset]
    split_ifs with hs
    · exact fiber_ge_two M d
    · simp only [small, not_forall] at hs
      obtain ⟨e, he, hne⟩ := hs
      have hde : ρ.SameCycle d e := Equiv.Perm.SameCycle.symm (Quotient.eq.mp he)
      have h4 := fiber_ge_four M A hbip e hne
      have hEq : Finset.univ.filter (fun x => ρ.SameCycle d x) =
          Finset.univ.filter (fun x => ρ.SameCycle e x) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => hde.symm.trans h, fun h => hde.trans h⟩
      rw [hEq]; exact h4
  have hsum := Finset.card_eq_sum_card_fiberwise (f := Quotient.mk s)
    (s := (Finset.univ : Finset G.Dart)) (t := (Finset.univ : Finset (Quotient s)))
    (fun x _ => Finset.mem_univ _)
  set S := (Finset.univ.filter small).card with hS
  set Nn := (Finset.univ.filter (fun q => ¬ small q)).card with hNn
  have hSN : S + Nn = Fintype.card (Quotient s) := by
    rw [hS, hNn, Finset.card_filter_add_card_filter_not]; rfl
  have hfaces : 2 * S + 4 * Nn ≤ 2 * E := by
    have h1 : (∑ q : Quotient s, (if small q then 2 else 4)) ≤
        ∑ q : Quotient s, (Finset.univ.filter (fun e : G.Dart => Quotient.mk s e = q)).card :=
      Finset.sum_le_sum fun q _ => hfib q
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul] at h1
    rw [← hsum, Finset.card_univ, hD] at h1
    rw [← hS, ← hNn] at h1
    linarith
  -- components
  let P := Quotient (compSetoid M.rot (dartSymm G))
  have hK : ∀ q : {q // small q}, ρ (ρ q.1.out) = q.1.out := fun q => q.2 _ (Quotient.out_eq _)
  let g : {q // small q} → P := fun q => Quotient.mk _ q.1.out
  have hsame : ∀ q₁ q₂ : {q // small q}, (compSetoid M.rot (dartSymm G)).r q₁.1.out q₂.1.out →
      q₁ = q₂ := by
    intro q₁ q₂ hr
    apply Subtype.ext
    rcases k2_comp M q₁.1.out (hK q₁) q₂.1.out hr with h | h
    · rw [← Quotient.out_eq q₁.1, ← Quotient.out_eq q₂.1, h]
    · rw [← Quotient.out_eq q₁.1, ← Quotient.out_eq q₂.1, h, ← k2_symm M _ (hK q₁)]
      apply Quotient.sound
      exact ⟨1, by rw [zpow_one]⟩
  have hg : Function.Injective g := by
    intro q₁ q₂ h
    exact hsame q₁ q₂ (Quotient.exact h)
  have hC1 : S ≤ Nat.card P := by
    rw [hS, ← Fintype.card_subtype, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective g hg
  have hcountV := cycleCount_rot_le M
  have hcountE := cycleCount_symm_le (G := G)
  have heul := M.eulerDefect_eq_zero
  unfold eulerDefect numComponents at heul
  have hF : cycleCount (M.rot * dartSymm G) = Fintype.card (Quotient s) := by
    unfold cycleCount numClasses; rw [Nat.card_eq_fintype_card]
  have hDn : Nat.card G.Dart = 2 * E := by rw [Nat.card_eq_fintype_card, hD]
  have hCP : numClasses (compSetoid M.rot (dartSymm G)) = Nat.card P := rfl
  rw [hF, hDn, hCP] at heul
  by_cases hall : ∀ d : G.Dart, ρ (ρ d) = d
  · -- every edge is an isolated edge
    have hinj : Function.Injective (fun d : G.Dart => d.fst) := by
      intro a b hab
      have hsc := M.isRotationSystem.sameCycle a b hab
      have hfix := (k2_rot_fix M a (hall a)).1
      obtain ⟨i, hi⟩ := hsc
      rw [Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hfix] at hi
      exact hi
    have h2E : 2 * E ≤ Fintype.card V := by
      rw [← hD]; exact Fintype.card_le_of_injective _ hinj
    omega
  · push_neg at hall
    obtain ⟨d₀, hd₀⟩ := hall
    let g' : Option {q // small q} → P := fun o => Option.elim o (Quotient.mk _ d₀) g
    have hg' : Function.Injective g' := by
      have hno : ∀ q : {q // small q}, g q ≠ Quotient.mk _ d₀ := by
        intro q h
        have hr : (compSetoid M.rot (dartSymm G)).r q.1.out d₀ := Quotient.exact h
        rcases k2_comp M q.1.out (hK q) d₀ hr with h1 | h1
        · exact hd₀ (h1 ▸ hK q)
        · apply hd₀
          rw [h1, ← k2_symm M _ (hK q), hK q]
      intro o₁ o₂ h
      cases o₁ with
      | none =>
        cases o₂ with
        | none => rfl
        | some q₂ => exact absurd h.symm (hno q₂)
      | some q₁ =>
        cases o₂ with
        | none => exact absurd h (hno q₁)
        | some q₂ => exact congrArg some (hg h)
    have hC2 : S + 1 ≤ Nat.card P := by
      rw [hS, ← Fintype.card_subtype, Nat.card_eq_fintype_card, ← Fintype.card_option]
      exact Fintype.card_le_of_injective g' hg'
    have : (Fintype.card (Quotient s) : ℤ) = S + Nn := by rw [← hSN]; push_cast; ring
    have hcv : (cycleCount M.rot : ℤ) ≤ Fintype.card V := by exact_mod_cast hcountV
    have hce : (cycleCount (dartSymm G) : ℤ) ≤ E := by exact_mod_cast hcountE
    have hfz : (2 * S + 4 * Nn : ℤ) ≤ 2 * E := by exact_mod_cast hfaces
    have hc2z : (S + 1 : ℤ) ≤ Nat.card P := by exact_mod_cast hC2
    have : (E : ℤ) + 4 ≤ 2 * Fintype.card V := by
      push_cast at heul
      nlinarith
    exact_mod_cast this

/-! ### Single edges are planar -/

lemma single_edge_planar {W : Type*} [Fintype W] [DecidableEq W] (e : Sym2 W) (he : ¬ e.IsDiag) :
    IsPlanar (SimpleGraph.fromEdgeSet ({e} : Set (Sym2 W))) := by
  classical
  set H := SimpleGraph.fromEdgeSet ({e} : Set (Sym2 W)) with hH
  have hdart : ∀ d : H.Dart, d.edge = e := by
    intro d
    have h : d.edge ∈ ({e} : Set (Sym2 W)) \ Sym2.diagSet := by
      rw [← SimpleGraph.edgeSet_fromEdgeSet]; exact d.edge_mem
    exact h.1
  have huniq : ∀ d d' : H.Dart, d.fst = d'.fst → d = d' := by
    intro d d' h
    rcases (SimpleGraph.dart_edge_eq_iff d d').mp ((hdart d).trans (hdart d').symm) with h1 | h1
    · exact h1
    · exfalso
      rw [h1] at h
      exact H.ne_of_adj d'.adj h.symm
  have hpair : ∀ d d' : H.Dart, d' = d ∨ d' = d.symm := by
    intro d d'
    rcases (SimpleGraph.dart_edge_eq_iff d' d).mp ((hdart d').trans (hdart d).symm) with h1 | h1
    · left; exact h1
    · right; exact h1
  obtain ⟨u, v⟩ := e
  have huv : u ≠ v := fun h => he (by rw [h]; exact Sym2.mk_isDiag_iff.mpr rfl)
  have hadj : H.Adj u v := by
    rw [hH, SimpleGraph.fromEdgeSet_adj]
    exact ⟨rfl, huv⟩
  let d₀ : H.Dart := ⟨(u, v), hadj⟩
  refine ⟨⟨1, ⟨fun d => rfl, fun d d' h => by rw [huniq d d' h]⟩, ?_⟩⟩
  unfold eulerDefect numComponents cycleCount numClasses
  have hD : Nat.card H.Dart = 2 := by
    rw [Nat.card_eq_two_iff]
    refine ⟨d₀, d₀.symm, ?_, ?_⟩
    · intro h
      have := congrArg (fun d : H.Dart => d.fst) h
      exact huv this
    · ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      exact hpair d₀ x
  have hC : Nat.card (Quotient (compSetoid (1 : Equiv.Perm H.Dart) (dartSymm H))) = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun x y => ?_⟩, ⟨Quotient.mk _ d₀⟩⟩
    induction x using Quotient.inductionOn with
    | h a =>
    induction y using Quotient.inductionOn with
    | h b =>
    apply Quotient.sound
    rcases hpair a b with rfl | rfl
    · exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.rel _ _ (Or.inr rfl)
  have hα : Nat.card (Quotient (SameCycle.setoid (dartSymm H))) = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun x y => ?_⟩, ⟨Quotient.mk _ d₀⟩⟩
    induction x using Quotient.inductionOn with
    | h a =>
    induction y using Quotient.inductionOn with
    | h b =>
    apply Quotient.sound
    rcases hpair a b with rfl | rfl
    · exact Equiv.Perm.SameCycle.refl _ _
    · exact ⟨1, by simp [dartSymm_apply]⟩
  have h1 : Nat.card (Quotient (SameCycle.setoid (1 : Equiv.Perm H.Dart))) = 2 := by
    rw [← hD]
    apply Nat.card_eq_of_bijective (Quotient.lift (fun d : H.Dart => d) (fun a b hab => by
      obtain ⟨i, hi⟩ := hab
      simpa using hi))
    constructor
    · intro x y hxy
      induction x using Quotient.inductionOn with
      | h a =>
      induction y using Quotient.inductionOn with
      | h b =>
      simp only [Quotient.lift_mk] at hxy
      rw [hxy]
    · intro d; exact ⟨Quotient.mk _ d, rfl⟩
  rw [one_mul, hD, hC, hα, h1]
  norm_num

/-! ### Thickness bound -/

lemma decomp_exists {W : Type*} [Fintype W] [DecidableEq W] (T : SimpleGraph W)
    [DecidableRel T.Adj] : MittenQLDPC.HasPlanarDecomposition T T.edgeFinset.card := by
  classical
  set es := T.edgeFinset with hes
  let f : Fin es.card → Sym2 W := fun i => (es.equivFin.symm i).1
  have hf_mem : ∀ i, f i ∈ T.edgeSet := fun i => by
    have h1 : f i ∈ es := (es.equivFin.symm i).2
    have h2 : f i ∈ T.edgeFinset := by rw [← hes]; exact h1
    exact SimpleGraph.mem_edgeFinset.mp h2
  have hf_inj : Function.Injective f := fun i j h =>
    es.equivFin.symm.injective (Subtype.ext h)
  have hf_nd : ∀ i, ¬ (f i).IsDiag := fun i => SimpleGraph.not_isDiag_of_mem_edgeSet T (hf_mem i)
  refine ⟨fun i => SimpleGraph.fromEdgeSet {f i}, ?_, ?_, ?_⟩
  · intro e
    constructor
    · intro he
      have hmem : e ∈ es := by rw [hes, SimpleGraph.mem_edgeFinset]; exact he
      refine ⟨es.equivFin ⟨e, hmem⟩, ?_⟩
      rw [SimpleGraph.edgeSet_fromEdgeSet]
      refine ⟨?_, ?_⟩
      · simp [f]
      · exact SimpleGraph.not_isDiag_of_mem_edgeSet T he
    · rintro ⟨i, hi⟩
      rw [SimpleGraph.edgeSet_fromEdgeSet] at hi
      have : e = f i := hi.1
      rw [this]; exact hf_mem i
  · intro i j hij
    rw [SimpleGraph.edgeSet_fromEdgeSet, SimpleGraph.edgeSet_fromEdgeSet]
    rw [Set.disjoint_left]
    rintro e ⟨h1, _⟩ ⟨h2, _⟩
    exact hij (hf_inj ((Set.mem_singleton_iff.mp h1).symm.trans (Set.mem_singleton_iff.mp h2)))
  · intro i
    exact single_edge_planar (f i) (hf_nd i)

lemma thickness_bound {W : Type*} [Fintype W] [DecidableEq W] (T : SimpleGraph W)
    [DecidableRel T.Adj] (A : W → Prop) (hbip : ∀ u v, T.Adj u v → (A u ↔ ¬ A v))
    (hV : 3 ≤ Fintype.card W) :
    T.edgeFinset.card + 4 * MittenQLDPC.planarThickness T ≤
      2 * Fintype.card W * MittenQLDPC.planarThickness T := by
  classical
  have hne : {t : ℕ | MittenQLDPC.HasPlanarDecomposition T t}.Nonempty :=
    ⟨_, decomp_exists T⟩
  have hmem := Nat.sInf_mem hne
  set θ := MittenQLDPC.planarThickness T with hθ
  have hθ' : MittenQLDPC.HasPlanarDecomposition T θ := hmem
  obtain ⟨H, hcov, hdisj, hpl⟩ := hθ'
  have hunion : T.edgeFinset = Finset.univ.biUnion (fun i => (H i).edgeFinset) := by
    ext e
    simp only [SimpleGraph.mem_edgeFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact hcov e
  have hcard : T.edgeFinset.card = ∑ i, (H i).edgeFinset.card := by
    rw [hunion, Finset.card_biUnion]
    intro i _ j _ hij
    show _root_.Disjoint (H i).edgeFinset (H j).edgeFinset
    rw [Finset.disjoint_left]
    intro e h1 h2
    rw [SimpleGraph.mem_edgeFinset] at h1 h2
    exact Set.disjoint_left.mp (hdisj i j hij) h1 h2
  have heach : ∀ i, (H i).edgeFinset.card + 4 ≤ 2 * Fintype.card W := by
    intro i
    refine edge_bound A (fun u v huv => ?_) (hpl i) hV
    have h1 : s(u, v) ∈ (H i).edgeSet := huv
    have h2 : s(u, v) ∈ T.edgeSet := (hcov _).mpr ⟨i, h1⟩
    exact hbip u v h2
  have hsum : ∑ i : Fin θ, ((H i).edgeFinset.card + 4) ≤ ∑ _i : Fin θ, 2 * Fintype.card W :=
    Finset.sum_le_sum fun i _ => heach i
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, smul_eq_mul, ← hcard] at hsum
  linarith

/-! ### The Tanner graph -/

section Tanner

variable {n mX mZ : Type*} [Fintype n] [Fintype mX] [Fintype mZ]
    [DecidableEq n] [DecidableEq mX] [DecidableEq mZ]

lemma tanner_bip (HX : Matrix mX n (ZMod 2)) (HZ : Matrix mZ n (ZMod 2))
    (u v : n ⊕ (mX ⊕ mZ)) (h : (MittenQLDPC.tannerGraph HX HZ).Adj u v) :
    (u.isLeft = true ↔ ¬ v.isLeft = true) := by
  unfold MittenQLDPC.tannerGraph at h
  rw [SimpleGraph.fromRel_adj] at h
  rcases u with q | (α | α) <;> rcases v with q' | (β | β) <;> simp_all

lemma tanner_nbr_X (HX : Matrix mX n (ZMod 2)) (HZ : Matrix mZ n (ZMod 2))
    [DecidableRel (MittenQLDPC.tannerGraph HX HZ).Adj] (α : mX) :
    (MittenQLDPC.tannerGraph HX HZ).degree (Sum.inr (Sum.inl α)) = hammingNorm (HX α) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have : (MittenQLDPC.tannerGraph HX HZ).neighborFinset (Sum.inr (Sum.inl α)) =
      (Finset.univ.filter (fun q => HX α q ≠ 0)).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext w
    rw [SimpleGraph.mem_neighborFinset]
    unfold MittenQLDPC.tannerGraph
    rw [SimpleGraph.fromRel_adj]
    rcases w with q | (β | β) <;> simp
  rw [this, Finset.card_map]
  rfl

lemma tanner_nbr_Z (HX : Matrix mX n (ZMod 2)) (HZ : Matrix mZ n (ZMod 2))
    [DecidableRel (MittenQLDPC.tannerGraph HX HZ).Adj] (α : mZ) :
    (MittenQLDPC.tannerGraph HX HZ).degree (Sum.inr (Sum.inr α)) = hammingNorm (HZ α) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have : (MittenQLDPC.tannerGraph HX HZ).neighborFinset (Sum.inr (Sum.inr α)) =
      (Finset.univ.filter (fun q => HZ α q ≠ 0)).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext w
    rw [SimpleGraph.mem_neighborFinset]
    unfold MittenQLDPC.tannerGraph
    rw [SimpleGraph.fromRel_adj]
    rcases w with q | (β | β) <;> simp
  rw [this, Finset.card_map]
  rfl

lemma tanner_edges (HX : Matrix mX n (ZMod 2)) (HZ : Matrix mZ n (ZMod 2))
    [DecidableRel (MittenQLDPC.tannerGraph HX HZ).Adj] :
    (MittenQLDPC.tannerGraph HX HZ).edgeFinset.card =
      ∑ α, hammingNorm (HX α) + ∑ α, hammingNorm (HZ α) := by
  classical
  set s : Finset (n ⊕ (mX ⊕ mZ)) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ with hs
  set t : Finset (n ⊕ (mX ⊕ mZ)) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ with ht
  have hb : (MittenQLDPC.tannerGraph HX HZ).IsBipartiteWith (s : Set _) (t : Set _) := by
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_coe, Finset.disjoint_left]
      intro x hx1 hx2
      simp only [hs, ht, Finset.mem_map, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk] at hx1 hx2
      obtain ⟨a, rfl⟩ := hx1
      obtain ⟨b, hb⟩ := hx2
      cases hb
    · intro v w hvw
      have := tanner_bip HX HZ v w hvw
      simp only [hs, ht, Finset.coe_map, Finset.coe_univ, Set.image_univ, Set.mem_range,
        Function.Embedding.coeFn_mk]
      rcases v with q | c <;> rcases w with q' | c' <;> simp_all
  rw [← SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges hb, hs, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  rw [Fintype.sum_sum_type]
  simp_rw [tanner_nbr_X, tanner_nbr_Z]

end Tanner

end PB

open PB in
theorem solution {n mX mZ : Type*} [Fintype n] [Fintype mX] [Fintype mZ]
    [DecidableEq n] [DecidableEq mX] [DecidableEq mZ]
    (HX : Matrix mX n (ZMod 2)) (HZ : Matrix mZ n (ZMod 2)) (hCSS : HX * HZᵀ = 0)
    (hm : 1 ≤ Fintype.card mX + Fintype.card mZ)
    (hnm : 3 ≤ Fintype.card n + Fintype.card mX + Fintype.card mZ) :
    ⌈((((∑ α, hammingNorm (HX α) + ∑ α, hammingNorm (HZ α) : ℕ) : ℝ) /
          ((Fintype.card mX + Fintype.card mZ : ℕ) : ℝ)) *
          ((Fintype.card mX + Fintype.card mZ : ℕ) : ℝ)) /
        (2 * ((Fintype.card n : ℝ) + ((Fintype.card mX + Fintype.card mZ : ℕ) : ℝ) - 2))⌉₊ ≤
      planarThickness (tannerGraph HX HZ) ∧
    ∀ w : ℕ, (∀ α, hammingNorm (HX α) = w) → (∀ α, hammingNorm (HZ α) = w) →
      HX.rank = Fintype.card mX → HZ.rank = Fintype.card mZ → 1 ≤ Fintype.card n →
      ⌈(w : ℝ) * (1 - (cssDim HX HZ : ℝ) / Fintype.card n) /
          (2 * (2 - (cssDim HX HZ : ℝ) / Fintype.card n - 2 / Fintype.card n))⌉₊ ≤
        planarThickness (tannerGraph HX HZ) := by
  classical
  set E := ∑ α, hammingNorm (HX α) + ∑ α, hammingNorm (HZ α) with hEdef
  set θ := planarThickness (tannerGraph HX HZ) with hθ
  set Nq := Fintype.card n with hNq
  set m := Fintype.card mX + Fintype.card mZ with hmdef
  have hcardV : Fintype.card (n ⊕ (mX ⊕ mZ)) = Nq + m := by
    rw [Fintype.card_sum, Fintype.card_sum]
  have hV : 3 ≤ Fintype.card (n ⊕ (mX ⊕ mZ)) := by rw [hcardV]; omega
  have hb := thickness_bound (tannerGraph HX HZ) (fun u => u.isLeft = true) (tanner_bip HX HZ) hV
  rw [tanner_edges, hcardV] at hb
  have h3 : (3 : ℝ) ≤ (Nq : ℝ) + (m : ℝ) := by exact_mod_cast (by omega : 3 ≤ Nq + m)
  have hpos : (0 : ℝ) < 2 * ((Nq : ℝ) + (m : ℝ) - 2) := by linarith
  have key : (E : ℝ) / (2 * ((Nq : ℝ) + (m : ℝ) - 2)) ≤ θ := by
    rw [div_le_iff₀ hpos]
    have h1 : (E : ℝ) + 4 * θ ≤ 2 * ((Nq : ℝ) + m) * θ := by exact_mod_cast hb
    nlinarith
  constructor
  · have hm0 : ((m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    rw [div_mul_cancel₀ _ hm0]
    exact Nat.ceil_le.mpr key
  · intro w hwX hwZ hrX hrZ hn
    have hE' : (E : ℝ) = (w : ℝ) * m := by
      simp only [hEdef, hwX, hwZ, Finset.sum_const, Finset.card_univ, smul_eq_mul, hmdef]
      push_cast; ring
    have hk : (cssDim HX HZ : ℝ) = (Nq : ℝ) - m := by
      unfold cssDim; rw [hrX, hrZ, hNq, hmdef]; push_cast; ring
    apply Nat.ceil_le.mpr
    have hn0 : (Nq : ℝ) ≠ 0 := by exact_mod_cast (by omega : Nq ≠ 0)
    have hnm0 : (Nq : ℝ) + m - 2 ≠ 0 := by linarith
    have e : (w : ℝ) * (1 - (cssDim HX HZ : ℝ) / Nq) / (2 * (2 - (cssDim HX HZ : ℝ) / Nq - 2 / Nq)) =
        (E : ℝ) / (2 * ((Nq : ℝ) + (m : ℝ) - 2)) := by
      rw [hk, hE']
      have h1 : (1 : ℝ) - ((Nq : ℝ) - m) / Nq = m / Nq := by field_simp; ring
      have h2 : (2 : ℝ) - ((Nq : ℝ) - m) / Nq - 2 / Nq = ((Nq : ℝ) + m - 2) / Nq := by
        field_simp; ring
      rw [h1, h2]
      field_simp
    rw [e]
    exact key

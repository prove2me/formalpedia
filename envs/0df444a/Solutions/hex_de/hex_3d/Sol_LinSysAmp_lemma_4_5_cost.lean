-- Prove2me | solution 1 for LinSysAmp.lemma_4_5_cost
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:47:49.838423+00:00
-- url     : https://prove2.me/submissions/1eb7e2e9-d279-4789-bb00-3ad7cc9cdd72

import Mathlib
import Definitions.hex_50.hex_3d.Def_OAI_MatrixMultiplication_Arithmetic_omega
import Definitions.hex_c9.hex_db.Def_LinSysAmp_omegaAlg

set_option autoImplicit false

open Matrix

open LinSysAmp

namespace P2M_de3d2923

open OAI.MatrixMultiplication.Arithmetic

universe u

variable {F : Type u} [Field F]

/-- Where an input of an appended program comes from. -/
inductive Src (I J : Type) : Type where
  | inp : I → Src I J
  | zero : Src I J
  | reg : J → Src I J

/-- The polynomial meaning of a source. -/
noncomputable def srcPoly {I J : Type} (g : J → MvPolynomial I F) :
    Src I J → MvPolynomial I F
  | .inp i => MvPolynomial.X i
  | .zero => 0
  | .reg j => g j

/-- Result of appending a program to a base program. -/
structure Ext (F : Type u) (I : Type) (R t : ℕ) : Type u where
  r : ℕ
  prog : Program F I r
  β : Fin R → Fin r
  ρ : Fin t → Fin r

def Ext.emit {I : Type} {R t : ℕ} (e : Ext F I R t) (g : Gate F I (Fin e.r)) :
    Ext F I R (t + 1) :=
  ⟨e.r + 1, .step e.prog g, Fin.succ ∘ e.β, Fin.cases 0 (Fin.succ ∘ e.ρ)⟩

def Ext.redirect {I : Type} {R t : ℕ} (e : Ext F I R t) (k : Fin e.r) : Ext F I R (t + 1) :=
  ⟨e.r, e.prog, e.β, Fin.cases k e.ρ⟩

def Ext.push {I J : Type} {R t : ℕ} (σ : J → Src I (Fin R)) (e : Ext F I R t) :
    Gate F J (Fin t) → Ext F I R (t + 1)
  | .input j =>
    match σ j with
    | .inp i => e.emit (.input i)
    | .zero => e.emit (.constant 0)
    | .reg k => e.redirect (e.β k)
  | .constant z => e.emit (.constant z)
  | .add a b => e.emit (.add (e.ρ a) (e.ρ b))
  | .sub a b => e.emit (.sub (e.ρ a) (e.ρ b))
  | .mul a b => e.emit (.mul (e.ρ a) (e.ρ b))

def extProg {I J : Type} {R : ℕ} (base : Program F I R) (σ : J → Src I (Fin R)) :
    {t : ℕ} → Program F J t → Ext F I R t
  | 0, .nil => ⟨R, base, id, Fin.elim0⟩
  | _ + 1, .step q g => (extProg base σ q).push σ g

/-- The invariant of `extProg`. -/
def ExtSpec {I J : Type} {R t : ℕ} (base : Program F I R) (φ : J → MvPolynomial I F)
    (q : Program F J t) (e : Ext F I R t) : Prop :=
  (∀ k, programPoly e.prog (e.β k) = programPoly base k) ∧
  (∀ a, programPoly e.prog (e.ρ a) = MvPolynomial.bind₁ φ (programPoly q a)) ∧
  e.prog.cost ≤ base.cost + q.cost

lemma emit_spec {I J : Type} {R t : ℕ} (base : Program F I R) (φ : J → MvPolynomial I F)
    (q : Program F J t) (e : Ext F I R t) (h : ExtSpec base φ q e)
    (g : Gate F J (Fin t)) (g' : Gate F I (Fin e.r))
    (hpoly : gatePoly (programPoly e.prog) g' =
      MvPolynomial.bind₁ φ (gatePoly (programPoly q) g))
    (hcost : g'.cost ≤ g.cost) :
    ExtSpec base φ (q.step g) (e.emit g') := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun k => ?_, fun a => ?_, ?_⟩
  · exact h1 k
  · refine Fin.cases ?_ (fun a => ?_) a
    · exact hpoly
    · exact h2 a
  · show e.prog.cost + g'.cost ≤ base.cost + (q.cost + g.cost)
    omega

lemma redirect_spec {I J : Type} {R t : ℕ} (base : Program F I R) (φ : J → MvPolynomial I F)
    (q : Program F J t) (e : Ext F I R t) (h : ExtSpec base φ q e)
    (g : Gate F J (Fin t)) (k : Fin e.r)
    (hpoly : programPoly e.prog k = MvPolynomial.bind₁ φ (gatePoly (programPoly q) g)) :
    ExtSpec base φ (q.step g) (e.redirect k) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun k => h1 k, fun a => ?_, ?_⟩
  · refine Fin.cases ?_ (fun a => ?_) a
    · exact hpoly
    · exact h2 a
  · show e.prog.cost ≤ base.cost + (q.cost + g.cost)
    omega

lemma ext_spec {I J : Type} {R : ℕ} (base : Program F I R) (σ : J → Src I (Fin R)) :
    ∀ {t : ℕ} (q : Program F J t),
      ExtSpec base (fun j => srcPoly (programPoly base) (σ j)) q (extProg base σ q)
  | 0, .nil => by
    refine ⟨fun k => rfl, fun a => a.elim0, ?_⟩
    show base.cost ≤ base.cost + 0
    omega
  | _ + 1, .step q g => by
    have ih := ext_spec base σ q
    show ExtSpec base _ (q.step g) ((extProg base σ q).push σ g)
    cases g with
    | input j =>
      rcases hj : σ j with i | _ | k
      · simp only [Ext.push, hj]
        refine emit_spec _ _ _ _ ih _ _ ?_ le_rfl
        simp [gatePoly, hj, srcPoly]
      · simp only [Ext.push, hj]
        refine emit_spec _ _ _ _ ih _ _ ?_ le_rfl
        simp [gatePoly, hj, srcPoly]
      · simp only [Ext.push, hj]
        refine redirect_spec _ _ _ _ ih _ _ ?_
        rw [ih.1 k]
        simp [gatePoly, hj, srcPoly]
    | constant z =>
      refine emit_spec _ _ _ _ ih _ _ ?_ le_rfl
      simp [gatePoly]
    | add a b =>
      refine emit_spec _ _ _ _ ih _ _ ?_ le_rfl
      simp [gatePoly, ih.2.1 a, ih.2.1 b]
    | sub a b =>
      refine emit_spec _ _ _ _ ih _ _ ?_ le_rfl
      simp [gatePoly, ih.2.1 a, ih.2.1 b]
    | mul a b =>
      refine emit_spec _ _ _ _ ih _ _ ?_ le_rfl
      simp [gatePoly, ih.2.1 a, ih.2.1 b]

/-- A family of polynomials is computable with cost at most `c`. -/
def Comp (I O : Type) (f : O → MvPolynomial I F) (c : ℕ) : Prop :=
  ∃ (r : ℕ) (p : Program F I r) (out : O → Fin r),
    (∀ o, programPoly p (out o) = f o) ∧ p.cost ≤ c

lemma Comp.mono {I O : Type} {f : O → MvPolynomial I F} {c c' : ℕ} (h : Comp I O f c)
    (hc : c ≤ c') : Comp I O f c' := by
  obtain ⟨r, p, out, h1, h2⟩ := h
  exact ⟨r, p, out, h1, h2.trans hc⟩

lemma Comp.reindex {I O O' : Type} {f : O → MvPolynomial I F} {c : ℕ} (h : Comp I O f c)
    (k : O' → O) : Comp I O' (fun o => f (k o)) c := by
  obtain ⟨r, p, out, h1, h2⟩ := h
  exact ⟨r, p, fun o => out (k o), fun o => h1 (k o), h2⟩

lemma Comp.congr {I O : Type} {f f' : O → MvPolynomial I F} {c : ℕ} (h : Comp I O f c)
    (hf : ∀ o, f o = f' o) : Comp I O f' c := by
  obtain ⟨r, p, out, h1, h2⟩ := h
  exact ⟨r, p, out, fun o => (h1 o).trans (hf o), h2⟩

lemma Comp.empty (I : Type) : Comp (F := F) I Empty (fun o => o.elim) 0 :=
  ⟨0, .nil, fun o => o.elim, fun o => o.elim, le_refl _⟩

lemma Comp.seq {I J J' O : Type} {g : J → MvPolynomial I F} {f : O → MvPolynomial J' F}
    {c₁ c₂ : ℕ} (h₁ : Comp I J g c₁) (h₂ : Comp J' O f c₂) (σ : J' → Src I J) :
    Comp I (J ⊕ O)
      (Sum.elim g (fun o => MvPolynomial.bind₁ (fun j' => srcPoly g (σ j')) (f o)))
      (c₁ + c₂) := by
  obtain ⟨R, base, out₁, hb, hc₁⟩ := h₁
  obtain ⟨t, q, out₂, hq, hc₂⟩ := h₂
  let σ' : J' → Src I (Fin R) := fun j' =>
    match σ j' with
    | .inp i => .inp i
    | .zero => .zero
    | .reg j => .reg (out₁ j)
  obtain ⟨hβ, hρ, hcost⟩ := ext_spec base σ' q
  refine ⟨_, (extProg base σ' q).prog,
    Sum.elim (fun j => (extProg base σ' q).β (out₁ j))
      (fun o => (extProg base σ' q).ρ (out₂ o)), ?_, ?_⟩
  · intro o
    cases o with
    | inl j => simp [hβ, hb]
    | inr o =>
      have hφ : (fun j => srcPoly (programPoly base) (σ' j)) = (fun j' => srcPoly g (σ j')) := by
        funext j'
        simp only [σ']
        cases σ j' <;> simp [srcPoly, hb]
      simp only [Sum.elim_inr, hρ, hq, hφ]
  · omega

/-- Dropping the base outputs. -/
lemma Comp.seq' {I J J' O : Type} {g : J → MvPolynomial I F} {f : O → MvPolynomial J' F}
    {c₁ c₂ : ℕ} (h₁ : Comp I J g c₁) (h₂ : Comp J' O f c₂) (σ : J' → Src I J) :
    Comp I O (fun o => MvPolynomial.bind₁ (fun j' => srcPoly g (σ j')) (f o)) (c₁ + c₂) :=
  (Comp.seq h₁ h₂ σ).reindex Sum.inr

lemma Comp.zero (I : Type) : Comp (F := F) I Unit (fun _ => 0) 0 :=
  ⟨1, .step .nil (.constant 0), fun _ => 0, fun _ => by simp [programPoly, gatePoly],
    by simp [Program.cost, Gate.cost]⟩

lemma Comp.add2 : Comp (F := F) (Fin 2) Unit
    (fun _ => MvPolynomial.X 0 + MvPolynomial.X 1) 1 :=
  ⟨3, ((Program.nil.step (.input 0)).step (.input 1)).step (.add (Fin.succ 0) 0), fun _ => 0,
    fun _ => rfl, by simp [Program.cost, Gate.cost]⟩

lemma Comp.mul2 : Comp (F := F) (Fin 2) Unit
    (fun _ => MvPolynomial.X 0 * MvPolynomial.X 1) 1 :=
  ⟨3, ((Program.nil.step (.input 0)).step (.input 1)).step (.mul (Fin.succ 0) 0), fun _ => 0,
    fun _ => rfl, by simp [Program.cost, Gate.cost]⟩

/-- Renaming inputs. -/
lemma Comp.subst {I I' O : Type} {f : O → MvPolynomial I F} {c : ℕ} (h : Comp I O f c)
    (s : I → I') :
    Comp I' O (fun o => MvPolynomial.bind₁ (fun i => MvPolynomial.X (s i)) (f o)) c := by
  have := Comp.seq' (Comp.empty I') h (fun i => Src.inp (s i))
  simpa [srcPoly] using this

lemma Comp.addInput {I : Type} {P : MvPolynomial I F} {c : ℕ} (h : Comp I Unit (fun _ => P) c)
    (i : I) : Comp I Unit (fun _ => P + MvPolynomial.X i) (c + 1) := by
  have := Comp.seq' h Comp.add2 (fun j : Fin 2 => if j = 0 then Src.reg () else Src.inp i)
  refine this.congr ?_
  intro o
  simp [srcPoly]

lemma Comp.sumInputs {I : Type} : ∀ (m : ℕ) (s : Fin m → I),
    Comp (F := F) I Unit (fun _ => ∑ a, MvPolynomial.X (s a)) m
  | 0, s => by simpa using Comp.zero (F := F) I
  | m + 1, s => by
    have h := (Comp.sumInputs m (fun a => s a.castSucc)).addInput (s (Fin.last m))
    refine h.congr ?_
    intro o
    rw [Fin.sum_univ_castSucc]

lemma Comp.bigPar {I O : Type} : ∀ (m : ℕ) (f : Fin m → O → MvPolynomial I F) (c : Fin m → ℕ),
    (∀ a, Comp I O (f a) (c a)) → Comp I (Fin m × O) (fun x => f x.1 x.2) (∑ a, c a)
  | 0, f, c, _ => ⟨0, .nil, fun x => x.1.elim0, fun x => x.1.elim0, by simp [Program.cost]⟩
  | m + 1, f, c, h => by
    have ih := Comp.bigPar m (fun a => f a.castSucc) (fun a => c a.castSucc)
      (fun a => h a.castSucc)
    have h2 := Comp.seq ih (h (Fin.last m)) (fun i => Src.inp i)
    have h3 := h2.reindex (fun x : Fin (m + 1) × O =>
      if hx : (x.1 : ℕ) < m then Sum.inl (⟨x.1, hx⟩, x.2) else Sum.inr x.2)
    refine (h3.congr ?_).mono ?_
    · intro x
      obtain ⟨a, o⟩ := x
      by_cases ha : (a : ℕ) < m
      · simp only [ha, dif_pos, Sum.elim_inl]
        rfl
      · have : a = Fin.last m := Fin.ext (by have := a.isLt; simp; omega)
        subst this
        simp [srcPoly]
    · rw [Fin.sum_univ_castSucc]

lemma Comp.bigPar' {I O A : Type} [Fintype A] (f : A → O → MvPolynomial I F) (c : A → ℕ)
    (h : ∀ a, Comp I O (f a) (c a)) : Comp I (A × O) (fun x => f x.1 x.2) (∑ a, c a) := by
  let e := Fintype.equivFin A
  have := Comp.bigPar (Fintype.card A) (fun i => f (e.symm i)) (fun i => c (e.symm i))
    (fun i => h _)
  refine ((this.reindex (fun x => (e x.1, x.2))).congr ?_).mono ?_
  · intro x; simp
  · rw [e.symm.sum_comp c]

/-- Append a parallel family of programs reading sources, keeping only the new outputs. -/
lemma Comp.stage {I J O A : Type} [Fintype A] {g : J → MvPolynomial I F} {c₀ : ℕ}
    (h₀ : Comp I J g c₀) (f : A → O → MvPolynomial (Src I J) F) (c : A → ℕ)
    (h : ∀ a, Comp (Src I J) O (f a) (c a)) :
    Comp I (A × O) (fun x => MvPolynomial.bind₁ (srcPoly g) (f x.1 x.2)) (c₀ + ∑ a, c a) :=
  Comp.seq' h₀ (Comp.bigPar' f c h) (fun s => s)

/-- A stage made of copies of one program, each reading its own sources. -/
lemma Comp.stageSubst {I J O A L : Type} [Fintype A] {g : J → MvPolynomial I F} {c₀ c₁ : ℕ}
    (h₀ : Comp I J g c₀) {f : O → MvPolynomial L F} (h₁ : Comp L O f c₁)
    (s : A → L → Src I J) :
    Comp I (A × O) (fun x => MvPolynomial.bind₁ (fun l => srcPoly g (s x.1 l)) (f x.2))
      (c₀ + Fintype.card A * c₁) := by
  have := Comp.stage h₀ (fun a o => MvPolynomial.bind₁ (fun l => MvPolynomial.X (s a l)) (f o))
    (fun _ => c₁) (fun a => Comp.subst h₁ (s a))
  refine (this.congr ?_).mono ?_
  · intro x
    simp only [MvPolynomial.bind₁_bind₁, MvPolynomial.bind₁_X_right]
  · simp


lemma eval_eq_poly {I : Type} : ∀ {r : ℕ} (p : Program F I r) (x : I → F) (a : Fin r),
    p.eval x a = MvPolynomial.eval x (programPoly p a)
  | 0, .nil, _, a => a.elim0
  | _ + 1, .step p g, x, a => by
    refine Fin.cases ?_ (fun a => ?_) a
    · show g.eval x (p.eval x) = MvPolynomial.eval x (gatePoly (programPoly p) g)
      cases g <;> simp [Gate.eval, gatePoly, eval_eq_poly p x]
    · exact eval_eq_poly p x a

def srcVal {I J : Type} (y : I → F) (w : J → F) : Src I J → F
  | .inp i => y i
  | .zero => 0
  | .reg j => w j

@[simp] lemma srcVal_inp {I J : Type} (y : I → F) (w : J → F) (i : I) :
    srcVal y w (.inp i) = y i := rfl

@[simp] lemma srcVal_reg {I J : Type} (y : I → F) (w : J → F) (j : J) :
    srcVal y w (.reg j) = w j := rfl

@[simp] lemma srcVal_zero {I J : Type} (y : I → F) (w : J → F) :
    srcVal y w (.zero : Src I J) = 0 := rfl

lemma eval_srcPoly {I J : Type} (y : I → F) (g : J → MvPolynomial I F) (s : Src I J) :
    MvPolynomial.eval y (srcPoly g s) = srcVal y (fun j => MvPolynomial.eval y (g j)) s := by
  cases s <;> simp [srcPoly, srcVal]

lemma eval_bind₁' {I J : Type} (y : I → F) (h : J → MvPolynomial I F) (φ : MvPolynomial J F) :
    MvPolynomial.eval y (MvPolynomial.bind₁ h φ) =
      MvPolynomial.eval (fun j => MvPolynomial.eval y (h j)) φ :=
  MvPolynomial.eval₂Hom_bind₁ _ _ _ _

/-- A family of values computable with cost at most `c`. -/
def CompV (I O : Type) (v : O → (I → F) → F) (c : ℕ) : Prop :=
  ∃ g : O → MvPolynomial I F, Comp I O g c ∧ ∀ o y, MvPolynomial.eval y (g o) = v o y

lemma CompV.empty (I : Type) : CompV (F := F) I Empty (fun o => o.elim) 0 :=
  ⟨fun o => o.elim, Comp.empty I, fun o => o.elim⟩

lemma CompV.stage {I J O A L : Type} [Fintype A] {v : J → (I → F) → F} {c₀ c₁ : ℕ}
    (h₀ : CompV I J v c₀) {f : O → MvPolynomial L F} (h₁ : Comp L O f c₁)
    (s : A → L → Src I J) :
    CompV I (A × O)
      (fun x y => MvPolynomial.eval (fun l => srcVal y (fun j => v j y) (s x.1 l)) (f x.2))
      (c₀ + Fintype.card A * c₁) := by
  obtain ⟨g, hg, hv⟩ := h₀
  refine ⟨_, Comp.stageSubst hg h₁ s, fun x y => ?_⟩
  simp only [eval_bind₁', eval_srcPoly, hv]

/-- The schoolbook algorithm: `n³` products and `n³` additions. -/
lemma naive (n : ℕ) :
    ∃ P : MatrixAlgorithm F n n n, ComputesFormally P ∧ P.cost ≤ 2 * n ^ 3 := by
  have h1 := Comp.stageSubst (Comp.empty (F := F) (MatrixInput n n n)) Comp.mul2
    (fun (x : (Fin n × Fin n) × Fin n) =>
      ![Src.inp (Sum.inl (x.1.1, x.2)), Src.inp (Sum.inr (x.2, x.1.2))])
  have h2 := Comp.stageSubst h1 (Comp.sumInputs n id)
    (fun (x : Fin n × Fin n) (j : Fin n) => Src.reg ((x, j), ()))
  obtain ⟨r, p, out, hp, hc⟩ := h2
  refine ⟨⟨r, p, fun i k => out ((i, k), ())⟩, fun i k => ?_, ?_⟩
  · show programPoly p (out ((i, k), ())) = _
    rw [hp]
    simp [srcPoly, MvPolynomial.bind₁_X_right, map_sum, map_mul]
  · show p.cost ≤ _
    refine hc.trans (le_of_eq ?_)
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring

/-- Registers holding neither a constant nor a variable each cost a gate. -/
lemma card_le_cost {I : Type} : ∀ {r : ℕ} (p : Program F I r) (T : Finset (Fin r)),
    (∀ a ∈ T, (∀ z, programPoly p a ≠ MvPolynomial.C z) ∧
      (∀ v, programPoly p a ≠ MvPolynomial.X v)) →
    T.card ≤ p.cost
  | 0, .nil, T, _ => by simp [Finset.eq_empty_of_isEmpty T]
  | _ + 1, .step p g, T, hT => by
    classical
    let T' : Finset (Fin _) := Finset.univ.filter (fun a => a.succ ∈ T)
    have ih := card_le_cost p T' (fun a ha => hT a.succ (Finset.mem_filter.mp ha).2)
    show T.card ≤ p.cost + g.cost
    have hsub : T ⊆ insert 0 (T'.map (Fin.succEmb _)) := by
      intro a ha
      rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨b, rfl⟩
      · exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨b, ?_, rfl⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
    by_cases h0 : (0 : Fin _) ∈ T
    · have hg : g.cost = 1 := by
        obtain ⟨hz, hv⟩ := hT 0 h0
        cases g with
        | constant z => exact (hz z rfl).elim
        | input v => exact (hv v rfl).elim
        | add _ _ => rfl
        | sub _ _ => rfl
        | mul _ _ => rfl
      calc T.card ≤ (insert 0 (T'.map (Fin.succEmb _))).card := Finset.card_le_card hsub
        _ ≤ (T'.map (Fin.succEmb _)).card + 1 := Finset.card_insert_le _ _
        _ = T'.card + 1 := by rw [Finset.card_map]
        _ ≤ p.cost + g.cost := by omega
    · have hsub' : T ⊆ T'.map (Fin.succEmb _) := by
        intro a ha
        have := hsub ha
        rcases Finset.mem_insert.mp this with h | h
        · subst h; exact absurd ha h0
        · exact h
      calc T.card ≤ (T'.map (Fin.succEmb _)).card := Finset.card_le_card hsub'
        _ = T'.card := by rw [Finset.card_map]
        _ ≤ p.cost + g.cost := by omega

lemma matmul_lower (n : ℕ) (hn : 1 ≤ n) (P : MatrixAlgorithm F n n n)
    (hP : ComputesFormally P) : n * n ≤ P.cost := by
  classical
  let Q : Fin n → Fin n → MvPolynomial (MatrixInput n n n) F := fun i k =>
    ∑ j : Fin n, MvPolynomial.X (Sum.inl (i, j)) * MvPolynomial.X (Sum.inr (j, k))
  let z0 : Fin n := ⟨0, hn⟩
  let e : Fin n → Fin n → MatrixInput n n n → F := fun i k v =>
    if v = Sum.inl (i, z0) ∨ v = Sum.inr (z0, k) then 1 else 0
  have hQe : ∀ i k i' k', MvPolynomial.eval (e i k) (Q i' k') =
      if i' = i ∧ k' = k then 1 else 0 := by
    intro i k i' k'
    simp only [Q, map_sum, map_mul, MvPolynomial.eval_X]
    rw [Finset.sum_eq_single z0]
    · by_cases h1 : i' = i <;> by_cases h2 : k' = k <;> simp [e, h1, h2]
    · intro j _ hj
      simp [e, hj]
    · simp
  have hQ0 : ∀ i k, MvPolynomial.eval (fun _ => (0 : F)) (Q i k) = 0 := by
    intro i k
    simp [Q]
  have hQv : ∀ i k v, MvPolynomial.eval (fun w => if w = v then (1 : F) else 0) (Q i k) = 0 := by
    intro i k v
    simp only [Q, map_sum, map_mul, MvPolynomial.eval_X]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    by_cases h : Sum.inl (i, j) = v
    · subst h; simp
    · simp [h]
  have hout : ∀ i k, programPoly P.program (P.output i k) = Q i k := fun i k => hP i k
  let T := Finset.univ.image (fun x : Fin n × Fin n => P.output x.1 x.2)
  have hinj : Function.Injective (fun x : Fin n × Fin n => P.output x.1 x.2) := by
    intro x x' hx
    have h1 : Q x.1 x.2 = Q x'.1 x'.2 := by
      rw [← hout, ← hout]; exact congrArg _ hx
    have h2 := congrArg (MvPolynomial.eval (e x.1 x.2)) h1
    rw [hQe, hQe] at h2
    simp only [and_self, if_true] at h2
    by_cases h3 : x'.1 = x.1 ∧ x'.2 = x.2
    · exact Prod.ext h3.1.symm h3.2.symm
    · rw [if_neg h3] at h2; exact absurd h2 one_ne_zero
  have hT : T.card = n * n := by
    rw [Finset.card_image_of_injective _ hinj]; simp
  have := card_le_cost P.program T (by
    intro a ha
    obtain ⟨⟨i, k⟩, _, rfl⟩ := Finset.mem_image.mp ha
    refine ⟨fun z hz => ?_, fun v hv => ?_⟩
    · have h1 := congrArg (MvPolynomial.eval (e i k)) hz
      have h2 := congrArg (MvPolynomial.eval (fun _ => (0 : F))) hz
      simp only [hout, hQe, hQ0, MvPolynomial.eval_C, and_self, if_true] at h1 h2
      rw [← h2] at h1; exact one_ne_zero h1
    · have h1 := congrArg (MvPolynomial.eval (fun w => if w = v then (1 : F) else 0)) hv
      simp only [hout, hQv, MvPolynomial.eval_X, if_true] at h1
      exact zero_ne_one h1)
  rw [hT] at this
  exact this

lemma admissible_ge_two {τ : ℝ} (h : FormalAdmissibleExponent F τ) : 2 ≤ τ := by
  by_contra hlt
  push_neg at hlt
  set δ := (2 - τ) / 2 with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  obtain ⟨C, hC, hP⟩ := h δ hδpos
  obtain ⟨N, hN⟩ := exists_nat_gt (C ^ (1 / δ))
  obtain ⟨P, hPf, hPc⟩ := hP (N + 1) (by omega)
  have hlow := matmul_lower (N + 1) (by omega) P hPf
  set m : ℝ := ((N + 1 : ℕ) : ℝ) with hm
  have hm1 : 1 ≤ m := by rw [hm]; exact_mod_cast (by omega : 1 ≤ N + 1)
  have hm0 : 0 < m := by linarith
  have h1 : m ^ (2 : ℝ) ≤ C * m ^ (τ + δ) := by
    have : m ^ (2 : ℝ) = (((N + 1) * (N + 1) : ℕ) : ℝ) := by
      rw [Real.rpow_two, hm]; push_cast; ring
    rw [this]
    exact le_trans (by exact_mod_cast hlow) hPc
  have h2 : m ^ (2 : ℝ) = m ^ (τ + δ) * m ^ δ := by
    rw [← Real.rpow_add hm0]; congr 1; rw [hδ]; ring
  have hpos : 0 < m ^ (τ + δ) := Real.rpow_pos_of_pos hm0 _
  have h3 : m ^ δ ≤ C := by
    rw [h2] at h1
    by_contra h4
    push_neg at h4
    have := mul_lt_mul_of_pos_left h4 hpos
    linarith
  have h4 : C < m ^ δ := by
    calc C = (C ^ (1 / δ)) ^ δ := by
          rw [← Real.rpow_mul hC.le, one_div_mul_cancel hδpos.ne', Real.rpow_one]
      _ < m ^ δ := by
        apply Real.rpow_lt_rpow (Real.rpow_nonneg hC.le _) _ hδpos
        rw [hm]; push_cast; linarith
  linarith

lemma three_admissible : FormalAdmissibleExponent F 3 := by
  intro ε hε
  refine ⟨2, by norm_num, fun n hn => ?_⟩
  obtain ⟨P, hPf, hPc⟩ := naive (F := F) n
  refine ⟨P, hPf, ?_⟩
  have h1 : (P.cost : ℝ) ≤ 2 * (n : ℝ) ^ 3 := by exact_mod_cast hPc
  have h2 : (n : ℝ) ^ (3 : ℕ) ≤ (n : ℝ) ^ ((3 : ℝ) + ε) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
    push_cast; linarith
  linarith

lemma omega_ge_two : 2 ≤ omegaAlg F :=
  le_csInf ⟨3, three_admissible⟩ (fun τ hτ => admissible_ge_two hτ)

lemma exists_admissible_lt (δ : ℝ) (hδ : 0 < δ) :
    ∃ τ, FormalAdmissibleExponent F τ ∧ τ < omegaAlg F + δ := by
  obtain ⟨τ, hτ, hlt⟩ := exists_lt_of_csInf_lt (s := {τ : ℝ | FormalAdmissibleExponent F τ})
    ⟨3, three_admissible⟩ (lt_add_of_pos_right (omegaAlg F) hδ)
  exact ⟨τ, hτ, hlt⟩


lemma CompV.congr {I O : Type} {v v' : O → (I → F) → F} {c : ℕ} (h : CompV I O v c)
    (hv : ∀ o y, v o y = v' o y) : CompV I O v' c := by
  obtain ⟨g, hg, hgv⟩ := h
  exact ⟨g, hg, fun o y => (hgv o y).trans (hv o y)⟩

lemma CompV.reindex {I O O' : Type} {v : O → (I → F) → F} {c : ℕ} (h : CompV I O v c)
    (k : O' → O) : CompV I O' (fun o => v (k o)) c := by
  obtain ⟨g, hg, hgv⟩ := h
  exact ⟨fun o => g (k o), hg.reindex k, fun o y => hgv (k o) y⟩

lemma CompV.mono {I O : Type} {v : O → (I → F) → F} {c c' : ℕ} (h : CompV I O v c)
    (hc : c ≤ c') : CompV I O v c' := by
  obtain ⟨g, hg, hgv⟩ := h
  exact ⟨g, hg.mono hc, hgv⟩

lemma sum_fin_blocks (k : ℕ) (G : ℕ → F) : ∀ q : ℕ,
    ∑ b : Fin q, ∑ s : Fin k, G (b.val * k + s.val) = ∑ a ∈ Finset.range (q * k), G a
  | 0 => by simp
  | q + 1 => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [sum_fin_blocks k G q, Nat.succ_mul, Finset.sum_range_add,
      Fin.sum_univ_eq_sum_range (fun s => G (q * k + s)) k]

lemma sum_blocks (n k q : ℕ) (hq : n ≤ q * k) (G : ℕ → F) (hG : ∀ a, n ≤ a → G a = 0) :
    ∑ b : Fin q, ∑ s : Fin k, G (b.val * k + s.val) = ∑ m : Fin n, G m.val := by
  rw [sum_fin_blocks, Fin.sum_univ_eq_sum_range G n]
  symm
  apply Finset.sum_subset (Finset.range_subset_range.mpr hq)
  intro a _ ha
  exact hG a (by simpa using ha)

/-- Global inputs: entries of `M`, `U`, `V`. -/
abbrev GIn (n k : ℕ) : Type := (Fin n × Fin n) ⊕ (Fin n × Fin k) ⊕ (Fin n × Fin k)

def srcM {n k : ℕ} {J : Type} (a b : ℕ) : Src (GIn n k) J :=
  if h : a < n ∧ b < n then .inp (Sum.inl (⟨a, h.1⟩, ⟨b, h.2⟩)) else .zero

def srcU {n k : ℕ} {J : Type} (a : ℕ) (l : Fin k) : Src (GIn n k) J :=
  if h : a < n then .inp (Sum.inr (Sum.inl (⟨a, h⟩, l))) else .zero

def srcV {n k : ℕ} {J : Type} (a : ℕ) (l : Fin k) : Src (GIn n k) J :=
  if h : a < n then .inp (Sum.inr (Sum.inr (⟨a, h⟩, l))) else .zero

def valM {n k : ℕ} (y : GIn n k → F) (a b : ℕ) : F :=
  if h : a < n ∧ b < n then y (Sum.inl (⟨a, h.1⟩, ⟨b, h.2⟩)) else 0

def valU {n k : ℕ} (y : GIn n k → F) (a : ℕ) (l : Fin k) : F :=
  if h : a < n then y (Sum.inr (Sum.inl (⟨a, h⟩, l))) else 0

def valV {n k : ℕ} (y : GIn n k → F) (a : ℕ) (l : Fin k) : F :=
  if h : a < n then y (Sum.inr (Sum.inr (⟨a, h⟩, l))) else 0

lemma srcVal_srcM {n k : ℕ} {J : Type} (y : GIn n k → F) (w : J → F) (a b : ℕ) :
    srcVal y w (srcM (n := n) (k := k) a b) = valM y a b := by
  unfold srcM valM; split_ifs <;> rfl

lemma srcVal_srcU {n k : ℕ} {J : Type} (y : GIn n k → F) (w : J → F) (a : ℕ) (l : Fin k) :
    srcVal y w (srcU (n := n) a l) = valU y a l := by
  unfold srcU valU; split_ifs <;> rfl

lemma srcVal_srcV {n k : ℕ} {J : Type} (y : GIn n k → F) (w : J → F) (a : ℕ) (l : Fin k) :
    srcVal y w (srcV (n := n) a l) = valV y a l := by
  unfold srcV valV; split_ifs <;> rfl

/-- The block algorithm for `M + U (Vᵀ M)` from a `k × k` multiplication program. -/
lemma block (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (Ck : ℕ)
    (hmm : Comp (F := F) (MatrixInput k k k) (Fin k × Fin k)
      (fun o => ∑ j : Fin k, MvPolynomial.X (Sum.inl (o.1, j)) *
        MvPolynomial.X (Sum.inr (j, o.2))) Ck) :
    CompV (F := F) (GIn n k) (Fin n × Fin n)
      (fun o y => y (Sum.inl o) + ∑ l : Fin k, y (Sum.inr (Sum.inl (o.1, l))) *
          ∑ m : Fin n, y (Sum.inr (Sum.inr (m, l))) * y (Sum.inl (m, o.2)))
      (2 * ((n / k + 1) * (n / k + 1)) * Ck + (n / k + 1) * (n / k + 1) * (k * k) + n * n) := by
  have hk0 : 0 < k := hk
  set q := n / k + 1 with hq
  have hnq : n ≤ q * k := by
    have h1 := Nat.div_add_mod' n k
    have h2 := Nat.mod_lt n hk0
    rw [hq, add_mul, one_mul]
    omega
  have hdiv : ∀ i : Fin n, i.val / k < q := by
    intro i
    have := Nat.div_le_div_right (c := k) i.isLt.le
    omega
  -- stage 1: the products of the blocks of `Vᵀ` and `M`
  have s1 := CompV.stage (CompV.empty (F := F) (GIn n k)) hmm
    (fun (x : Fin q × Fin q) => Sum.elim
      (fun p : Fin k × Fin k => srcV (x.1.val * k + p.2.val) p.1)
      (fun p : Fin k × Fin k => srcM (x.1.val * k + p.1.val) (x.2.val * k + p.2.val)))
  have s1' := s1.congr (v' := fun (x : (Fin q × Fin q) × (Fin k × Fin k)) y =>
      ∑ s : Fin k, valV y (x.1.1.val * k + s.val) x.2.1 *
        valM y (x.1.1.val * k + s.val) (x.1.2.val * k + x.2.2.val)) (fun x y => by
    simp only [map_sum, map_mul, MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr,
      srcVal_srcV, srcVal_srcM])
  -- stage 2: summing the block products gives `Vᵀ M`
  have s2 := CompV.stage s1' (Comp.sumInputs (F := F) q id)
    (fun (x : Fin k × (Fin q × Fin k)) (b : Fin q) => Src.reg ((b, x.2.1), (x.1, x.2.2)))
  have s2' := s2.congr (v' := fun (x : (Fin k × (Fin q × Fin k)) × Unit) y =>
      ∑ b : Fin q, ∑ s : Fin k, valV y (b.val * k + s.val) x.1.1 *
        valM y (b.val * k + s.val) (x.1.2.1.val * k + x.1.2.2.val)) (fun x y => by
    simp only [map_sum, MvPolynomial.eval_X, srcVal_reg, id])
  -- stage 3: the products of the blocks of `U` and `Vᵀ M`
  have s3 := CompV.stage s2' hmm
    (fun (x : Fin q × Fin q) => Sum.elim
      (fun p : Fin k × Fin k => srcU (x.1.val * k + p.1.val) p.2)
      (fun p : Fin k × Fin k => Src.reg ((p.1, (x.2, p.2)), ())))
  have s3' := s3.congr (v' := fun (x : (Fin q × Fin q) × (Fin k × Fin k)) y =>
      ∑ l : Fin k, valU y (x.1.1.val * k + x.2.1.val) l *
        ∑ b : Fin q, ∑ s : Fin k, valV y (b.val * k + s.val) l *
          valM y (b.val * k + s.val) (x.1.2.val * k + x.2.2.val)) (fun x y => by
    simp only [map_sum, map_mul, MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr,
      srcVal_srcU, srcVal_reg])
  -- stage 4: add `M`
  have s4 := CompV.stage s3' (Comp.add2 (F := F))
    (fun (x : Fin n × Fin n) => ![Src.inp (Sum.inl x),
      Src.reg ((⟨x.1.val / k, hdiv x.1⟩, ⟨x.2.val / k, hdiv x.2⟩),
        (⟨x.1.val % k, Nat.mod_lt _ hk0⟩, ⟨x.2.val % k, Nat.mod_lt _ hk0⟩))])
  refine ((s4.reindex (fun o => (o, ()))).congr (fun o y => ?_)).mono ?_
  · obtain ⟨i, j⟩ := o
    simp only [map_add, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, srcVal_inp, srcVal_reg]
    rw [Nat.div_add_mod' i.val k, Nat.div_add_mod' j.val k]
    congr 1
    refine Finset.sum_congr rfl (fun l _ => ?_)
    have hG := sum_blocks (F := F) n k q hnq (fun a => valV y a l * valM y a j.val)
      (fun a ha => by simp [valV, show ¬ a < n from by omega])
    rw [hG]
    congr 1
    · simp [valU]
    · refine Finset.sum_congr rfl (fun m _ => ?_)
      simp [valV, valM]
  · simp only [Fintype.card_prod, Fintype.card_fin]
    apply le_of_eq
    ring

end P2M_de3d2923

theorem solution (F : Type*) [Field F] [Fintype F] (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n k : ℕ, 1 ≤ k → k ≤ n →
      ∃ (r : ℕ)
        (p : OAI.MatrixMultiplication.Arithmetic.Program F
          ((Fin n × Fin n) ⊕ (Fin n × Fin k) ⊕ (Fin n × Fin k)) r)
        (out : Fin n → Fin n → Fin r),
        (∀ (M : Matrix (Fin n) (Fin n) F) (U V : Matrix (Fin n) (Fin k) F) (i j : Fin n),
          p.eval (Sum.elim (fun a => M a.1 a.2) (Sum.elim (fun b => U b.1 b.2) (fun c => V c.1 c.2)))
              (out i j) = (((1 : Matrix (Fin n) (Fin n) F) + U * Vᵀ) * M) i j) ∧
        (p.cost : ℝ) ≤ C * (n : ℝ) ^ 2 * (k : ℝ) ^ (omegaAlg F - 2 + ε) := by
  obtain ⟨τ, hτ, hτlt⟩ := P2M_de3d2923.exists_admissible_lt (F := F) (ε / 2) (by linarith)
  have hω := P2M_de3d2923.omega_ge_two (F := F)
  obtain ⟨C₁, hC₁, hprog⟩ := hτ (ε / 2) (by linarith)
  refine ⟨8 * C₁ + 5, by linarith, fun n k hk hkn => ?_⟩
  obtain ⟨P, hPf, hPc⟩ := hprog k hk
  have hmm : P2M_de3d2923.Comp (F := F) (OAI.MatrixMultiplication.Arithmetic.MatrixInput k k k)
      (Fin k × Fin k) (fun o => ∑ j : Fin k, MvPolynomial.X (Sum.inl (o.1, j)) *
        MvPolynomial.X (Sum.inr (j, o.2))) P.cost :=
    ⟨P.registers, P.program, fun o => P.output o.1 o.2, fun o => hPf o.1 o.2, le_rfl⟩
  obtain ⟨g, ⟨r, p, out, hp, hc⟩, hv⟩ := P2M_de3d2923.block n k hk hkn P.cost hmm
  refine ⟨r, p, fun i j => out (i, j), ?_, ?_⟩
  · intro M U V i j
    rw [P2M_de3d2923.eval_eq_poly, hp, hv]
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.add_apply, Matrix.mul_apply]
    simp [Matrix.mul_apply, Matrix.transpose_apply]
  · have hK1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hN1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_trans hk hkn)
    set E := (k : ℝ) ^ (omegaAlg F - 2 + ε) with hE
    have hE1 : 1 ≤ E := Real.one_le_rpow hK1 (by linarith)
    have hsplit : (k : ℝ) ^ (τ + ε / 2) = (k : ℝ) ^ (2 : ℝ) * (k : ℝ) ^ (τ + ε / 2 - 2) := by
      rw [← Real.rpow_add (by linarith)]; congr 1; ring
    have hle : (k : ℝ) ^ (τ + ε / 2 - 2) ≤ E :=
      Real.rpow_le_rpow_of_exponent_le hK1 (by linarith)
    have hCk : (P.cost : ℝ) ≤ C₁ * (k : ℝ) ^ 2 * E := by
      calc (P.cost : ℝ) ≤ C₁ * (k : ℝ) ^ (τ + ε / 2) := hPc
        _ = C₁ * ((k : ℝ) ^ 2 * (k : ℝ) ^ (τ + ε / 2 - 2)) := by rw [hsplit, Real.rpow_two]
        _ ≤ C₁ * ((k : ℝ) ^ 2 * E) := by gcongr
        _ = C₁ * (k : ℝ) ^ 2 * E := by ring
    have hqk : ((n / k + 1 : ℕ) : ℝ) * k ≤ 2 * n := by
      have h1 := Nat.div_mul_le_self n k
      have : (n / k + 1) * k ≤ 2 * n := by rw [add_mul, one_mul]; omega
      exact_mod_cast this
    set Q : ℝ := ((n / k + 1 : ℕ) : ℝ) with hQ
    have hcost : (p.cost : ℝ) ≤ 2 * (Q * Q) * P.cost + Q * Q * ((k : ℝ) * k) + (n : ℝ) * n := by
      rw [hQ]; exact_mod_cast hc
    have hQK0 : 0 ≤ Q * k := by positivity
    have hsq : (Q * k) ^ 2 ≤ (2 * (n : ℝ)) ^ 2 := pow_le_pow_left₀ hQK0 hqk 2
    have hN2E : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 * E := by nlinarith [sq_nonneg (n : ℝ)]
    calc (p.cost : ℝ) ≤ 2 * (Q * Q) * P.cost + Q * Q * ((k : ℝ) * k) + (n : ℝ) * n := hcost
      _ ≤ 2 * (Q * Q) * (C₁ * (k : ℝ) ^ 2 * E) + Q * Q * ((k : ℝ) * k) + (n : ℝ) * n := by
          gcongr
      _ = 2 * C₁ * E * (Q * k) ^ 2 + (Q * k) ^ 2 + (n : ℝ) ^ 2 := by ring
      _ ≤ 2 * C₁ * E * (2 * (n : ℝ)) ^ 2 + (2 * (n : ℝ)) ^ 2 + (n : ℝ) ^ 2 := by gcongr
      _ = 8 * C₁ * (n : ℝ) ^ 2 * E + 5 * (n : ℝ) ^ 2 := by ring
      _ ≤ 8 * C₁ * (n : ℝ) ^ 2 * E + 5 * ((n : ℝ) ^ 2 * E) := by gcongr
      _ = (8 * C₁ + 5) * (n : ℝ) ^ 2 * E := by ring

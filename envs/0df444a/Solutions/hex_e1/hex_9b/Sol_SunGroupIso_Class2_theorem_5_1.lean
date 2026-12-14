-- Prove2me | solution 1 for SunGroupIso.Class2.theorem_5_1
-- status  : ACCEPTED   (disprove)
-- author  : @kaiyue
-- created : 2026-12-14T16:25:18.308422+00:00
-- url     : https://prove2.me/submissions/d0f9167d-5b3e-4a95-b08b-f3844f959000

import Mathlib
import Definitions.hex_f4.hex_bc.Def_GroupIsoPoly_encPair
import Definitions.hex_08.hex_69.Def_HMBinPacking_OutputsWithin
import Definitions.hex_f7.hex_f5.Def_SunGroupIso_Class2_Restriction

set_option autoImplicit false

open scoped Classical commutatorElement

namespace TMLenAux

open Turing

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

/-- Number of push/pop nodes of a statement (an upper bound on the stack-length change). -/
def sz : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => sz q + 1
  | .peek _ _ q => sz q
  | .pop _ _ q => sz q + 1
  | .load _ q => sz q
  | .branch _ q₁ q₂ => sz q₁ + sz q₂
  | .goto _ => 0
  | .halt => 0

theorem stepAux_len (q : TM2.Stmt Γ Λ σ) : ∀ (v : σ) (S : ∀ k, List (Γ k)) (k : K),
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + sz q ∧
    (S k).length ≤ ((TM2.stepAux q v S).stk k).length + sz q := by
  induction q with
  | push k' f q ih =>
    intro v S k
    simp only [TM2.stepAux, sz]
    obtain ⟨h1, h2⟩ := ih v (Function.update S k' (f v :: S k')) k
    have h3 : (Function.update S k' (f v :: S k') k).length ≤ (S k).length + 1 ∧
        (S k).length ≤ (Function.update S k' (f v :: S k') k).length := by
      by_cases h : k = k'
      · subst h; simp
      · rw [Function.update_of_ne h]; simp
    omega
  | peek k' f q ih => intro v S k; simp only [TM2.stepAux, sz]; exact ih _ S k
  | pop k' f q ih =>
    intro v S k
    simp only [TM2.stepAux, sz]
    obtain ⟨h1, h2⟩ := ih (f v (S k').head?) (Function.update S k' (S k').tail) k
    have h3 : (Function.update S k' (S k').tail k).length ≤ (S k).length ∧
        (S k).length ≤ (Function.update S k' (S k').tail k).length + 1 := by
      by_cases h : k = k'
      · subst h; simp; omega
      · rw [Function.update_of_ne h]; simp
    omega
  | load a q ih => intro v S k; simp only [TM2.stepAux, sz]; exact ih _ S k
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro v S k
    simp only [TM2.stepAux, sz]
    cases f v
    · simp only [cond_false]; have := ih₂ v S k; omega
    · simp only [cond_true]; have := ih₁ v S k; omega
  | goto f => intro v S k; simp [TM2.stepAux, sz]
  | halt => intro v S k; simp [TM2.stepAux, sz]

theorem step_len (tm : FinTM2) :
    ∀ (c c' : tm.Cfg), tm.step c = some c' → ∀ k,
      (c'.stk k).length ≤ (c.stk k).length + (@Finset.univ _ tm.ΛFin).sum (fun l => sz (tm.m l)) ∧
      (c.stk k).length ≤ (c'.stk k).length + (@Finset.univ _ tm.ΛFin).sum (fun l => sz (tm.m l)) := by
  let _ := tm.ΛFin
  rintro ⟨l, v, S⟩ c' h k
  cases l with
  | none => simp [FinTM2.step, TM2.step] at h
  | some l =>
    simp only [FinTM2.step, TM2.step] at h
    have h' : TM2.stepAux (tm.m l) v S = c' := Option.some.inj h
    subst h'
    have hle : sz (tm.m l) ≤ ∑ l', sz (tm.m l') :=
      Finset.single_le_sum (f := fun l' => sz (tm.m l')) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
    have := stepAux_len (tm.m l) v S k
    dsimp only
    constructor <;> omega

theorem iter_none (tm : FinTM2) (n : ℕ) : (flip bind tm.step)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

theorem iter_len (tm : FinTM2) (B : ℕ)
    (hB : ∀ c c' : tm.Cfg, tm.step c = some c' → ∀ k,
      (c'.stk k).length ≤ (c.stk k).length + B ∧ (c.stk k).length ≤ (c'.stk k).length + B) :
    ∀ (n : ℕ) (c c' : tm.Cfg), (flip bind tm.step)^[n] (some c) = some c' → ∀ k,
      (c'.stk k).length ≤ (c.stk k).length + n * B ∧ (c.stk k).length ≤ (c'.stk k).length + n * B := by
  intro n
  induction n with
  | zero => intro c c' h k; simp at h; subst h; simp
  | succ n ih =>
    intro c c' h k
    rw [Function.iterate_succ_apply] at h
    change (flip bind tm.step)^[n] (tm.step c) = some c' at h
    cases hc : tm.step c with
    | none => rw [hc, iter_none] at h; exact absurd h (by simp)
    | some c₁ =>
      rw [hc] at h
      have h1 := hB c c₁ hc k
      have h2 := ih c₁ c' h k
      have e : (n + 1) * B = n * B + B := by ring
      rw [e]
      generalize n * B = X at *
      omega

theorem initList_len (tm : FinTM2) (s : List (tm.Γ tm.k₀)) :
    ((initList tm s).stk tm.k₀).length = s.length := by
  simp [initList]

theorem haltList_len (tm : FinTM2) (s : List (tm.Γ tm.k₁)) (k : tm.K) :
    ((haltList tm s).stk k).length ≤ s.length := by
  simp only [haltList]
  split_ifs with h
  · subst h; simp
  · simp

theorem outputs_len (M : Turing.TM2ComputableAux Bool Bool) : ∃ B : ℕ, ∀ (inp out : List Bool) (t : ℕ),
    HMBinPacking.OutputsWithin M inp out t → inp.length ≤ out.length + t * B := by
  refine ⟨(@Finset.univ _ M.tm.ΛFin).sum (fun l => sz (M.tm.m l)), ?_⟩
  rintro inp out t ⟨h⟩
  have hev := h.evals_in_steps
  have hst := h.steps_le_m
  simp only [Option.map_some] at hev
  have hiter := (iter_len M.tm _ (step_len M.tm) h.steps _ _ hev M.tm.k₀).2
  rw [initList_len, List.length_map] at hiter
  have hh := haltList_len M.tm (out.map M.outputAlphabet.symm) M.tm.k₀
  rw [List.length_map] at hh
  have hm : h.steps * (@Finset.univ _ M.tm.ΛFin).sum (fun l => sz (M.tm.m l)) ≤
      t * (@Finset.univ _ M.tm.ΛFin).sum (fun l => sz (M.tm.m l)) := Nat.mul_le_mul_right _ hst
  omega

theorem len_flatten_ge : ∀ (L : List (List Bool)), (∀ x ∈ L, x ≠ []) → L.length ≤ L.flatten.length
  | [], _ => by simp
  | x :: L, h => by
    have h1 := len_flatten_ge L (fun y hy => h y (by simp [hy]))
    have h2 : x ≠ [] := h x (by simp)
    have h3 : 0 < x.length := List.length_pos_of_ne_nil h2
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    omega

end TMLenAux

namespace E19Aux

open SunGroupIso.Class2

theorem decomp_one {Q : Type} [Group Q] (A : Subgroup Q) (z : Q) (hz : z ∈ A)
    (hA : ∀ a ∈ A, ∃ m < orderOf z, a = z ^ m) : DecompWith A (fun _ : Fin 1 => z) ⊥ := by
  refine ⟨fun _ => hz, bot_le, ?_⟩
  intro a ha
  obtain ⟨m, hm, rfl⟩ := hA a ha
  refine ⟨(fun _ => m, 1), ⟨fun _ => hm, Subgroup.one_mem _, by simp [prodPow]⟩, ?_⟩
  rintro ⟨m', b⟩ ⟨hm', hb, heq⟩
  rw [Subgroup.mem_bot] at hb
  subst hb
  simp only [prodPow, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one] at heq
  have hinj : m' 0 = m := pow_injOn_Iio_orderOf (hm' 0) hm heq.symm
  refine Prod.ext (funext fun i => ?_) rfl
  rw [Subsingleton.elim i 0]
  exact hinj

theorem decomp_triv {Q : Type} [Group Q] (A : Subgroup Q) {k : ℕ} (x : Fin k → Q)
    (hx : ∀ i, x i = 1) : DecompWith A x A := by
  refine ⟨fun i => by rw [hx i]; exact A.one_mem, le_refl _, ?_⟩
  intro a ha
  have hp : ∀ m : Fin k → ℕ, prodPow x m = 1 := by
    intro m
    simp [prodPow, hx]
  refine ⟨(fun _ => 0, a), ⟨fun i => by rw [hx i, orderOf_one]; exact Nat.one_pos, ha,
    by rw [hp, one_mul]⟩, ?_⟩
  rintro ⟨m', b⟩ ⟨hm', hb, heq⟩
  rw [hp, one_mul] at heq
  refine Prod.ext (funext fun i => ?_) heq.symm
  have h1 : m' i < 1 := by simpa [hx i] using hm' i
  show m' i = 0
  omega

/-- The restriction `(z, Y, g, F, ρ) = ((r²), ⊥, (1, …, 1), D₄, 0)` with `γ` trivial generators. -/
noncomputable def rrD (γ : ℕ) : Restriction (DihedralGroup 4) 2 1 γ 1 3 :=
  ⟨fun _ => DihedralGroup.r 2, ⊥, fun _ => 1, ⊤, 0⟩

theorem hsq : ∀ a c : DihedralGroup 4, c * (a * a) = (a * a) * c := by decide

theorem hcen : ∀ a : DihedralGroup 4, (∀ g : DihedralGroup 4, g * a = a * g) →
    a = 1 ∨ a = DihedralGroup.r 2 := by decide

theorem hr2c : ∀ g : DihedralGroup 4, g * DihedralGroup.r 2 = DihedralGroup.r 2 * g := by decide

theorem hcomm : ∀ x y : DihedralGroup 4, x * y * x⁻¹ * y⁻¹ = 1 ∨
    x * y * x⁻¹ * y⁻¹ = DihedralGroup.r 2 := by decide

theorem hnc : DihedralGroup.r 1 * DihedralGroup.sr 0 ≠
    DihedralGroup.sr 0 * (DihedralGroup.r 1 : DihedralGroup 4) := by decide

theorem hr2sq : (DihedralGroup.r 2 : DihedralGroup 4) * DihedralGroup.r 2 = 1 := by decide

theorem hr2ne : (DihedralGroup.r 2 : DihedralGroup 4) ≠ 1 := by decide

theorem hcard : Nat.card (DihedralGroup 4) = 2 ^ 3 := by
  rw [DihedralGroup.nat_card]
  norm_num

theorem hclass : IsPGroupClass2 2 (DihedralGroup 4) := by
  refine ⟨IsPGroup.of_card hcard, ?_, ⟨_, _, hnc⟩⟩
  rw [commutator_def, Subgroup.commutator_le]
  intro a _ b _
  rw [Subgroup.mem_center_iff, commutatorElement_def]
  intro c
  rcases hcomm a b with h | h
  · rw [h, one_mul, mul_one]
  · rw [h]; exact hr2c c

theorem horder_r2 : orderOf (DihedralGroup.r 2 : DihedralGroup 4) = 2 :=
  orderOf_eq_prime (by rw [pow_two]; exact hr2sq) hr2ne

theorem hres (γ : ℕ) (hγ : 0 < γ) : IsRestriction 2 1 (rrD γ) := by
  refine ⟨by norm_num, hγ, by norm_num, by norm_num, by norm_num, ?_, ?_,
    ⟨⊤, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · -- `Z(D₄) = ⟨r²⟩ ⊕ ⊥`
    refine decomp_one _ _ (Subgroup.mem_center_iff.mpr hr2c) ?_
    intro a ha
    rcases hcen a (Subgroup.mem_center_iff.mp ha) with rfl | rfl
    · exact ⟨0, by rw [horder_r2]; norm_num, (pow_zero _).symm⟩
    · exact ⟨1, by rw [horder_r2]; norm_num, (pow_one _).symm⟩
  · intro y _
    exact le_trans orderOf_le_card (le_of_eq hcard)
  · exact decomp_triv _ _ (fun i => QuotientGroup.mk_one _)
  · intro x _
    show orderOf x ≤ 2 ^ 1
    rw [pow_one]
    apply orderOf_le_of_pow_eq_one two_pos
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_center_iff]
    intro c
    rw [pow_two]
    exact hsq g c
  · intro x _
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    exact ⟨g, rfl, le_trans orderOf_le_card (le_of_eq hcard)⟩
  · show (⊤ : Subgroup (DihedralGroup 4)) = _
    symm
    rw [eq_top_iff]
    intro g _
    exact Subgroup.subset_closure ⟨Subgroup.mem_top _, le_trans orderOf_le_card (le_of_eq hcard)⟩
  · show ((⊤ : Subgroup (DihedralGroup 4)) ⊔ Subgroup.center (DihedralGroup 4)).map
      (qmap (DihedralGroup 4)) = ⊤
    rw [top_sup_eq]
    exact Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)
  · intro x _ _
    rfl
  · intro x _ _
    show Subgroup.closure _ ≤ Subgroup.closure (Set.range (fun _ : Fin 1 => DihedralGroup.r 2))
    rw [Subgroup.closure_le]
    rintro c ⟨y, -, rfl⟩
    rcases hcomm x y with h | h
    · rw [SetLike.mem_coe, commutatorElement_def, h]
      exact Subgroup.one_mem _
    · rw [SetLike.mem_coe, commutatorElement_def, h]
      exact Subgroup.subset_closure ⟨0, rfl⟩
  · intro x _ y _
    show (0 : Fin 1 → ZMod (2 ^ 3)) = 0 + 0
    simp

theorem hRlen {N : ℕ} (e : DihedralGroup 4 ≃ Fin N) (γ : ℕ) :
    γ ≤ (encRestriction e 1 (rrD γ)).length := by
  have hg : γ ≤ (encVec (encElem e) (rrD γ).g).length := by
    unfold encVec encList
    rw [List.length_append]
    refine le_trans ?_ (Nat.le_add_left _ _)
    have := TMLenAux.len_flatten_ge ((List.ofFn (rrD γ).g).map (encElem e)) (by
      intro x hx
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
      simp [encElem, ExponomialAssortment.FPTAS.encodeNat])
    simpa using this
  unfold encRestriction
  simp only [List.length_append] at hg ⊢
  omega

end E19Aux

open SunGroupIso.Class2

open ExponomialAssortment.FPTAS (encodeNat)
open GroupIsoPoly (encPair cayley)

theorem solution : ¬ (∃ M : Turing.TM2ComputableAux Bool Bool, ∃ C : ℕ,
      ∀ (p n N : ℕ) (G H : Type) [Group G] [Group H] [Finite G] [Finite H]
        (eG : G ≃ Fin N) (eH : H ≃ Fin N) {ζ γ κ τ δ : ℕ}
        (r : Restriction G p ζ γ κ τ) (r' : Restriction H p ζ γ κ τ),
        p.Prime → IsPGroupClass2 p G → IsPGroupClass2 p H → Nat.card G = p ^ n → 0 < n →
        IsRestriction p δ r → IsRestriction p δ r' →
        let inp : List Bool := encPair N (cayley eG) (cayley eH) ++ encRestriction eG δ r ++
          encRestriction eH δ r'
        HMBinPacking.OutputsWithin M inp [decide (∃ f : G ≃* H, IsRestrictionIso r r' f)]
          (ppow p (C * max (max ((τ : ℝ) * (n : ℝ) ^ ((7 : ℝ) / 4) * (δ : ℝ) ^ ((7 : ℝ) / 2) *
              Real.log (τ * n + 2)) ((τ : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * (δ : ℝ) ^ 7 *
              Real.log (τ * n + 2))) ((n : ℝ) * ζ)))) := by
  rintro ⟨M, C, H⟩
  obtain ⟨B, hB⟩ := TMLenAux.outputs_len M
  obtain ⟨X, hX⟩ : ∃ X : ℕ, ∀ γ : ℕ, 0 < γ → γ ≤ 1 + X * B :=
    ⟨_, fun γ hγ =>
      le_trans (le_trans (E19Aux.hRlen (Fintype.equivFin (DihedralGroup 4)) γ)
        (by simp only [List.length_append]; omega))
        (hB _ _ _ (@H 2 3 (Fintype.card (DihedralGroup 4)) (DihedralGroup 4) (DihedralGroup 4)
          _ _ _ _ (Fintype.equivFin _) (Fintype.equivFin _) 1 γ 1 3 1 (E19Aux.rrD γ) (E19Aux.rrD γ)
          Nat.prime_two E19Aux.hclass E19Aux.hclass E19Aux.hcard (by norm_num)
          (E19Aux.hres γ hγ) (E19Aux.hres γ hγ)))⟩
  have := hX (X * B + 2) (by omega)
  omega

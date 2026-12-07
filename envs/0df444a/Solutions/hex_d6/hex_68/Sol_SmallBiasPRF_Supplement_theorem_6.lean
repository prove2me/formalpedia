-- Prove2me | solution 1 for SmallBiasPRF.Supplement.theorem_6
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:31:52.24685+00:00
-- url     : https://prove2.me/submissions/aaee77b0-02a3-45b3-b0d3-2d98ad8e36f4
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_23.hex_79.Def_SmallBiasPRF_GeneratesBiasedSpace
import Definitions.hex_56.hex_21.Def_SmallBiasPRF_HasMinRelDist
import Definitions.hex_93.hex_f5.Def_SmallBiasPRF_basicF
import Definitions.hex_27.hex_f3.Def_SmallBiasPRF_KB
import Definitions.hex_f8.hex_4d.Def_SmallBiasPRF_Ftilde
import Theorems.hex_e5.hex_d0.Thm_SmallBiasPRF_lemma_13
import Theorems.hex_73.hex_f2.Thm_SmallBiasPRF_lemma_16

set_option autoImplicit false

open scoped Matrix.Norms.L2Operator Matrix

namespace SB15

open SmallBiasPRF

section bridge
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma nsq (y : ι → ℝ) : ‖(WithLp.toLp 2 y : EuclideanSpace ℝ ι)‖ ^ 2 = y ⬝ᵥ y := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, sq]

lemma bridge2 (A : Matrix ι ι ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ x : ι → ℝ, (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ c ^ 2 * (x ⬝ᵥ x)) : ‖A‖ ≤ c := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc (fun x => ?_)
  have hx := h (WithLp.ofLp x)
  have e1 : ‖x‖ ^ 2 = WithLp.ofLp x ⬝ᵥ WithLp.ofLp x := by
    rw [← nsq]
  have e2 : ‖(Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A x‖ ^ 2
      = (A *ᵥ WithLp.ofLp x) ⬝ᵥ (A *ᵥ WithLp.ofLp x) := by
    rw [← nsq]; rfl
  rw [← e1, ← e2, ← mul_pow] at hx
  exact pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num) |>.1 hx

end bridge

variable {n m₁ : ℕ}

theorem Lambda_abs {α : Type*} (B : Finset α) (S : α → ZMod 3) : |Lambda B S| ≤ 1 := by
  unfold Lambda
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
  have h1 : |∑ ρ : ZMod 3, ∏ a ∈ B, (-1 : ℝ) ^ (S a + ρ).val| ≤ ∑ _ρ : ZMod 3, (1 : ℝ) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun ρ _ => ?_)
    rw [Finset.abs_prod]
    refine le_of_eq (Finset.prod_eq_one fun a _ => ?_)
    rw [abs_pow, abs_neg, abs_one, one_pow]
  have h2 : ∑ _ρ : ZMod 3, (1 : ℝ) = 3 := by
    rw [Finset.sum_const, Finset.card_univ, ZMod.card]; norm_num
  rw [h2] at h1
  linarith

theorem DB_norm (H : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m₁ → ZMod 2))
    (A : Finset (Fin n → ZMod 2)) (B : Finset A) : ‖DB H A B‖ ≤ 1 := by
  unfold DB
  rw [Matrix.l2_opNorm_diagonal]
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro S
  rw [Real.norm_eq_abs, abs_pow]
  have := Lambda_abs B (S : A → ZMod 3)
  exact pow_le_one₀ (abs_nonneg _) this

theorem Qx_mulVec (H : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m₁ → ZMod 2))
    (A : Finset (Fin n → ZMod 2)) (x : Fin m₁) (f : stateSpace H A → ℝ) (S : stateSpace H A) :
    (Qx H A x *ᵥ f) S = (1 / 3 : ℝ) * ∑ ρ : ZMod 3,
      f (S + ρ • (⟨updVec H A x, Submodule.subset_span ⟨x, rfl⟩⟩ : stateSpace H A)) := by
  classical
  set u : stateSpace H A := ⟨updVec H A x, Submodule.subset_span ⟨x, rfl⟩⟩ with hu
  have hQ : ∀ S' : stateSpace H A, Qx H A x S S'
      = (1 / 3 : ℝ) * ∑ ρ : ZMod 3, if S + ρ • u = S' then (1 : ℝ) else 0 := by
    intro S'
    unfold Qx
    congr 1
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun ρ _ => ?_
    have : ((S : A → ZMod 3) + ρ • updVec H A x = (S' : A → ZMod 3)) ↔ S + ρ • u = S' := by
      constructor
      · intro h; exact Subtype.ext h
      · intro h; exact congrArg Subtype.val h
    simp only [this]
  simp only [Matrix.mulVec, dotProduct, hQ]
  simp only [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  simp

theorem Qx_norm (H : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m₁ → ZMod 2))
    (A : Finset (Fin n → ZMod 2)) (x : Fin m₁) : ‖Qx H A x‖ ≤ 1 := by
  classical
  refine bridge2 _ 1 zero_le_one (fun f => ?_)
  set u : stateSpace H A := ⟨updVec H A x, Submodule.subset_span ⟨x, rfl⟩⟩ with hu
  rw [one_pow, one_mul]
  simp only [dotProduct, Qx_mulVec]
  have hpt : ∀ S : stateSpace H A,
      ((1 / 3 : ℝ) * ∑ ρ : ZMod 3, f (S + ρ • u)) * ((1 / 3 : ℝ) * ∑ ρ : ZMod 3, f (S + ρ • u))
        ≤ (1 / 3 : ℝ) * ∑ ρ : ZMod 3, f (S + ρ • u) * f (S + ρ • u) := by
    intro S
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (ZMod 3)))
      (f := fun ρ => f (S + ρ • u))
    rw [Finset.card_univ, ZMod.card] at h
    have h' : (∑ ρ : ZMod 3, f (S + ρ • u)) ^ 2 ≤ 3 * ∑ ρ : ZMod 3, f (S + ρ • u) ^ 2 := by
      exact_mod_cast h
    simp only [sq] at h'
    nlinarith
  refine le_trans (Finset.sum_le_sum fun S _ => hpt S) ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hshift : ∀ ρ : ZMod 3, ∑ S : stateSpace H A, f (S + ρ • u) * f (S + ρ • u)
      = ∑ S : stateSpace H A, f S * f S := by
    intro ρ
    exact Fintype.sum_equiv (Equiv.addRight (ρ • u)) _ _ (fun S => rfl)
  rw [Finset.sum_congr rfl (fun ρ _ => hshift ρ), Finset.sum_const, Finset.card_univ, ZMod.card]
  rw [nsmul_eq_mul]
  push_cast
  linarith [show (1 / 3 : ℝ) * (3 * ∑ S : stateSpace H A, f S * f S)
    = ∑ S : stateSpace H A, f S * f S by ring]

theorem Qavg_norm [NeZero m₁] (H : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m₁ → ZMod 2))
    (A : Finset (Fin n → ZMod 2)) : ‖Qavg H A‖ ≤ 1 := by
  unfold Qavg
  rw [norm_smul, Real.norm_eq_abs, Fintype.card_fin]
  have hm : (0 : ℝ) < m₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m₁)
  rw [abs_of_pos (inv_pos.2 hm)]
  have h1 : ‖∑ x, Qx H A x‖ ≤ ∑ _x : Fin m₁, (1 : ℝ) :=
    le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun x _ => Qx_norm H A x)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
  calc (m₁ : ℝ)⁻¹ * ‖∑ x, Qx H A x‖ ≤ (m₁ : ℝ)⁻¹ * m₁ :=
        mul_le_mul_of_nonneg_left h1 (inv_pos.2 hm).le
    _ = 1 := inv_mul_cancel₀ hm.ne'

end SB15

namespace SB31

open SmallBiasPRF

variable {n m₁ : ℕ}

theorem KBx_norm (H : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m₁ → ZMod 2))
    (A : Finset (Fin n → ZMod 2)) (B : Finset A) (x : Fin m₁) : ‖KBx H A B x‖ ≤ 1 := by
  unfold KBx
  refine le_trans (Matrix.l2_opNorm_mul _ _) ?_
  have h1 := SB15.Qx_norm H A x
  have h2 := SB15.DB_norm H A B
  nlinarith [norm_nonneg (Qx H A x), norm_nonneg (DB H A B)]

theorem KB_avg (H : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m₁ → ZMod 2))
    (A : Finset (Fin n → ZMod 2)) (B : Finset A) :
    ((Fintype.card (Fin m₁) : ℝ)⁻¹) • ∑ x, KBx H A B x = KB H A B := by
  unfold KB KBx Qavg
  rw [← Finset.sum_mul, Matrix.smul_mul]

theorem theta_le : 1 - (1 - (1 / 192 : ℝ)) ^ 2 * (1 - 95 / 96) ≤ 99 / 100 := by norm_num

theorem theta_nonneg : (0 : ℝ) ≤ 1 - (1 - (1 / 192 : ℝ)) ^ 2 * (1 - 95 / 96) := by norm_num

end SB31

namespace SB7
open SmallBiasPRF

open Classical in
lemma map_toReal {K K' : Type*} [Fintype K] (p : PMF K) (f : K → K') (b : K') :
    ((p.map f) b).toReal = ∑ a, if b = f a then (p a).toReal else 0 := by
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> rfl
  · intro a _
    split_ifs
    · exact PMF.apply_ne_top p a
    · simp

lemma pmfExp_map {K K' : Type*} [Fintype K] [Fintype K'] (p : PMF K) (f : K → K')
    (g : K' → ℝ) : pmfExp (p.map f) g = pmfExp p fun a => g (f a) := by
  classical
  unfold pmfExp
  simp only [map_toReal, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma pmfExp_bind {K K' : Type*} [Fintype K] [Fintype K'] (p : PMF K) (q : K → PMF K')
    (g : K' → ℝ) : pmfExp (p.bind q) g = pmfExp p fun a => pmfExp (q a) g := by
  unfold pmfExp
  have h : ∀ b, ((p.bind q) b).toReal = ∑ a, (p a).toReal * ((q a) b).toReal := by
    intro b
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [ENNReal.toReal_mul]
    · intro a _
      exact ENNReal.mul_ne_top (PMF.apply_ne_top p a) (PMF.apply_ne_top (q a) b)
  simp only [h, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

lemma pmfExp_uniform {K : Type*} [Fintype K] [Nonempty K] (g : K → ℝ) :
    pmfExp (PMF.uniformOfFintype K) g = uavg g := by
  unfold pmfExp uavg
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_inv_mul]

lemma uavg_prod {α β : Type*} [Fintype α] [Fintype β] (P : α × β → ℝ) :
    uavg P = uavg fun a => uavg fun b => P (a, b) := by
  unfold uavg
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div, div_div,
    mul_comm]

/-- Expectation under the key law with a pushed-forward uniform selector. -/
lemma key {KE : Type*} [Fintype KE] [Nonempty KE] {m₁ m₂ : ℕ} (sel : KE → Fin m₂ → Fin m₁)
    (g : (Fin m₂ → Fin m₁) × (Fin m₂ → ZMod 3) × (Fin m₂ → ZMod 3) → ℝ) :
    pmfExp (selKeyLaw ((PMF.uniformOfFintype KE).map sel)) g =
      uavg fun κ : KE × (Fin m₂ → ZMod 3) × (Fin m₂ → ZMod 3) => g (sel κ.1, κ.2) := by
  unfold selKeyLaw
  rw [pmfExp_bind, pmfExp_map, pmfExp_uniform, uavg_prod]
  refine congrArg uavg (funext fun ke => ?_)
  rw [pmfExp_map, pmfExp_uniform]

end SB7

namespace SB8
open SmallBiasPRF

open Classical in
/-- Mass of a pushforward of the uniform law. -/
lemma map_toReal {K K' : Type*} [Fintype K] [Nonempty K] (f : K → K') (π : K') :
    ((PMF.uniformOfFintype K).map f π).toReal =
      ∑ k, if π = f k then (Fintype.card K : ℝ)⁻¹ else 0 := by
  classical
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs
    · rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    · rfl
  · intro k _
    split_ifs
    · rw [PMF.uniformOfFintype_apply]
      simp [Fintype.card_ne_zero]
    · simp

lemma pmfExp_map {K K' : Type*} [Fintype K] [Nonempty K] [Fintype K'] (f : K → K')
    (g : K' → ℝ) :
    pmfExp ((PMF.uniformOfFintype K).map f) g = uavg fun k => g (f k) := by
  classical
  unfold pmfExp uavg
  simp only [map_toReal, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [div_eq_inv_mul]

lemma uavg_prod {α β : Type*} [Fintype α] [Fintype β] (P : α × β → ℝ) :
    uavg P = uavg fun a => uavg fun b => P (a, b) := by
  unfold uavg
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div, div_div,
    mul_comm]

lemma abs_uavg_le {α : Type*} [Fintype α] (P : α → ℝ) : |uavg P| ≤ uavg fun a => |P a| := by
  unfold uavg
  rw [abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

lemma tri {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (P : α × β × γ → ℝ) :
    |uavg P| ≤ uavg fun ab : α × β => |uavg fun c => P (ab.1, ab.2, c)| := by
  have h1 : uavg P = uavg fun ab : α × β => uavg fun c => P (ab.1, ab.2, c) := by
    rw [uavg_prod P, uavg_prod (fun ab : α × β => uavg fun c => P (ab.1, ab.2, c))]
    unfold uavg
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    exact uavg_prod (fun bc : β × γ => P (a, bc))
  rw [h1]
  exact abs_uavg_le _

/-- Characterisation of the walk of a key. -/
lemma walk_eq_iff {Ω : Type*} {d k : ℕ} (NB : Ω → Fin d → Ω) (x₁ : Ω) (e : Fin k → Fin d)
    (y : Fin (k + 1) → Ω) :
    walk NB (m := k + 1) x₁ e = y ↔
      x₁ = y 0 ∧ ∀ j : Fin k, NB (y j.castSucc) (e j) = y j.succ := by
  constructor
  · intro h
    have hj : ∀ j : Fin (k + 1), walkAux NB (m := k + 1) x₁ e j.val = y j := fun j => congrFun h j
    refine ⟨hj 0, fun j => ?_⟩
    have h1 := hj j.succ
    have h0 := hj j.castSucc
    have hlt : j.val < k + 1 - 1 := j.isLt
    have : walkAux NB (m := k + 1) x₁ e (j.val + 1) =
        NB (walkAux NB (m := k + 1) x₁ e j.val) (e ⟨j.val, hlt⟩) := by
      show (if h : j.val < k + 1 - 1 then _ else _) = _
      rw [dif_pos hlt]
    rw [← h1]
    show _ = walkAux NB (m := k + 1) x₁ e (j.val + 1)
    rw [this]
    congr 1
    exact h0.symm
  · rintro ⟨h0, hstep⟩
    have key : ∀ (j : ℕ) (hj : j < k + 1), walkAux NB (m := k + 1) x₁ e j = y ⟨j, hj⟩ := by
      intro j
      induction j with
      | zero => intro _; exact h0
      | succ j ih =>
        intro hj
        have hlt : j < k + 1 - 1 := by omega
        have : walkAux NB (m := k + 1) x₁ e (j + 1) =
            NB (walkAux NB (m := k + 1) x₁ e j) (e ⟨j, hlt⟩) := by
          show (if h : j < k + 1 - 1 then _ else _) = _
          rw [dif_pos hlt]
        rw [this, ih (by omega)]
        exact hstep ⟨j, by omega⟩
    funext j
    exact key j.val j.isLt

/-- The uniform key induces the stationary walk law. -/
lemma walk_count {m₁ d k : ℕ} [NeZero m₁] [NeZero d] (NB : Fin m₁ → Fin d → Fin m₁)
    (y : Fin (k + 1) → Fin m₁) :
    (∑ ke : Fin m₁ × (Fin k → Fin d),
        if y = walk NB (m := k + 1) ke.1 ke.2 then
          (Fintype.card (Fin m₁ × (Fin k → Fin d)) : ℝ)⁻¹ else 0) =
      walkLaw NB (k + 1) y := by
  classical
  have hset : (Finset.univ.filter fun ke : Fin m₁ × (Fin k → Fin d) =>
        y = walk NB (m := k + 1) ke.1 ke.2) =
      ({y 0} : Finset (Fin m₁)) ×ˢ Fintype.piFinset (fun j : Fin k =>
        Finset.univ.filter fun e : Fin d => NB (y j.castSucc) e = y j.succ) := by
    ext ⟨x, e⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      Finset.mem_singleton, Fintype.mem_piFinset]
    rw [eq_comm, walk_eq_iff]
  rw [← Finset.sum_filter, Finset.sum_const, hset, Finset.card_product, Finset.card_singleton,
    Fintype.card_piFinset, nsmul_eq_mul, one_mul]
  unfold walkLaw
  rw [Fin.prod_univ_castSucc]
  have hlast : (if h : (Fin.last k).val + 1 < k + 1 then
      adjMatrix NB (y (Fin.last k)) (y ⟨(Fin.last k).val + 1, h⟩) else (1 : ℝ)) = 1 := by
    rw [dif_neg]; simp
  rw [hlast, mul_one]
  have hprod : ∀ j : Fin k, (if h : j.castSucc.val + 1 < k + 1 then
      adjMatrix NB (y j.castSucc) (y ⟨j.castSucc.val + 1, h⟩) else (1 : ℝ)) =
      ((Finset.univ.filter fun e : Fin d => NB (y j.castSucc) e = y j.succ).card : ℝ) / d := by
    intro j
    have h : j.castSucc.val + 1 < k + 1 := by simp
    rw [dif_pos h]
    rfl
  rw [Finset.prod_congr rfl fun j _ => hprod j, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hm : (m₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m₁)
  rw [Nat.cast_prod, Nat.cast_mul, Nat.cast_pow, mul_inv, div_eq_mul_inv]; ring


lemma num (n m₁ : ℕ) : (3 : ℝ) ^ m₁ * (1 / 256 : ℝ) ^ (n + m₁) ≤ (2 : ℝ) ^ (-(2 * (n : ℤ))) := by
  have h1 : (2 : ℝ) ^ (-(2 * (n : ℤ))) = (1 / 4 : ℝ) ^ n := by
    rw [zpow_neg, zpow_mul, zpow_natCast]
    norm_num
    rw [one_div, inv_pow]
  rw [h1, pow_add]
  have h2 : (3 : ℝ) ^ m₁ * ((1 / 256 : ℝ) ^ n * (1 / 256 : ℝ) ^ m₁) =
      (1 / 256 : ℝ) ^ n * (3 / 256 : ℝ) ^ m₁ := by
    rw [show (3 / 256 : ℝ) = 3 * (1 / 256) by norm_num, mul_pow]; ring
  rw [h2]
  have h3 : (3 / 256 : ℝ) ^ m₁ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h4 : (1 / 256 : ℝ) ^ n ≤ (1 / 4 : ℝ) ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h5 : (0 : ℝ) ≤ (1 / 256 : ℝ) ^ n := by positivity
  calc (1 / 256 : ℝ) ^ n * (3 / 256 : ℝ) ^ m₁ ≤ (1 / 256 : ℝ) ^ n * 1 :=
        mul_le_mul_of_nonneg_left h3 h5
    _ ≤ (1 / 4 : ℝ) ^ n := by rw [mul_one]; exact h4

lemma num2 : (99 / 100 : ℝ) ^ 1024 ≤ 1 / 256 := by
  have h8 : (99 / 100 : ℝ) ^ 8 ≤ 93 / 100 := by norm_num
  have h : (99 / 100 : ℝ) ^ 128 ≤ 1 / 2 := by
    calc (99 / 100 : ℝ) ^ 128 = ((99 / 100 : ℝ) ^ 8) ^ 16 := by rw [← pow_mul]
      _ ≤ (93 / 100 : ℝ) ^ 16 := pow_le_pow_left₀ (by positivity) h8 16
      _ ≤ 1 / 2 := by norm_num
  calc (99 / 100 : ℝ) ^ 1024 = ((99 / 100 : ℝ) ^ 128) ^ 8 := by rw [← pow_mul]
    _ ≤ (1 / 2 : ℝ) ^ 8 := pow_le_pow_left₀ (by positivity) h 8
    _ = 1 / 256 := by norm_num

/-- Final numeric step. -/
lemma final (n m₁ c : ℕ) (N : ℝ) (hN0 : 0 ≤ N) (hc : 4096 * (n + m₁) ≤ c)
    (hN : N ≤ (99 / 100 : ℝ) ^ ((c : ℝ) / 2)) :
    (3 : ℝ) ^ ((m₁ : ℝ) / 4) * N ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(2 * (n : ℤ))) := by
  have hb : (0 : ℝ) < 99 / 100 := by norm_num
  have h1 : N ^ (1 / 2 : ℝ) ≤ (99 / 100 : ℝ) ^ ((c : ℝ) / 4) := by
    calc N ^ (1 / 2 : ℝ) ≤ ((99 / 100 : ℝ) ^ ((c : ℝ) / 2)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow hN0 hN (by norm_num)
      _ = (99 / 100 : ℝ) ^ ((c : ℝ) / 4) := by
          rw [← Real.rpow_mul hb.le]; congr 1; ring
  have h2 : (99 / 100 : ℝ) ^ ((c : ℝ) / 4) ≤ (1 / 256 : ℝ) ^ (n + m₁) := by
    have hle : ((1024 * (n + m₁) : ℕ) : ℝ) ≤ (c : ℝ) / 4 := by
      have : ((4096 * (n + m₁) : ℕ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
      push_cast at this ⊢
      linarith
    calc (99 / 100 : ℝ) ^ ((c : ℝ) / 4) ≤ (99 / 100 : ℝ) ^ ((1024 * (n + m₁) : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hb (by norm_num) hle
      _ = ((99 / 100 : ℝ) ^ 1024) ^ (n + m₁) := by rw [Real.rpow_natCast, pow_mul]
      _ ≤ (1 / 256 : ℝ) ^ (n + m₁) := pow_le_pow_left₀ (by positivity) num2 _
  have h3 : (3 : ℝ) ^ ((m₁ : ℝ) / 4) ≤ (3 : ℝ) ^ m₁ := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : (0 : ℝ) ≤ (m₁ : ℝ) := Nat.cast_nonneg _
    linarith
  calc (3 : ℝ) ^ ((m₁ : ℝ) / 4) * N ^ (1 / 2 : ℝ)
      ≤ (3 : ℝ) ^ m₁ * (1 / 256 : ℝ) ^ (n + m₁) :=
        mul_le_mul h3 (h1.trans h2) (Real.rpow_nonneg hN0 _) (by positivity)
    _ ≤ _ := num n m₁

end SB8

namespace SB6
open SmallBiasPRF

/-- Noncommutative product-of-sums expansion. -/
lemma prod_sum {R : Type*} [Ring R] [Algebra ℝ R] {X : Type*} [Fintype X] (c : ℝ) :
    ∀ (m : ℕ) (F : Fin m → X → R),
      ∑ π : Fin m → X, c ^ m • (List.ofFn fun j => F j (π j)).prod =
        (List.ofFn fun j => c • ∑ x, F j x).prod := by
  intro m
  induction m with
  | zero => intro F; simp
  | succ m ih =>
    intro F
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => X)).sum_comp, Fintype.sum_prod_type]
    have e1 : ∀ (x : X) (π' : Fin m → X),
        (Fin.consEquiv (fun _ : Fin (m + 1) => X)) (x, π') = Fin.cons x π' := fun _ _ => rfl
    simp only [e1, List.ofFn_succ, List.prod_cons, Fin.cons_zero, Fin.cons_succ]
    rw [← ih (fun j => F j.succ), Finset.smul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun π' _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    ring

lemma one_norm {ι : Type*} [Fintype ι] [DecidableEq ι] : ‖(1 : Matrix ι ι ℝ)‖ ≤ 1 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM, map_one]
  exact ContinuousLinearMap.norm_id_le

lemma norm_prod {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ (m : ℕ) (f : Fin m → Matrix ι ι ℝ) (b : Fin m → ℝ), (∀ j, ‖f j‖ ≤ b j) →
      ‖(List.ofFn f).prod‖ ≤ ∏ j, b j := by
  intro m
  induction m with
  | zero => intro f b _; simpa using one_norm
  | succ m ih =>
    intro f b hb
    rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ]
    refine le_trans (Matrix.l2_opNorm_mul _ _) ?_
    exact mul_le_mul (hb 0) (ih _ _ fun j => hb j.succ) (norm_nonneg _)
      ((norm_nonneg _).trans (hb 0))

variable {n m₁ : ℕ}

lemma KB_norm [NeZero m₁] (H : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m₁ → ZMod 2))
    (A : Finset (Fin n → ZMod 2)) (B : Finset A) : ‖KB H A B‖ ≤ 1 := by
  unfold KB
  refine le_trans (Matrix.l2_opNorm_mul _ _) ?_
  have h1 := SB15.Qavg_norm H A
  have h2 := SB15.DB_norm H A B
  nlinarith [norm_nonneg (Qavg H A), norm_nonneg (DB H A B)]

end SB6

open SmallBiasPRF in
theorem solution (n m₁ m₂ : ℕ) [NeZero n] [NeZero m₁]
    (A : Finset (Fin n → ZMod 2)) (hA : A.Nonempty) (Sfam : (Fin n → ZMod 2) → Finset (Fin m₂))
    (hS : ∀ a ∈ A, 4096 * (n + m₁) ≤ (Sfam a).card)
    (H : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m₁ → ZMod 2)) (hH : HasMinRelDist H (7 / 16)) :
    |uavg fun κ : (Fin m₂ → Fin m₁) × (Fin m₂ → ZMod 3) × (Fin m₂ → ZMod 3) =>
        paritySign (∑ a ∈ A, basicFS H (Sfam a) κ.1 κ.2.1 κ.2.2 a)| ≤
        uavg (fun pw : (Fin m₂ → Fin m₁) × (Fin m₂ → ZMod 3) =>
          |uavg fun z : Fin m₂ → ZMod 3 => paritySign (∑ a ∈ A, basicFS H (Sfam a) pw.1 pw.2 z a)|) ∧
      uavg (fun pw : (Fin m₂ → Fin m₁) × (Fin m₂ → ZMod 3) =>
          |uavg fun z : Fin m₂ → ZMod 3 => paritySign (∑ a ∈ A, basicFS H (Sfam a) pw.1 pw.2 z a)|) ≤
        (2 : ℝ) ^ (-(2 * (n : ℤ))) := by
  classical
  refine ⟨SB8.tri (fun κ : (Fin m₂ → Fin m₁) × (Fin m₂ → ZMod 3) × (Fin m₂ → ZMod 3) =>
      paritySign (∑ a ∈ A, basicFS H (Sfam a) κ.1 κ.2.1 κ.2.2 a)), ?_⟩
  obtain ⟨a0, ha0⟩ := hA
  have hm : m₂ ≠ 0 := by
    have h1 := hS a0 ha0
    have h2 := Finset.card_le_univ (Sfam a0)
    rw [Fintype.card_fin] at h2
    have : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    omega
  haveI : NeZero m₂ := ⟨hm⟩
  set ν : PMF (Fin m₂ → Fin m₁) := PMF.uniformOfFintype (Fin m₂ → Fin m₁) with hν
  have h13 := lemma_13 n m₁ m₂ H A Sfam ν
  rw [SB7.pmfExp_uniform, ← SB7.uavg_prod (fun pw : (Fin m₂ → Fin m₁) × (Fin m₂ → ZMod 3) =>
    |uavg fun z : Fin m₂ → ZMod 3 =>
      paritySign (∑ a ∈ A, basicFS H (Sfam a) pw.1 pw.2 z a)|)] at h13
  -- the averaged operator is a product of the `K_{A_j}`
  have hmat : ∑ π : Fin m₂ → Fin m₁,
        (ν π).toReal • (List.ofFn fun j => KBx H A (activeSet A Sfam j) (π j)).prod =
      (List.ofFn fun j : Fin m₂ => KB H A (activeSet A Sfam j)).prod := by
    have hc : ∀ π : Fin m₂ → Fin m₁, (ν π).toReal = ((m₁ : ℝ)⁻¹) ^ m₂ := by
      intro π
      rw [hν, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      simp
    simp only [hc]
    rw [SB6.prod_sum ((m₁ : ℝ)⁻¹) m₂ (fun j x => KBx H A (activeSet A Sfam j) x)]
    congr 2
    funext j
    rw [← SB31.KB_avg, Fintype.card_fin]
  rw [hmat] at h13
  set J := Finset.univ.filter fun j : Fin m₂ => (activeSet A Sfam j).Nonempty with hJdef
  have hnorm : ‖(List.ofFn fun j : Fin m₂ => KB H A (activeSet A Sfam j)).prod‖ ≤
      (95 / 96 : ℝ) ^ J.card := by
    refine le_trans (SB6.norm_prod m₂ _
      (fun j => if (activeSet A Sfam j).Nonempty then (95 / 96 : ℝ) else 1) ?_) ?_
    · intro j
      split_ifs with hj
      · exact lemma_16 n m₁ H hH A _ hj
      · exact SB6.KB_norm H A _
    · rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  have hJ : 4096 * (n + m₁) ≤ J.card := by
    refine (hS a0 ha0).trans (Finset.card_le_card ?_)
    intro j hj
    rw [hJdef, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ⟨⟨a0, ha0⟩, ?_⟩⟩
    unfold activeSet
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hj⟩
  have hN : ‖(List.ofFn fun j : Fin m₂ => KB H A (activeSet A Sfam j)).prod‖ ≤
      (99 / 100 : ℝ) ^ ((J.card : ℝ) / 2) := by
    refine hnorm.trans ?_
    calc (95 / 96 : ℝ) ^ J.card ≤ (99 / 100 : ℝ) ^ J.card :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = (99 / 100 : ℝ) ^ (J.card : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (99 / 100 : ℝ) ^ ((J.card : ℝ) / 2) := by
          apply Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
          have : (0 : ℝ) ≤ (J.card : ℝ) := Nat.cast_nonneg _
          linarith
  exact h13.trans (SB8.final n m₁ _ _ (norm_nonneg _) hJ hN)

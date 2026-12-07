-- Prove2me | solution 1 for SmallBiasPRF.lemma_13
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:28:06.16399+00:00
-- url     : https://prove2.me/submissions/98213230-e858-4172-9618-16ca3c6d4b2a

import Mathlib
import Definitions.hex_23.hex_79.Def_SmallBiasPRF_GeneratesBiasedSpace
import Definitions.hex_93.hex_f5.Def_SmallBiasPRF_basicF
import Definitions.hex_27.hex_f3.Def_SmallBiasPRF_KB

set_option autoImplicit false

open scoped Matrix.Norms.L2Operator

namespace SB11
open SmallBiasPRF

lemma ps_add (x y : ZMod 2) : paritySign (x + y) = paritySign x * paritySign y := by
  unfold paritySign
  have key : ∀ x y : ZMod 2, (x + y).val % 2 = (x.val + y.val) % 2 := by decide
  rw [neg_one_pow_eq_pow_mod_two (n := (x + y).val), key, ← neg_one_pow_eq_pow_mod_two, pow_add]

lemma ps_zero : paritySign 0 = 1 := by
  unfold paritySign; simp

lemma ps_sum {α : Type*} (s : Finset α) (f : α → ZMod 2) :
    paritySign (∑ a ∈ s, f a) = ∏ a ∈ s, paritySign (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ps_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, ps_add, ih]

lemma ps_mod (r : ZMod 3) : paritySign (mod3mod2 r) = (-1 : ℝ) ^ r.val := by
  unfold paritySign mod3mod2
  have key : ∀ r : ZMod 3, (((r.val % 2 : ℕ) : ZMod 2)).val % 2 = r.val % 2 := by decide
  rw [neg_one_pow_eq_pow_mod_two, key, ← neg_one_pow_eq_pow_mod_two]

lemma state_eq {n m₁ m₂ : ℕ} (H : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m₁ → ZMod 2))
    (A : Finset (Fin n → ZMod 2)) (π : Fin m₂ → Fin m₁) (w : Fin m₂ → ZMod 3) (j : Fin m₂)
    (a : A) : prefixState w (mapSel π (H a.1)) j = stateVec H A π w j a := by
  unfold prefixState stateVec mapSel
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl

lemma pt {n m₁ m₂ : ℕ} (H : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m₁ → ZMod 2))
    (A : Finset (Fin n → ZMod 2)) (Sfam : (Fin n → ZMod 2) → Finset (Fin m₂))
    (π : Fin m₂ → Fin m₁) (w : Fin m₂ → ZMod 3) :
    uavg (fun z : Fin m₂ → ZMod 3 => paritySign (∑ a ∈ A, basicFS H (Sfam a) π w z a)) =
      ∏ j : Fin m₂, Lambda (activeSet A Sfam j) (stateVec H A π w j) := by
  classical
  have hz : ∀ z : Fin m₂ → ZMod 3, paritySign (∑ a ∈ A, basicFS H (Sfam a) π w z a) =
      ∏ j : Fin m₂, ∏ a ∈ activeSet A Sfam j,
        (-1 : ℝ) ^ (stateVec H A π w j a + z j).val := by
    intro z
    rw [ps_sum, ← Finset.prod_attach]
    have h1 : ∀ a : A, paritySign (basicFS H (Sfam a.1) π w z a.1) =
        ∏ j ∈ Sfam a.1, (-1 : ℝ) ^ (stateVec H A π w j a + z j).val := by
      intro a
      unfold basicFS GS
      rw [ps_sum]
      refine Finset.prod_congr rfl fun j _ => ?_
      unfold G
      rw [ps_mod, state_eq]
    rw [Finset.prod_congr rfl fun a _ => h1 a]
    refine Finset.prod_comm' ?_
    intro a j
    unfold activeSet
    simp
  unfold uavg
  simp only [hz]
  have hp := Finset.prod_univ_sum (fun _ : Fin m₂ => (Finset.univ : Finset (ZMod 3)))
    (fun j ρ => ∏ a ∈ activeSet A Sfam j, (-1 : ℝ) ^ (stateVec H A π w j a + ρ).val)
  rw [Fintype.piFinset_univ] at hp
  rw [← hp]
  unfold Lambda
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_fun, ZMod.card, Fintype.card_fin]
  push_cast
  rw [div_eq_inv_mul, one_div, inv_pow]

end SB11

namespace SB13
open SmallBiasPRF

lemma pmf_sum_one {K : Type*} [Fintype K] (ν : PMF K) : ∑ κ, (ν κ).toReal = 1 := by
  have h := PMF.tsum_coe ν
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top ν a), h]
  rfl

lemma var_expand {K : Type*} [Fintype K] (p f : K → ℝ) (μ : ℝ) :
    ∑ κ, p κ * (f κ - μ) ^ 2 =
      ∑ κ, p κ * f κ ^ 2 - 2 * μ * (∑ κ, p κ * f κ) + μ ^ 2 * ∑ κ, p κ := by
  have h : ∀ κ, p κ * (f κ - μ) ^ 2 = p κ * f κ ^ 2 - 2 * μ * (p κ * f κ) + μ ^ 2 * p κ := by
    intro κ; ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

lemma jensen_pmf {K : Type*} [Fintype K] (ν : PMF K) (f : K → ℝ) :
    (pmfExp ν f) ^ 2 ≤ pmfExp ν (fun κ => f κ ^ 2) := by
  unfold pmfExp
  have h : 0 ≤ ∑ κ, (ν κ).toReal * (f κ - ∑ κ, (ν κ).toReal * f κ) ^ 2 :=
    Finset.sum_nonneg fun κ _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  rw [var_expand, pmf_sum_one] at h
  nlinarith [h]

lemma pmf_mono {K : Type*} [Fintype K] (ν : PMF K) (f g : K → ℝ) (h : ∀ κ, f κ ≤ g κ) :
    pmfExp ν f ≤ pmfExp ν g :=
  Finset.sum_le_sum fun κ _ => mul_le_mul_of_nonneg_left (h κ) ENNReal.toReal_nonneg

lemma jensen_uavg {α : Type*} [Fintype α] (f : α → ℝ) :
    (uavg f) ^ 2 ≤ uavg (fun a => f a ^ 2) := by
  unfold uavg
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h | h
  · simp [h]
  · have hc : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast h
    rw [div_pow, div_le_div_iff₀ (by positivity) hc]
    have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset α)) (f := f)
    rw [Finset.card_univ] at h1
    calc (∑ a, f a) ^ 2 * (Fintype.card α : ℝ)
        ≤ ((Fintype.card α : ℝ) * ∑ a, f a ^ 2) * (Fintype.card α : ℝ) :=
          mul_le_mul_of_nonneg_right h1 hc.le
      _ = (∑ a, f a ^ 2) * (Fintype.card α : ℝ) ^ 2 := by ring

lemma uavg_nonneg {α : Type*} [Fintype α] (f : α → ℝ) (h : ∀ a, 0 ≤ f a) : 0 ≤ uavg f :=
  div_nonneg (Finset.sum_nonneg fun a _ => h a) (Nat.cast_nonneg _)

lemma rowsum_le {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (i : ι) :
    ∑ T, M i T ≤ ‖M‖ * √(Fintype.card ι : ℝ) := by
  have h := Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 (fun _ : ι => (1 : ℝ)))
  have h1 : ‖(WithLp.toLp 2 (fun _ : ι => (1 : ℝ)) : EuclideanSpace ℝ ι)‖ =
      √(Fintype.card ι : ℝ) := by
    rw [EuclideanSpace.norm_eq]; simp
  rw [h1] at h
  refine le_trans ?_ h
  refine le_trans ?_ (PiLp.norm_apply_le _ i)
  rw [Real.norm_eq_abs]
  refine le_trans (le_of_eq ?_) (le_abs_self _)
  simp [Matrix.mulVec, dotProduct]

variable {n m₁ : ℕ} (H : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m₁ → ZMod 2))
  (A : Finset (Fin n → ZMod 2))

lemma upd_mem (x : Fin m₁) : updVec H A x ∈ stateSpace H A :=
  Submodule.subset_span ⟨x, rfl⟩

/-- One update step inside the state space. -/
def add (S : stateSpace H A) (ρ : ZMod 3) (x : Fin m₁) : stateSpace H A :=
  ⟨(S : A → ZMod 3) + ρ • updVec H A x,
    Submodule.add_mem _ S.2 (Submodule.smul_mem _ _ (upd_mem H A x))⟩

lemma Q_sum (x : Fin m₁) (S : stateSpace H A) (g : stateSpace H A → ℝ) :
    ∑ T, Qx H A x S T * g T = (1 / 3 : ℝ) * ∑ ρ : ZMod 3, g (add H A S ρ x) := by
  classical
  have hQ : ∀ T, Qx H A x S T =
      (1 / 3 : ℝ) * ∑ ρ : ZMod 3, if add H A S ρ x = T then (1 : ℝ) else 0 := by
    intro T
    unfold Qx
    rw [Finset.card_filter]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun ρ _ => ?_
    by_cases h : (S : A → ZMod 3) + ρ • updVec H A x = T
    · rw [if_pos h, if_pos (Subtype.ext h)]
    · rw [if_neg h, if_neg (fun h' => h (congrArg Subtype.val h'))]
  calc ∑ T, Qx H A x S T * g T
      = ∑ T, ∑ ρ : ZMod 3, (1 / 3 : ℝ) * (if add H A S ρ x = T then g T else 0) := by
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [hQ, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        split_ifs <;> ring
    _ = ∑ ρ : ZMod 3, ∑ T, (1 / 3 : ℝ) * (if add H A S ρ x = T then g T else 0) :=
        Finset.sum_comm
    _ = ∑ ρ : ZMod 3, (1 / 3 : ℝ) * g (add H A S ρ x) := by
        refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [← Finset.mul_sum, Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    _ = _ := by rw [Finset.mul_sum]

/-- State after `j+1` steps from `S0`. -/
def stt (m : ℕ) (x : Fin m → Fin m₁) (S0 : A → ZMod 3) (w : Fin m → ZMod 3) (j : Fin m) :
    A → ZMod 3 :=
  S0 + ∑ i, if i ≤ j then w i • updVec H A (x i) else 0

lemma main : ∀ (m : ℕ) (B : Fin m → Finset A) (x : Fin m → Fin m₁) (S0 : stateSpace H A),
    uavg (fun w : Fin m → ZMod 3 => ∏ j, Lambda (B j) (stt H A m x S0 w j) ^ 2) =
      ∑ T, (List.ofFn fun j => KBx H A (B j) (x j)).prod S0 T := by
  classical
  intro m
  induction m with
  | zero =>
    intro B x S0
    simp [uavg, Matrix.one_apply]
  | succ m ih =>
    intro B x S0
    have hstep : ∀ (ρ : ZMod 3) (w' : Fin m → ZMod 3),
        ∏ j, Lambda (B j) (stt H A (m + 1) x S0 (Fin.cons ρ w') j) ^ 2 =
          Lambda (B 0) (add H A S0 ρ (x 0) : A → ZMod 3) ^ 2 *
            ∏ j : Fin m, Lambda (B j.succ)
              (stt H A m (fun i => x i.succ) (add H A S0 ρ (x 0)) w' j) ^ 2 := by
      intro ρ w'
      rw [Fin.prod_univ_succ]
      congr 1
      · congr 2
        unfold stt
        rw [Fin.sum_univ_succ]
        simp [add]
      · refine Finset.prod_congr rfl fun j _ => ?_
        congr 2
        unfold stt
        rw [Fin.sum_univ_succ]
        simp [add, Fin.succ_le_succ_iff, add_assoc]
    have ih' : ∀ (B : Fin m → Finset A) (x : Fin m → Fin m₁) (S0 : stateSpace H A),
        ∑ w : Fin m → ZMod 3, ∏ j, Lambda (B j) (stt H A m x S0 w j) ^ 2 =
          (3 : ℝ) ^ m * ∑ T, (List.ofFn fun j => KBx H A (B j) (x j)).prod S0 T := by
      intro B x S0
      have h := ih B x S0
      unfold uavg at h
      rw [← h]
      have hc : (Fintype.card (Fin m → ZMod 3) : ℝ) = (3 : ℝ) ^ m := by
        simp [ZMod.card]
      rw [hc]
      field_simp
    have hc : (Fintype.card (Fin (m + 1) → ZMod 3) : ℝ) = (3 : ℝ) ^ (m + 1) := by
      simp [ZMod.card]
    unfold uavg
    rw [hc, ← (Fin.consEquiv (fun _ : Fin (m + 1) => ZMod 3)).sum_comp, Fintype.sum_prod_type]
    have e1 : ∀ (ρ : ZMod 3) (w' : Fin m → ZMod 3),
        (Fin.consEquiv (fun _ : Fin (m + 1) => ZMod 3)) (ρ, w') = Fin.cons ρ w' := fun _ _ => rfl
    simp only [e1, hstep, ← Finset.mul_sum, ih']
    -- right-hand side
    rw [List.ofFn_succ, List.prod_cons]
    have e2 : ∀ T, (KBx H A (B 0) (x 0) *
          (List.ofFn fun j : Fin m => KBx H A (B j.succ) (x j.succ)).prod) S0 T =
        ∑ V, Qx H A (x 0) S0 V * (Lambda (B 0) (V : A → ZMod 3) ^ 2 *
          (List.ofFn fun j : Fin m => KBx H A (B j.succ) (x j.succ)).prod V T) := by
      intro T
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun V _ => ?_
      unfold KBx DB
      rw [Matrix.mul_diagonal]
      ring
    simp only [e2]
    rw [Finset.sum_comm]
    have e3 : ∀ V, ∑ T, Qx H A (x 0) S0 V * (Lambda (B 0) (V : A → ZMod 3) ^ 2 *
          (List.ofFn fun j : Fin m => KBx H A (B j.succ) (x j.succ)).prod V T) =
        Qx H A (x 0) S0 V * (Lambda (B 0) (V : A → ZMod 3) ^ 2 *
          ∑ T, (List.ofFn fun j : Fin m => KBx H A (B j.succ) (x j.succ)).prod V T) := by
      intro V
      rw [Finset.mul_sum, Finset.mul_sum]
    simp only [e3]
    rw [Q_sum H A (x 0) S0 (fun V => Lambda (B 0) (V : A → ZMod 3) ^ 2 *
          ∑ T, (List.ofFn fun j : Fin m => KBx H A (B j.succ) (x j.succ)).prod V T)]
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    field_simp
    ring

lemma stateVec_eq {m₂ : ℕ} (π : Fin m₂ → Fin m₁) (w : Fin m₂ → ZMod 3) (j : Fin m₂) :
    stateVec H A π w j = stt H A m₂ π ((0 : stateSpace H A) : A → ZMod 3) w j := by
  classical
  unfold stateVec stt
  rw [Submodule.coe_zero, zero_add, ← Finset.sum_filter]
  congr 1
  ext i
  simp

lemma card_le : (Fintype.card (stateSpace H A) : ℝ) ≤ (3 : ℝ) ^ m₁ := by
  classical
  have h1 : Module.finrank (ZMod 3) (stateSpace H A) ≤ m₁ := by
    have h := finrank_span_finset_le_card (R := ZMod 3)
      ((Finset.univ : Finset (Fin m₁)).image (updVec H A))
    have h2 : ((Finset.univ : Finset (Fin m₁)).image (updVec H A)).card ≤ m₁ := by
      refine le_trans Finset.card_image_le ?_
      simp
    have h3 : Set.finrank (ZMod 3) (((Finset.univ : Finset (Fin m₁)).image (updVec H A) :
        Finset (A → ZMod 3)) : Set (A → ZMod 3)) = Module.finrank (ZMod 3) (stateSpace H A) := by
      unfold Set.finrank stateSpace
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    omega
  have h4 : Fintype.card (stateSpace H A) = 3 ^ Module.finrank (ZMod 3) (stateSpace H A) := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 3), Nat.card_zmod]
  rw [h4]
  push_cast
  exact pow_le_pow_right₀ (by norm_num) h1

end SB13

open SmallBiasPRF in
theorem solution (n m₁ m₂ : ℕ) [NeZero n] [NeZero m₁] [NeZero m₂]
    (H : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m₁ → ZMod 2)) (A : Finset (Fin n → ZMod 2))
    (Sfam : (Fin n → ZMod 2) → Finset (Fin m₂)) (ν : PMF (Fin m₂ → Fin m₁)) :
    pmfExp ν (fun π => uavg fun w : Fin m₂ → ZMod 3 =>
        |uavg fun z : Fin m₂ → ZMod 3 => paritySign (∑ a ∈ A, basicFS H (Sfam a) π w z a)|) ≤
      (3 : ℝ) ^ ((m₁ : ℝ) / 4) *
        ‖∑ π : Fin m₂ → Fin m₁,
            (ν π).toReal • (List.ofFn fun j => KBx H A (activeSet A Sfam j) (π j)).prod‖ ^
          (1 / 2 : ℝ) := by
  classical
  simp only [SB11.pt]
  set M : Matrix (stateSpace H A) (stateSpace H A) ℝ := ∑ π : Fin m₂ → Fin m₁,
    (ν π).toReal • (List.ofFn fun j => KBx H A (activeSet A Sfam j) (π j)).prod with hM
  set E : ℝ := pmfExp ν (fun π => uavg fun w : Fin m₂ → ZMod 3 =>
    |∏ j : Fin m₂, Lambda (activeSet A Sfam j) (stateVec H A π w j)|) with hE
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun π _ => mul_nonneg ENNReal.toReal_nonneg
    (SB13.uavg_nonneg _ fun w => abs_nonneg _)
  -- second moment
  have h2 : E ^ 2 ≤ ∑ T, M 0 T := by
    calc E ^ 2 ≤ pmfExp ν (fun π => (uavg fun w : Fin m₂ → ZMod 3 =>
          |∏ j : Fin m₂, Lambda (activeSet A Sfam j) (stateVec H A π w j)|) ^ 2) :=
          SB13.jensen_pmf ν _
      _ ≤ pmfExp ν (fun π => uavg fun w : Fin m₂ → ZMod 3 =>
          |∏ j : Fin m₂, Lambda (activeSet A Sfam j) (stateVec H A π w j)| ^ 2) :=
          SB13.pmf_mono ν _ _ fun π => SB13.jensen_uavg _
      _ = pmfExp ν (fun π => ∑ T,
            (List.ofFn fun j => KBx H A (activeSet A Sfam j) (π j)).prod 0 T) := by
          congr 1
          funext π
          rw [← SB13.main H A m₂ (fun j => activeSet A Sfam j) π 0]
          congr 1
          funext w
          rw [sq_abs, ← Finset.prod_pow]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [SB13.stateVec_eq]
      _ = ∑ T, M 0 T := by
          unfold pmfExp
          rw [hM]
          simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_comm
  have h3 : ∑ T, M 0 T ≤ ‖M‖ * (3 : ℝ) ^ ((m₁ : ℝ) / 2) := by
    refine (SB13.rowsum_le M 0).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    calc √(Fintype.card (stateSpace H A) : ℝ) ≤ √((3 : ℝ) ^ m₁) :=
          Real.sqrt_le_sqrt (SB13.card_le H A)
      _ = (3 : ℝ) ^ ((m₁ : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          congr 1; ring
  have h4 : E ≤ √(‖M‖ * (3 : ℝ) ^ ((m₁ : ℝ) / 2)) := by
    have := Real.abs_le_sqrt (h2.trans h3)
    rwa [abs_of_nonneg hE0] at this
  refine h4.trans (le_of_eq ?_)
  rw [Real.sqrt_eq_rpow, Real.mul_rpow (norm_nonneg _) (by positivity),
    ← Real.rpow_mul (by norm_num), mul_comm]
  congr 2
  ring

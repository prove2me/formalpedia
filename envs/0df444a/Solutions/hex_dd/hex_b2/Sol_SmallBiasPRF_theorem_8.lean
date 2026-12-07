-- Prove2me | solution 1 for SmallBiasPRF.theorem_8
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:21:23.601987+00:00
-- url     : https://prove2.me/submissions/1d4bd1e6-311a-41d5-aef5-2b77c28f9f21
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_23.hex_79.Def_SmallBiasPRF_GeneratesBiasedSpace
import Definitions.hex_56.hex_21.Def_SmallBiasPRF_HasMinRelDist
import Definitions.hex_f8.hex_4d.Def_SmallBiasPRF_Ftilde
import Theorems.hex_e5.hex_d0.Thm_SmallBiasPRF_lemma_13
import Theorems.hex_54.hex_89.Thm_SmallBiasPRF_lemma_31

set_option autoImplicit false

open scoped Matrix.Norms.L2Operator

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

open SmallBiasPRF in
theorem solution (n m₁ m₂ d : ℕ) [NeZero n] [NeZero m₁] [NeZero d]
    (NB : Fin m₁ → Fin d → Fin m₁) (hund : IsUndirected NB)
    (hspec : IsSpectralExpander NB (1 / 192))
    (A : Finset (Fin n → ZMod 2)) (hA : A.Nonempty) (Sfam : (Fin n → ZMod 2) → Finset (Fin m₂))
    (hS : ∀ a ∈ A, 4096 * (n + m₁) ≤ (Sfam a).card)
    (H : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m₁ → ZMod 2)) (hH : HasMinRelDist H (7 / 16)) :
    |uavg fun κ : FullKey m₁ m₂ d =>
        paritySign (∑ a ∈ A, FtildeS H NB (Sfam a) κ.1 κ.2.1 κ.2.2 a)| ≤
        uavg (fun kw : KeyExp m₁ m₂ d × (Fin m₂ → ZMod 3) =>
          |uavg fun z : Fin m₂ → ZMod 3 => paritySign (∑ a ∈ A, FtildeS H NB (Sfam a) kw.1 kw.2 z a)|) ∧
      uavg (fun kw : KeyExp m₁ m₂ d × (Fin m₂ → ZMod 3) =>
          |uavg fun z : Fin m₂ → ZMod 3 => paritySign (∑ a ∈ A, FtildeS H NB (Sfam a) kw.1 kw.2 z a)|) ≤
        (2 : ℝ) ^ (-(2 * (n : ℤ))) := by
  classical
  refine ⟨SB8.tri (fun κ : FullKey m₁ m₂ d =>
      paritySign (∑ a ∈ A, FtildeS H NB (Sfam a) κ.1 κ.2.1 κ.2.2 a)), ?_⟩
  obtain ⟨a0, ha0⟩ := hA
  have hm : m₂ ≠ 0 := by
    have h1 := hS a0 ha0
    have h2 := Finset.card_le_univ (Sfam a0)
    rw [Fintype.card_fin] at h2
    have : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  let ν : PMF (Fin (k + 1) → Fin m₁) :=
    (PMF.uniformOfFintype (Fin m₁ × (Fin k → Fin d))).map
      (fun ke => walk NB (m := k + 1) ke.1 ke.2)
  have hν : ∀ π, (ν π).toReal = walkLaw NB (k + 1) π := by
    intro π
    show ((PMF.uniformOfFintype (Fin m₁ × (Fin k → Fin d))).map
      (fun ke => walk NB (m := k + 1) ke.1 ke.2) π).toReal = _
    rw [SB8.map_toReal]
    convert SB8.walk_count NB π
  have h13 := lemma_13 n m₁ (k + 1) H A Sfam ν
  have h31 := lemma_31 n m₁ (k + 1) d NB hund hspec A ⟨a0, ha0⟩ Sfam hS H hH
  simp only [hν] at h13
  -- the active set is large
  have hJ : 4096 * (n + m₁) ≤
      (Finset.univ.filter fun j : Fin (k + 1) => (activeSet A Sfam j).Nonempty).card := by
    refine (hS a0 ha0).trans (Finset.card_le_card ?_)
    intro j hj
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ⟨⟨a0, ha0⟩, ?_⟩⟩
    unfold activeSet
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hj⟩
  have hfin := SB8.final n m₁ _ _ (norm_nonneg _) hJ h31
  refine le_trans (le_of_eq ?_) (h13.trans hfin)
  -- rewrite the left side as a `ν`-expectation
  rw [SB8.uavg_prod]
  exact (SB8.pmfExp_map (K := Fin m₁ × (Fin k → Fin d))
    (fun ke => walk NB (m := k + 1) ke.1 ke.2)
    (fun π => uavg fun w : Fin (k + 1) → ZMod 3 =>
      |uavg fun z : Fin (k + 1) → ZMod 3 =>
        paritySign (∑ a ∈ A, basicFS H (Sfam a) π w z a)|)).symm

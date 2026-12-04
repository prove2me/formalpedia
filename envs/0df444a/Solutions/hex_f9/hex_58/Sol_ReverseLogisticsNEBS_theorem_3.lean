-- Prove2me | solution 1 for ReverseLogisticsNEBS.theorem_3
-- status  : ACCEPTED   (disprove)
-- author  : @fl-39
-- created : 2026-12-04T20:58:23.35709+00:00
-- url     : https://prove2.me/submissions/cbf3c326-6683-400b-8bef-97b7b2d7847c

import Mathlib
import Definitions.hex_7f.hex_9c.Def_ReverseLogisticsNEBS_Sched
import Definitions.hex_e5.hex_10.Def_ReverseLogisticsNEBS_comps

open MeasureTheory ProbabilityTheory ReverseLogisticsNEBS

private noncomputable def ceModel3 : Model 1 PUnit.{1} where
  H := fun _ => 0
  p := 0
  k := fun _ => 1
  kE := fun _ => 1
  kR := fun _ => 0
  α := 1 / 2
  κ := fun _ => Kernel.const PUnit.{1} (Measure.dirac ((0 : ℝ), PUnit.unit))

private def ceFT3 : Fin 1 → PUnit.{1} → ℝ → ℝ :=
  fun _ _ y => 2 * (y + 2) ^ 2

private lemma ceModel3_standing : (ceModel3).Standing := by
  refine ⟨by omega, fun _ => by norm_num [ceModel3], fun _ => by norm_num [ceModel3],
    fun j hj => by omega, fun _ _ => by norm_num [ceModel3], by norm_num [ceModel3],
    fun _ => by norm_num [ceModel3], by norm_num [ceModel3], by norm_num [ceModel3],
    fun _ => by change IsMarkovKernel (Kernel.const PUnit.{1} (Measure.dirac ((0 : ℝ), PUnit.unit))); infer_instance,
    ?_, ?_⟩
  · intro _ _
    simp [ceModel3]
  · intro _ _
    simp only [ceModel3, Kernel.const_apply]
    exact integrable_dirac (by simp)

private lemma ceFT3_convex : ∀ j ω, ConvexOn ℝ Set.univ (ceFT3 j ω) := by
  intro _ _
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [ceFT3, smul_eq_mul]
  have h1 : a * (2 * (x + 2) ^ 2) + b * (2 * (y + 2) ^ 2) - 2 * (a * x + b * y + 2) ^ 2 =
      2 * (a * b) * (x - y) ^ 2 := by
    have ha1 : b = 1 - a := by linarith
    subst ha1
    ring
  nlinarith [sq_nonneg (x - y), mul_nonneg ha hb]

private lemma ce3_gT_eq (Y : ℝ) :
    (ceModel3).gT 1 ceFT3 1 0 PUnit.unit Y = Y + (Y + 2) ^ 2 := by
  unfold Model.gT Model.gF Model.comps Model.compsAux Model.c
  simp only [ceModel3, Kernel.const_apply, integral_dirac, sub_zero]
  unfold ceFT3
  ring_nf
  linarith

private lemma ce3_gT_min (Y : ℝ) : -9 / 4 ≤ (ceModel3).gT 1 ceFT3 1 0 PUnit.unit Y := by
  rw [ce3_gT_eq]
  nlinarith [sq_nonneg (Y + 5 / 2)]

private lemma ce3_fPlus_gT (Y : ℝ) :
    fPlus ((ceModel3).gT 1 ceFT3 1 0 PUnit.unit) Y =
      if Y ≤ -5 / 2 then -9 / 4 else Y + (Y + 2) ^ 2 := by
  unfold fPlus
  split_ifs with hY
  · apply le_antisymm
    · refine csInf_le ⟨-9 / 4, ?_⟩ ⟨-5 / 2, hY, by rw [ce3_gT_eq]; ring⟩
      rintro _ ⟨z, _, rfl⟩; exact ce3_gT_min z
    · refine le_csInf ⟨-9 / 4, -5 / 2, hY, by rw [ce3_gT_eq]; ring⟩ ?_
      rintro _ ⟨z, _, rfl⟩; exact ce3_gT_min z
  · push Not at hY
    have hlb : ∀ z, Y ≤ z → Y + (Y + 2) ^ 2 ≤ (ceModel3).gT 1 ceFT3 1 0 PUnit.unit z := by
      intro z hz
      rw [ce3_gT_eq]
      nlinarith [sq_nonneg (z - Y)]
    apply le_antisymm
    · refine csInf_le ⟨Y + (Y + 2) ^ 2, ?_⟩ ⟨Y, Set.mem_Ici.mpr le_rfl, ce3_gT_eq Y⟩
      rintro _ ⟨z, hz, rfl⟩; exact hlb z hz
    · refine le_csInf ⟨Y + (Y + 2) ^ 2, Y, Set.mem_Ici.mpr le_rfl, ce3_gT_eq Y⟩ ?_
      rintro _ ⟨z, hz, rfl⟩; exact hlb z hz

private lemma ce3_uT_eq (Y : ℝ) :
    (ceModel3).uT 1 ceFT3 1 0 PUnit.unit Y =
      if Y ≤ -5 / 2 then -Y - 9 / 4 else (Y + 2) ^ 2 := by
  have hg : (ceModel3).gamma 1 PUnit.unit Y = 0 := by
    simp [Model.gamma, Model.Hext, ceModel3]
  have hcR : (ceModel3).cR 0 = 1 := by
    simp [Model.cR, Model.h, Model.Hext, ceModel3]
  unfold Model.uT Model.uF
  simp only [Fin.val_zero, ↓reduceDIte, hg, hcR, one_mul, zero_sub]
  change -Y + fPlus ((ceModel3).gT 1 ceFT3 1 0 PUnit.unit) Y = _
  rw [ce3_fPlus_gT]
  split_ifs <;> ring

private lemma ce3_uT_nonneg (Y : ℝ) : 0 ≤ (ceModel3).uT 1 ceFT3 1 0 PUnit.unit Y := by
  rw [ce3_uT_eq]
  split_ifs with hY
  · linarith
  · positivity

private lemma ce3_fPlus_uT (z : ℝ) :
    fPlus ((ceModel3).uT 1 ceFT3 1 0 PUnit.unit) z =
      if z ≤ -2 then 0 else (z + 2) ^ 2 := by
  unfold fPlus
  split_ifs with hz
  · have hm2 : (ceModel3).uT 1 ceFT3 1 0 PUnit.unit (-2) = 0 := by
      rw [ce3_uT_eq]; norm_num
    apply le_antisymm
    · refine csInf_le ⟨0, ?_⟩ ⟨-2, hz, hm2⟩
      rintro _ ⟨w, _, rfl⟩; exact ce3_uT_nonneg w
    · refine le_csInf ⟨0, -2, hz, hm2⟩ ?_
      rintro _ ⟨w, _, rfl⟩; exact ce3_uT_nonneg w
  · push Not at hz
    have hval : (ceModel3).uT 1 ceFT3 1 0 PUnit.unit z = (z + 2) ^ 2 := by
      rw [ce3_uT_eq, if_neg (by linarith)]
    have hlb : ∀ w, z ≤ w → (z + 2) ^ 2 ≤ (ceModel3).uT 1 ceFT3 1 0 PUnit.unit w := by
      intro w hw
      rw [ce3_uT_eq, if_neg (by linarith)]
      nlinarith
    apply le_antisymm
    · refine csInf_le ⟨(z + 2) ^ 2, ?_⟩ ⟨z, Set.mem_Ici.mpr le_rfl, hval⟩
      rintro _ ⟨w, hw, rfl⟩; exact hlb w hw
    · refine le_csInf ⟨(z + 2) ^ 2, z, Set.mem_Ici.mpr le_rfl, hval⟩ ?_
      rintro _ ⟨w, hw, rfl⟩; exact hlb w hw

private lemma ce3_fMinus_uT (Y : ℝ) :
    fMinus ((ceModel3).uT 1 ceFT3 1 0 PUnit.unit) Y =
      if Y ≤ -2 then (ceModel3).uT 1 ceFT3 1 0 PUnit.unit Y else 0 := by
  unfold fMinus
  have hm2 : (ceModel3).uT 1 ceFT3 1 0 PUnit.unit (-2) = 0 := by
    rw [ce3_uT_eq]; norm_num
  have hrange : sInf (Set.range ((ceModel3).uT 1 ceFT3 1 0 PUnit.unit)) = 0 := by
    apply le_antisymm
    · refine csInf_le ⟨0, ?_⟩ ⟨-2, hm2⟩
      rintro _ ⟨w, rfl⟩; exact ce3_uT_nonneg w
    · refine le_csInf ⟨0, -2, hm2⟩ ?_
      rintro _ ⟨w, rfl⟩; exact ce3_uT_nonneg w
  rw [hrange, sub_zero]
  split_ifs with hY
  · have hlb : ∀ w, w ≤ Y →
        (ceModel3).uT 1 ceFT3 1 0 PUnit.unit Y ≤
        (ceModel3).uT 1 ceFT3 1 0 PUnit.unit w := by
      intro w hw
      rw [ce3_uT_eq, ce3_uT_eq]
      split_ifs with hY' hw' hw'
      · linarith
      · linarith
      · nlinarith [sq_nonneg (Y + 5 / 2)]
      · nlinarith
    apply le_antisymm
    · refine csInf_le ⟨(ceModel3).uT 1 ceFT3 1 0 PUnit.unit Y, ?_⟩ ⟨Y, Set.mem_Iic.mpr le_rfl, rfl⟩
      rintro _ ⟨w, hw, rfl⟩; exact hlb w hw
    · refine le_csInf ⟨(ceModel3).uT 1 ceFT3 1 0 PUnit.unit Y, Y, Set.mem_Iic.mpr le_rfl, rfl⟩ ?_
      rintro _ ⟨w, hw, rfl⟩; exact hlb w hw
  · push Not at hY
    apply le_antisymm
    · refine csInf_le ⟨0, ?_⟩ ⟨-2, le_of_lt hY, hm2⟩
      rintro _ ⟨w, _, rfl⟩; exact ce3_uT_nonneg w
    · refine le_csInf ⟨0, -2, le_of_lt hY, hm2⟩ ?_
      rintro _ ⟨w, _, rfl⟩; exact ce3_uT_nonneg w

private lemma ce3_vT_eq (Y : ℝ) :
    (ceModel3).vT 1 ceFT3 1 0 PUnit.unit Y =
      Y + (if min Y 0 ≤ -2 then 0 else (min Y 0 + 2) ^ 2) +
        (if Y ≤ -2 then (if Y ≤ -5 / 2 then -Y - 9 / 4 else (Y + 2) ^ 2) else 0) := by
  have hcE : (ceModel3).cE 0 = 1 := by simp [Model.cE, ceModel3]
  unfold Model.vT Model.vF negPartMin
  simp only [Fin.val_zero, ↓reduceIte, Nat.not_lt.mpr (le_refl 1), ↓reduceDIte, add_zero, hcE,
    one_mul]
  change Y + fPlus ((ceModel3).uT 1 ceFT3 1 0 PUnit.unit) (min Y 0) +
      fMinus ((ceModel3).uT 1 ceFT3 1 0 PUnit.unit) Y = _
  rw [ce3_fPlus_uT, ce3_fMinus_uT, ce3_uT_eq]

private lemma ce3_wT_eq (Y : ℝ) :
    (ceModel3).wT 1 ceFT3 1 0 PUnit.unit Y =
      (ceModel3).vT 1 ceFT3 1 0 PUnit.unit Y := by
  simp [Model.wT, Model.wF, Model.vT, karushW]

private lemma ce3_nondeg : (ceModel3).Nondeg 1 ceFT3 1 := by
  intro s hs1 hs2 j ω
  have hs : s = 1 := by omega
  have hj : j = 0 := Fin.ext (by omega)
  cases ω
  subst hs hj
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨-5 / 2, fun x => by
      have h := ce3_gT_min x
      have h0 : (ceModel3).gT 1 ceFT3 1 0 PUnit.unit (-5 / 2) = -9 / 4 := by
        rw [ce3_gT_eq]; ring
      linarith⟩
  · exact ⟨-2, fun x => by
      have h := ce3_uT_nonneg x
      have h0 : (ceModel3).uT 1 ceFT3 1 0 PUnit.unit (-2) = 0 := by
        rw [ce3_uT_eq]; norm_num
      linarith⟩
  · refine ⟨-3, fun x => ?_⟩
    rw [ce3_wT_eq, ce3_wT_eq, ce3_vT_eq, ce3_vT_eq]
    have hm3 : min (-3 : ℝ) 0 = -3 := by norm_num
    rw [hm3]
    norm_num
    rcases le_total x 0 with hx0 | hx0
    · rw [min_eq_left hx0]
      split_ifs <;> nlinarith [sq_nonneg (x + 5 / 2)]
    · rw [min_eq_right hx0]
      split_ifs <;> linarith
  · intro Y
    unfold Model.comps Model.compsAux
    simp only [ceModel3, Kernel.const_apply]
    exact integrable_dirac (by simp)

theorem solution : ¬ (∀ {N : ℕ} {Ω : Type} [MeasurableSpace Ω] [Countable Ω]
    [MeasurableSingletonClass Ω] (M : Model N Ω) (hM : M.Standing) (T : ℕ)
    (fT : Fin N → Ω → ℝ → ℝ) (hfT : ∀ j ω, ConvexOn ℝ Set.univ (fT j ω)) (t : ℕ) (ht : 1 ≤ t)
    (htT : t ≤ T) (hnd : M.Nondeg T fT t),
    (∀ ω (y : Fin N → ℝ), Monotone y →
      IsLeast ((fun s => -∑ j, M.kE j * y j +
          M.stageObj t (fun ω' y' => ∑ j, M.comps T fT (t + 1) j ω' (y' j)) ω s) ''
        {s | Sched.FeasRelax y s ∧
          M.ContIntegrable t (fun ω' y' => ∑ j, M.comps T fT (t + 1) j ω' (y' j)) ω s})
        (∑ j, M.comps T fT t j ω (y j))) ∧
    (∀ j ω, ConvexOn ℝ Set.univ (M.comps T fT t j ω)) ∧
    (∀ j ω, ConvexOn ℝ Set.univ (M.gT T fT t j ω) ∧ ConvexOn ℝ Set.univ (M.uT T fT t j ω) ∧
      ConvexOn ℝ Set.univ (M.vT T fT t j ω) ∧ ConvexOn ℝ Set.univ (M.wT T fT t j ω))) := by
  intro h
  have hres := h (N := 1) (Ω := PUnit.{1})
    ceModel3 ceModel3_standing 1 ceFT3 ceFT3_convex 1 le_rfl le_rfl ce3_nondeg
  have hv_conv : ConvexOn ℝ Set.univ ((ceModel3).vT 1 ceFT3 1 0 PUnit.unit) :=
    (hres.2.2 0 PUnit.unit).2.2.1
  have hineq := hv_conv.2 (Set.mem_univ (-2 : ℝ)) (Set.mem_univ (2 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hineq
  have hmid : (1 / 2 : ℝ) * (-2) + (1 / 2 : ℝ) * 2 = 0 := by norm_num
  rw [hmid] at hineq
  have hv0 : (ceModel3).vT 1 ceFT3 1 0 PUnit.unit 0 = 4 := by
    rw [ce3_vT_eq]; norm_num
  have hvm2 : (ceModel3).vT 1 ceFT3 1 0 PUnit.unit (-2) = -2 := by
    rw [ce3_vT_eq]; norm_num
  have hv2 : (ceModel3).vT 1 ceFT3 1 0 PUnit.unit 2 = 6 := by
    rw [ce3_vT_eq]; norm_num
  rw [hv0, hvm2, hv2] at hineq
  linarith

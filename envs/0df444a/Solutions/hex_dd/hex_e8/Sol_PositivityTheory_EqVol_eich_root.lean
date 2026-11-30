-- Prove2me | solution 1 for PositivityTheory.EqVol.eich_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:49:52.120137+00:00
-- url     : https://prove2.me/submissions/1ec2400d-c4f2-4530-809a-33fcd23d2d6a

import Definitions.hex_70.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_StrongApproximation_LocGen
import Definitions.hex_d7.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_StrongApproximation_EichAlongSub
import Definitions.hex_04.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_StrongApproximation_PHypPairExists
import Definitions.hex_94.hex_6f.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_IsIsotropicHermitianSetting
import Definitions.hex_b7.hex_7d.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_CongCompactOpen
import Theorems.hex_24.hex_14.Thm_PositivityTheory_EqVol_eich_mul
import Theorems.hex_bc.hex_05.Thm_GroundTheory_Automorphic_conj_conj
import Theorems.hex_f3.hex_0d.Thm_ReciprocityTheory_ChartRestriction_G_SA_hf_smul_left
import Theorems.hex_eb.hex_47.Thm_ReciprocityTheory_ChartRestriction_G_SA_hf_smul_right
import Theorems.hex_1d.hex_31.Thm_ReciprocityTheory_ChartRestriction_G_SA_hf_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.conj_conj



set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.EqVol
open Matrix NumberField IsDedekindDomain GlobalTheory.CompanionTheory.Ar.Cmp
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G.SA
namespace PositivityTheory.EqVol
theorem _root_.solution {E : Type} [Field E] [CharZero E] {N : ℕ} {σ : E →+* E} {J : Matrix (Fin N) (Fin N) E}
    (hσ : ∀ x, σ (σ x) = x) (hJ : Jᵀ = J.map σ) {e f : Fin N → E} (he : hf σ J e e = 0)
    {M : Matrix (Fin N) (Fin N) E} (hM : M ∈ eichAlong σ J e f) (n : ℕ) (hn : 0 < n) :
    ∃ Y ∈ eichAlong σ J e f, Y ^ n = M := by
  obtain ⟨u, c, hue, huf, hc, rfl⟩ := hM
  have hn' : (n : E) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  set h := hf σ J u u with hh
  have hσh : σ h = h := by rw [hh, hf_symm hσ hJ]
  set t : E := (n : E)⁻¹ with ht
  have hσt : σ t = t := by rw [ht, map_inv₀, map_natCast]
  have hσ2 : σ 2 = 2 := map_ofNat σ 2
  have hpow : ∀ k : ℕ, eich σ J e (t • u) (t * (c + h / 2) - t ^ 2 * h / 2) ^ k =
      eich σ J e ((k * t) • u) (k * t * (c + h / 2) - (k * t) ^ 2 * h / 2) := by
    intro k
    induction k with
    | zero => simp [eich, Function.comp_def]; ext i j; simp [vecMulVec_apply, mulVec, dotProduct]
    | succ k ih =>
      rw [pow_succ, ih, eich_mul hσ hJ _ _ he (by rw [hf_smul_left, hue, mul_zero])
        (by rw [hf_smul_left, hue, mul_zero]), hf_smul_left, hf_smul_right, ← hh, map_mul, map_natCast, hσt, ← add_smul]
      congr 1
      · push_cast; ring_nf
      · push_cast; ring
  refine ⟨_, ⟨t • u, t * (c + h / 2) - t ^ 2 * h / 2, by rw [hf_smul_left, hue, mul_zero],
    by rw [hf_smul_left, huf, mul_zero], ?_, rfl⟩, ?_⟩
  · rw [hf_smul_left, hf_smul_right, ← hh]
    simp only [map_sub, map_mul, map_add, map_div₀, map_pow, hσt, hσh, hσ2]
    linear_combination t * hc
  · rw [hpow, ht, mul_inv_cancel₀ hn', one_smul]
    congr 1
    ring
end PositivityTheory.EqVol

-- Prove2me | solution 1 for GlobalTheory.LocalUnit.exists_primitive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:46:12.751597+00:00
-- url     : https://prove2.me/submissions/7d9f2590-9843-4324-b76d-21ef79fd6f87

import Mathlib
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreNotInClosure
import Definitions.hex_55.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LePreimageOfClosedPoint
import Definitions.hex_45.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsAdicCompleteOfFiniteBasis
import Definitions.hex_a2.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsAdicCompleteOfPowLeOfPowLe
import Definitions.hex_94.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitsHolds
import Theorems.hex_44.hex_33.Thm_GlobalTheory_LocalUnit_exists_eq_C_mul
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries
open GlobalTheory GlobalTheory.LocalUnit
variable {C : Type} [Field C] {v : Valuation C NNReal} {O : Type} [CommRing O] [Algebra O C]
  {σ : Type} [Finite σ]
omit [Finite σ]
namespace GlobalTheory.LocalUnit
theorem _root_.solution [IsLocalRing O] (hv : v.Integers O) {H : MvPowerSeries σ O} {m₀ : σ →₀ ℕ}
    (h : ∀ m, v (algebraMap O C (coeff m H)) ≤ v (algebraMap O C (coeff m₀ H))) (h0 : coeff m₀ H ≠ 0) :
    ∃ H' : MvPowerSeries σ O, H = MvPowerSeries.C (coeff m₀ H) * H' ∧
      MvPowerSeries.map (IsLocalRing.residue O) H' ≠ 0 := by
  haveI := hv.hom_inj.isDomain
  obtain ⟨H', hH'⟩ := exists_eq_C_mul (x := coeff m₀ H) (H := H) fun m => hv.dvd_of_le (h m)
  refine ⟨H', hH', fun h1 => ?_⟩
  have h2 := congrArg (coeff m₀) hH'
  rw [coeff_C_mul] at h2
  have h3 : coeff m₀ H' = 1 := mul_left_cancel₀ h0 (by rw [mul_one]; exact h2.symm)
  have h4 := congrArg (coeff m₀) h1
  rw [coeff_map, h3, map_one, map_zero] at h4
  exact one_ne_zero h4
end GlobalTheory.LocalUnit

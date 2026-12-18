-- Prove2me | solution 1 for GlobalTheory.LowFilt.exists_nsmul_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T00:14:09.949007+00:00
-- url     : https://prove2.me/submissions/406ff91d-42d6-4b80-874d-363930d04ede

import Mathlib
import Definitions.hex_dd.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltGraded
import Definitions.hex_59.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmHostUnitAddConjEqOne
import Definitions.hex_35.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsToricRankOne
import Definitions.hex_56.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LinearUniformisationTorsionIsomorphism
import Definitions.hex_8e.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIntegralDegenerationValues
import Definitions.hex_96.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusTorsionPointsCorrespondValues
import Definitions.hex_1d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FamiliesValuesCorrespond
import Definitions.hex_8c.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionPairingValuesOfFamiliesValues
import Definitions.hex_b0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationWeilPairingProperties
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_d9.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateIsoLatticePartSurjectiveCoisotropicKernel
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_b5.hex_41.Thm_GlobalTheory_VVRank_natCast_ne_zero
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LowDat GlobalTheory.LowFilt
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LowFilt
open GlobalTheory.Ex
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.LowFilt
theorem _root_.solution (D : Datum H) {n : ℕ} (hn : 0 < n) {b : D.La} (h : ∀ a, (n : ℤ) ∣ D.EF b a) :
    ∃ e, b = n • e := by
  choose f hf using h
  have hn' : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hn.ne'
  let g : D.La →ₗ[ℤ] ℤ :=
    { toFun := f
      map_add' := fun a a' => mul_left_cancel₀ hn' (by rw [mul_add, ← hf, ← hf, ← hf, map_add])
      map_smul' := fun c a => mul_left_cancel₀ hn' (by
        rw [← hf, map_smul, hf, smul_eq_mul, RingHom.id_apply, smul_eq_mul, mul_left_comm]) }
  obtain ⟨e, he⟩ := D.unimod.2 g
  refine ⟨e, D.unimod.1 (LinearMap.ext fun a => ?_)⟩
  rw [map_nsmul, LinearMap.smul_apply, he, nsmul_eq_mul]
  exact hf a
end GlobalTheory.LowFilt

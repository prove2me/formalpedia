-- Prove2me | solution 1 for GlobalTheory.LevelProduct.cmp_triv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T18:45:20.186535+00:00
-- url     : https://prove2.me/submissions/66ec9392-4aa3-4eec-91be-fb0d1a6efdb0

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_0f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelSubgroupRestrictedProductOfLaws
import Theorems.hex_1e.hex_c7.Thm_GlobalTheory_LevelProduct_triv_gen
import Theorems.hex_3a.hex_03.Thm_GlobalTheory_LevelProduct_mt_cmp
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
open GlobalTheory.IdemSupport GlobalTheory.LevSplit
open GlobalTheory GlobalTheory.LevelProduct
variable {D : D7}
variable (V : HSp D) (v : HeightOneSpectrum (𝓞 D.host.F)) (g : GA D V)
namespace GlobalTheory.LevelProduct
theorem _root_.solution : TrivAt V (fE D v) (g * (cmp V v g)⁻¹) := by
  intro a b
  have e1 : mt V g * mt V g⁻¹ = 1 := by rw [← GlobalTheory.IdemSupport.mt_mul, mul_inv_cancel, GlobalTheory.IdemSupport.mt_one]
  have e : mt V (g * (cmp V v g)⁻¹) =
      mt V g * (fE D v • mt V g⁻¹ + (1 - fE D v) • (1 : Matrix (Fin V.rank) (Fin V.rank) (AE D))) := by
    rw [← map_inv, GlobalTheory.IdemSupport.mt_mul, mt_cmp]
  rw [e]
  exact triv_gen (fE_idem v) _ _ e1 a b
end GlobalTheory.LevelProduct

-- Prove2me | solution 1 for GlobalTheory.RealLift.Compare.continuous_dblIncl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T18:05:32.612888+00:00
-- url     : https://prove2.me/submissions/cb14d8e5-c4df-46af-9e21-547755a6016f

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_17.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DblCol
import Definitions.hex_f1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchActionReadingsCompatible
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_24.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousDblIncl
import Theorems.hex_7c.hex_57.Thm_GlobalTheory_RealLift_Compare_continuous_blkGL
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_f7.hex_bc.Thm_GlobalTheory_Doubling_continuous_blkGL
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift GlobalTheory.RealLift.Dbl
noncomputable section
open GlobalTheory GlobalTheory.RealLift GlobalTheory.RealLift.Compare
variable {R : Type} [CommRing R] {E : Type} [CommRing E] [Algebra R E] (c : E →ₐ[R] E) {β : Type} [Fintype β] [DecidableEq β]
namespace GlobalTheory.RealLift.Compare
theorem _root_.solution [TopologicalSpace E] (JB : Matrix β β E) : Continuous (dblIncl c JB) :=
  Continuous.subtype_mk (continuous_blkGL.comp continuous_subtype_val) _
end GlobalTheory.RealLift.Compare

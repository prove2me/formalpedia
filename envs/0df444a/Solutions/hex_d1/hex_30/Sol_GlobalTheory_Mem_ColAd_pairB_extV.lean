-- Prove2me | solution 1 for GlobalTheory.Mem.ColAd.pairB_extV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:00:13.961741+00:00
-- url     : https://prove2.me/submissions/fec35355-d416-4c6e-9432-ac7c2274dc6a

import Mathlib
import Definitions.hex_2c.hex_16.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EventuallyCongOne
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_0d.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AbsNormEqOfSplit
import Definitions.hex_2e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevOkTwists
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_b3.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryDiagonalBasePointLevelPrime
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_b7.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StepZeroTwistReferenceTupleEqId
import Theorems.hex_f9.hex_25.Thm_Formalism_L2_DIV_fockSymTensor_holds
import Theorems.hex_53.hex_79.Thm_Formalism_L2_DIV_pairB_apply
import Theorems.hex_dc.hex_03.Thm_Formalism_L2_DIV_pb_extNormB_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.TopStep Matrix
open Formalism.L2.Theta GlobalTheory.Mem.Th Filter Topology
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.ColAd
namespace GlobalTheory.Mem.ColAd
theorem _root_.solution {ι : Type} [Fintype ι] {n : ℕ} (sg : ι → DomWeight n) : pairB sg (extV ℂ sg).1 (extV ℂ sg).1 = 1 := by
  rw [pairB_apply, show fockB (extV ℂ sg).1 (extV ℂ sg).1 = extNormB ℂ sg from @fockSymTensor_holds ℂ _ starRingOfComm ι _ n _ _]
  exact inv_mul_cancel₀ (pb_extNormB_ne ℂ sg)
end GlobalTheory.Mem.ColAd

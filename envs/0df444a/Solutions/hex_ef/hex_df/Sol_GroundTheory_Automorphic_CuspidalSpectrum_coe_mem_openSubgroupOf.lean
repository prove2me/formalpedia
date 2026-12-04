-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.coe_mem_openSubgroupOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:17:13.689225+00:00
-- url     : https://prove2.me/submissions/61205a91-e137-48f5-95b9-fb52e0f13af4

import Mathlib
import Definitions.hex_e9.hex_10.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsBase
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_25.hex_52.Def_GroundTheory_AutomorphicForms_NormDetDiagUnitsPosRealToUnits
import Definitions.hex_b4.hex_b2.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsMeasure
import Theorems.hex_4b.hex_72.Thm_GroundTheory_Automorphic_CuspidalSpectrum_coe_openSubgroupOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open scoped ENNReal NNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm Reduction GroundTheory.Global
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (U : Subgroup (AdelicGLn.integralFiniteGL K n))
  (hU : IsOpen (U : Set (AdelicGLn.integralFiniteGL K n)))
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution {u : AdelicGLn.integralFiniteGL K n} (hu : u ∈ U) :
    (u : AdelicGLn.FiniteAdelicGL K n) ∈ (finOpenSubgroup U hU : Set (AdelicGLn.FiniteAdelicGL K n)) := by
  rw [coe_openSubgroupOf]
  exact ⟨u, hu, rfl⟩
end GroundTheory.Automorphic.CuspidalSpectrum

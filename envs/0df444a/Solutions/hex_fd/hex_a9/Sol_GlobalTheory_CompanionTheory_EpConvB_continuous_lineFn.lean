-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EpConvB.continuous_lineFn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:49:34.497683+00:00
-- url     : https://prove2.me/submissions/3b74ed44-b13a-4cf5-9bc7-cf228e721a72

import Mathlib
import Definitions.hex_86.hex_dc.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_IsEpCont
import Definitions.hex_02.hex_0e.Def_GroundTheory_GlobalFields_TateThesis_TateMain
import Definitions.hex_db.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousAdeleWeight
import Definitions.hex_05.hex_8e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsExtra
import Definitions.hex_bb.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneAddInvPowMulRpowLe
import Theorems.hex_a8.hex_8b.Thm_GlobalTheory_CompanionTheory_EpConvB_continuous_tw
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_ed.hex_9e.Thm_GroundTheory_Global_continuous_ideleModule_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EpConvB
open NumberField NumberField.mixedEmbedding IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing SchwartzMap Classical nonZeroDivisors Pointwise
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Global.IdeleGroup PositivityTheory.RgEis
set_option synthInstance.maxSize 1000
noncomputable section
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.EpConvB
theorem _root_.solution (L : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (A : ℕ) {x : ℝ} (hx : 0 ≤ x) (ν : ι → K) :
    Continuous (lineFn L A x ν) :=
  (continuous_finset_prod _ fun j _ ↦ continuous_tw L A (ν j)).mul
    (continuous_ideleModule_val.rpow_const fun _ ↦ Or.inr hx)
end GlobalTheory.CompanionTheory.EpConvB

-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EisTestFun.ideleModule_ofFinite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:14:22.799165+00:00
-- url     : https://prove2.me/submissions/ae6d45a4-84f5-468e-a628-ab1ff54c2eeb

import Mathlib
import Definitions.hex_e0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_UnitTestFunctions_LiftUnit
import Definitions.hex_22.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InfiniteModuleOfFinite
import Theorems.hex_ef.hex_82.Thm_GlobalTheory_CompanionTheory_EisTestFun_infiniteModule_ofFinite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Global.IdeleGroup
open PositivityTheory.RgEis PositivityTheory.RgEis.TF
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisTestFun
variable {k : Type} [Field k] [NumberField k]
namespace GlobalTheory.CompanionTheory.EisTestFun
theorem _root_.solution (b : (FiniteAdeleRing (𝓞 k) k)ˣ) :
    (ideleModule k (ofFinite b) : ℝ) = finiteModule (ofFinite b) := by
  rw [ideleModule_apply, infiniteModule_ofFinite, one_mul]
end GlobalTheory.CompanionTheory.EisTestFun

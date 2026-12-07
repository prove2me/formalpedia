-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TiArch.ti_infEmb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:16:44.727323+00:00
-- url     : https://prove2.me/submissions/8fac10e9-b20b-43dc-95eb-2fd76cfe4b1f

import Mathlib
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_65.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchSmoothCompTransposeInv
import Theorems.hex_c7.hex_69.Thm_GlobalTheory_CompanionTheory_TiArch_infEmb_fst
import Theorems.hex_6d.hex_07.Thm_GlobalTheory_CompanionTheory_TiArch_infEmb_snd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md Dt KA Set0 Coord LInv pt dia2 pri)
open GlobalTheory.CompanionTheory.UnfoldingAlt
open scoped NumberField.AdeleRing ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TiArch
open scoped ContDiff
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GlobalTheory.CompanionTheory.TiArch
theorem _root_.solution (x : archGroup K n) : ti (infEmb K n x) = infEmb K n (tiA x) := by
  apply Units.ext
  ext a b
  change (infEmb K n x)⁻¹.val b a = (infEmb K n (tiA x)) a b
  rw [← map_inv]
  refine Prod.ext ?_ ?_
  · apply (InfiniteAdeleRing.ringEquiv_mixedSpace K).injective
    rw [infEmb_fst, infEmb_fst]
    rfl
  · rw [infEmb_snd, infEmb_snd]
    exact congrFun (congrFun (Matrix.transpose_one (n := Fin n) (α := FiniteAdeleRing (𝓞 K) K)) a) b
end GlobalTheory.CompanionTheory.TiArch

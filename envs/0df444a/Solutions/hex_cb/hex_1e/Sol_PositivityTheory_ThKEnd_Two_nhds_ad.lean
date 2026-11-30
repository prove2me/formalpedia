-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Two.nhds_ad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:09:22.512389+00:00
-- url     : https://prove2.me/submissions/3eb95345-09aa-4581-8cbe-30df770337bf

import Definitions.hex_0e.hex_8b.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_ClosedEmb
import Definitions.hex_47.hex_92.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_RightOfFd
import Definitions.hex_84.hex_63.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_SiegelSetsSL2AdelicTie
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_32.hex_8b.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_NonarchFiniteAdeleRing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Two
open MeasureTheory Topology Filter Matrix NumberField IsDedekindDomain GroundTheory.Global
open scoped Pointwise MatrixGroups
variable (K : Type) [Field K] [NumberField K]
variable {K}
namespace PositivityTheory.ThKEnd.Two
theorem _root_.solution (O : Set (AdeleRing (𝓞 K) K)) (hO : O ∈ 𝓝 0) :
    ∃ ε > 0, ∃ U ∈ 𝓝 (0 : FiniteAdeleRing (𝓞 K) K), ∀ x, ‖pI K x‖ ≤ ε → pF K x ∈ U → x ∈ O := by
  obtain ⟨A, hA, U, hU, h⟩ := (mem_nhds_prod_iff (X := (w : InfinitePlace K) → w.Completion) (x := 0) (y := 0)).1 hO
  obtain ⟨ε, h0, h1⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hA
  exact ⟨ε, h0, U, hU, fun x a b => h ⟨h1 (mem_closedBall_zero_iff.2 a), b⟩⟩
end PositivityTheory.ThKEnd.Two

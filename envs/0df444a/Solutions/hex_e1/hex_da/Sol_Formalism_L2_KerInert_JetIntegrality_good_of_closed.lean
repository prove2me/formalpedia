-- Prove2me | solution 1 for Formalism.L2.KerInert.JetIntegrality.good_of_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:08:36.489479+00:00
-- url     : https://prove2.me/submissions/cf3bb0cd-5753-4865-8c16-a2ef895d2718

import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_5b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ThirdClauseIntegralCombination
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_b7.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_TestVectorMemSchwartzBruhat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open Formalism.L2.KerInert.JetIntegrality
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
variable {p : ℕ} [Fact p.Prime] {σ ι : Type*}
variable (δ : ι → MvPowerSeries σ ℂ_[p] →+ MvPowerSeries σ ℂ_[p])
namespace Formalism.L2.KerInert.JetIntegrality
theorem _root_.solution (S : Set (MvPowerSeries σ ℂ_[p]))
    (h0 : ∀ G ∈ S, IsIntP (MvPowerSeries.constantCoeff G)) (hd : ∀ G ∈ S, ∀ j, δ j G ∈ S) :
    ∀ G ∈ S, Good δ G := by
  intro G hG l
  apply h0
  induction l with
  | nil => exact hG
  | cons j l ih => exact hd _ ih j
end Formalism.L2.KerInert.JetIntegrality

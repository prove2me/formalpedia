-- Prove2me | solution 1 for Formalism.L2.KerInert.JetIntegrality.good_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:15:07.090488+00:00
-- url     : https://prove2.me/submissions/4c400f45-06c8-4c81-982e-aa49c5ee201b

import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_5b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ThirdClauseIntegralCombination
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_b7.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_TestVectorMemSchwartzBruhat
import Theorems.hex_03.hex_94.Thm_Formalism_L2_KerInert_JetIntegrality_isPadicIntegral_zero
import Theorems.hex_12.hex_05.Thm_Formalism_L2_KerInert_JetIntegrality_isPadicIntegral_one
import Theorems.hex_e1.hex_da.Thm_Formalism_L2_KerInert_JetIntegrality_good_of_closed
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one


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
variable {δ}
namespace Formalism.L2.KerInert.JetIntegrality
theorem _root_.solution (h1 : ∀ j, δ j 1 = 0) : Good δ (1 : MvPowerSeries σ ℂ_[p]) := by
  refine good_of_closed δ {G | G = 1 ∨ G = 0} ?_ ?_ 1 (Or.inl rfl)
  · rintro G (rfl | rfl)
    · rw [map_one]; exact isPadicIntegral_one
    · rw [map_zero]; exact isPadicIntegral_zero
  · rintro G (rfl | rfl) j
    · exact Or.inr (h1 j)
    · exact Or.inr (map_zero _)
end Formalism.L2.KerInert.JetIntegrality

-- Prove2me | solution 1 for Formalism.L2.KerInert.JetIntegrality.good_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:42:14.443168+00:00
-- url     : https://prove2.me/submissions/2529bb60-074e-42b3-9c2a-605751a1ba82

import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_5b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ThirdClauseIntegralCombination
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_b7.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_TestVectorMemSchwartzBruhat
import Theorems.hex_64.hex_1c.Thm_Formalism_L2_KerInert_JetIntegrality_good_mul
import Theorems.hex_f3.hex_1b.Thm_Formalism_L2_KerInert_JetIntegrality_good_one
import Theorems.hex_37.hex_c0.Thm_Formalism_BasicNotions_Loc_GoodCoef_good_one
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_fa.hex_e6.Thm_Formalism_FG_InjVAux_good_one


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
theorem _root_.solution {α : Type*} (hmul : ∀ j F G, δ j (F * G) = δ j F * G + F * δ j G) (h1 : ∀ j, δ j 1 = 0)
    (s : Finset α) (f : α → MvPowerSeries σ ℂ_[p]) (h : ∀ a ∈ s, Good δ (f a)) : Good δ (∏ a ∈ s, f a) :=
  Finset.prod_induction f (Good δ) (fun _ _ ha hb => good_mul hmul ha hb) (good_one h1) h
end Formalism.L2.KerInert.JetIntegrality

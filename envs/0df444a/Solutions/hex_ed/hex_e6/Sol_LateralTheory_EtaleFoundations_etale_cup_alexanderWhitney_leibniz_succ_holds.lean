-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.etale_cup_alexanderWhitney_leibniz_succ_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T13:57:25.349155+00:00
-- url     : https://prove2.me/submissions/a704eaf3-f67b-4339-93e8-60ea2df7253b

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_7c.hex_50.Def_Development_EtaleCohomology_TateTwists_EtaleCupAlexanderWhitneyLeibnizOfSucc
import Definitions.hex_4d.hex_57.Def_Development_EtaleCohomology_TateTwists_EtaleAlexanderWhitneyCupLeibnizOfPairing
import Definitions.hex_7b.hex_b8.Def_Development_EtaleCohomology_TateTwists_EtaleCupAlexanderWhitneyLeibnizSuccHolds
import Theorems.hex_d0.hex_26.Thm_LateralTheory_EtaleFoundations_awleib_ev_smul
import Theorems.hex_2b.hex_a3.Thm_LateralTheory_EtaleFoundations_etaleAlexanderWhitneyCup_leibniz_of_pairing
import Theorems.hex_de.hex_84.Thm_P2M_LateralTheory_EtaleFoundations_ev_add__3f593feb1283


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations
namespace LateralTheory.EtaleFoundations
theorem _root_.solution : EtaleAlexanderWhitneyLeibnizPositiveSimplexDegree := by
  intro R _ I J K μ E n m k n₁ m₁ k₁ hk hn hm hk₁ hk₂ α β γ γ₁ γ₂ ha h1 h2 P w h U x
  subst hn hm
  obtain rfl : k₁ = k + 1 := by omega
  have e := LateralTheory.EtaleFoundations.etaleAlexanderWhitneyCup_leibniz_of_pairing R μ hk α β γ γ₁ γ₂ ha h1 h2
  rw [e, ev_add', awleib_ev_smul]
end LateralTheory.EtaleFoundations

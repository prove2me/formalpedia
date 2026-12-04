-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatCHyp.xi_dvd_fontaine_t
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:36:43.694435+00:00
-- url     : https://prove2.me/submissions/d18c41b0-0211-4ef3-b218-b96f48132738

import Mathlib
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_85.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsAdicCompleteOfEquiv
import Theorems.hex_dc.hex_0e.Thm_GlobalTheory_CompanionTheory_LatCHyp_span_xiB
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatCHyp
variable (l : ℕ) [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.LatCHyp
theorem _root_.solution : xiB l ∣ tBdR l :=
  Ideal.mem_span_singleton.1 ((span_xiB l).symm ▸ Ideal.mem_span_singleton_self _)
end GlobalTheory.CompanionTheory.LatCHyp

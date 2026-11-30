-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.torus_mem_fldF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:59:51.23783+00:00
-- url     : https://prove2.me/submissions/6f86dbdc-6453-4ee0-a2b8-b29f4aab5422

import Mathlib
import Definitions.hex_f0.hex_e0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_RaTpowSinglePow
import Definitions.hex_7c.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivationCommutesWithTraceStatement
import Definitions.hex_aa.hex_fb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ResidFinPf
import Definitions.hex_7a.hex_7b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_TorusMemFldF
import Theorems.hex_36.hex_73.Thm_CrystallineSemistableComparison_Pb_fldF_findim_pf_mem
import Theorems.hex_55.hex_28.Thm_CrystallineSemistableComparison_Pb_torusS_le_univ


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
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
variable {K : Type} [Field K] {R : Type} [CommRing R] [IsDomain R] [Algebra K R] {n : ℕ}
namespace CrystallineSemistableComparison.Pb
theorem _root_.solution (t : Fin (n + 1) → Rˣ) (S : Finset (Fin (n + 2))) :
    ∀ r ∈ torusS K t S, algebraMap R (FractionRing R) r ∈ fldF K t := fun r hr =>
  fldF_findim_pf_mem t r (torusS_le_univ t S hr)
end CrystallineSemistableComparison.Pb

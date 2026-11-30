-- Prove2me | Theorems.hex_29.hex_09.Thm_CrystallineSemistableComparison_Pb_prod_inv_mem
-- name    : CrystallineSemistableComparison.Pb.prod_inv_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:30:36.553617+00:00
-- url     : https://prove2.me/theorems/2909ab09-38c4-5caf-b790-7b5c88853589
-- title:
--   Pb: prod inv mem
-- statement:
--   The Pb construction uses the prod inv mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/RaTpowSinglePow.lean#L226-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/RaTpowSinglePow.lean#L226-L230

import Mathlib
import Definitions.hex_30.hex_f7.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_SeamDefs
import Definitions.hex_f0.hex_e0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_RaTpowSinglePow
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
variable {K : Type} [Field K] {R : Type} [CommRing R] [Algebra K R] {n : ℕ}

theorem CrystallineSemistableComparison.Pb.prod_inv_mem (t : Fin (n + 1) → Rˣ) :
    (((∏ k, t k)⁻¹ : Rˣ) : R) ∈ torusS K t Finset.univ := by sorry

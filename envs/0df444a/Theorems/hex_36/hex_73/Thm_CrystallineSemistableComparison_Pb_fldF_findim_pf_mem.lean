-- Prove2me | Theorems.hex_36.hex_73.Thm_CrystallineSemistableComparison_Pb_fldF_findim_pf_mem
-- name    : CrystallineSemistableComparison.Pb.fldF_findim_pf_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:49:16.027279+00:00
-- url     : https://prove2.me/theorems/3673f096-9231-549f-bace-131c9ff91bc3
-- title:
--   Pb: fld F findim pf mem
-- statement:
--   The Pb construction uses the fld F findim pf mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/ResidFinPf.lean#L23-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/ResidFinPf.lean#L23-L37

import Mathlib
import Definitions.hex_f0.hex_e0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_RaTpowSinglePow
import Definitions.hex_aa.hex_fb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ResidFinPf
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

theorem CrystallineSemistableComparison.Pb.fldF_findim_pf_mem (t : Fin (n + 1) → Rˣ) :
    ∀ r ∈ torusS K t Finset.univ, algebraMap R (FractionRing R) r ∈ fldF K t := by sorry

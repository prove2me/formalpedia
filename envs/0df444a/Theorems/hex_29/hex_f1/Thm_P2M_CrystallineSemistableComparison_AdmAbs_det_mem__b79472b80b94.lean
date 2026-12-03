-- Prove2me | Theorems.hex_29.hex_f1.Thm_P2M_CrystallineSemistableComparison_AdmAbs_det_mem__b79472b80b94
-- name    : P2M_CrystallineSemistableComparison_AdmAbs_det_mem__b79472b80b94
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T23:45:45.719277+00:00
-- url     : https://prove2.me/theorems/29f13edf-1c8f-5be6-853d-4aefde5ef02a
-- title:
--   P2 M Crystalline Semistable Comparison Adm Abs det mem  b79472b80b94: P2 M Crystalline Semistable Comparison Adm Abs det mem  b79472b80b94
-- statement:
--   The P2 M Crystalline Semistable Comparison Adm Abs det mem  b79472b80b94 construction uses the P2 M Crystalline Semistable Comparison Adm Abs det mem  b79472b80b94 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AdmissibleMinors/AdmAbs.lean#L127-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AdmissibleMinors/AdmAbs.lean#L127-L136

import Mathlib
import Definitions.hex_09.hex_6b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsTailAlt
import Definitions.hex_8c.hex_ba.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdmissibleMinors_AdmAbs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open CrystallineSemistableComparison CrystallineSemistableComparison.AdmAbs
variable {F : Type*} [Field F] {Γ : Type*} (σ : Γ → F →+* F) (S : Subring F) {X : Type*}
omit [Field F]

theorem P2M_CrystallineSemistableComparison_AdmAbs_det_mem__b79472b80b94 [Field F] (S : Subring F) {a : ℕ} (A : Matrix (Fin a) (Fin a) F) (hA : ∀ i j, A i j ∈ S) :
    A.det ∈ S ∧ ∀ i j, A.adjugate i j ∈ S := by sorry

alias «CrystallineSemistableComparison».«AdmAbs».«det_mem'» := P2M_CrystallineSemistableComparison_AdmAbs_det_mem__b79472b80b94

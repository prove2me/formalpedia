-- Prove2me | Theorems.hex_25.hex_ec.Thm_LateralTheory_CohomologicalPurity_Hz_coeq_elem
-- name    : LateralTheory.CohomologicalPurity.Hz.coeq_elem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:44:04.819962+00:00
-- url     : https://prove2.me/theorems/25ec634b-9e23-5b63-bf21-d75ae6eb3eee
-- title:
--   Hz: coeq elem
-- statement:
--   The Hz construction uses the coeq elem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafCoeqPf.lean#L8-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafCoeqPf.lean#L8-L48

import Definitions.hex_32.hex_49.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHensCutDef
import Definitions.hex_88.hex_34.Def_Development_EtaleCohomology_CohomologicalPurity_LeafCoeqPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Hz

theorem LateralTheory.CohomologicalPurity.Hz.coeq_elem {A S S' : Type} [CommRing A] [CommRing S] [CommRing S'] (φ : A →+* S) (φ' : A →+* S')
    (I : Ideal A) (u v : S →+* S') (hφ : Good φ I) (hu : u.comp φ = φ') (hv : v.comp φ = φ') :
    ∃ e : S', (∀ s, (v s - u s) * e = 0) ∧ e - 1 ∈ I.map φ' := by sorry

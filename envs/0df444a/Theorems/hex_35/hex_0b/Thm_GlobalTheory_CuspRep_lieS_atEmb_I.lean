-- Prove2me | Theorems.hex_35.hex_0b.Thm_GlobalTheory_CuspRep_lieS_atEmb_I
-- name    : GlobalTheory.CuspRep.lieS_atEmb_I
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:19:39.271529+00:00
-- url     : https://prove2.me/theorems/350b6a58-f3a9-442a-ad61-382143d6df34
-- title:
--   Cusp Rep: lie S at Emb I
-- statement:
--   The Cusp Rep construction uses the lie S at Emb I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CommuteCapOfCommuteEop.lean#L37-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CommuteCapOfCommuteEop.lean#L37-L42

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_fb.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CommuteCapOfCommuteEop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.CuspRep
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.CuspRep.lieS_atEmb_I (τ : E →+* ℂ) (i j : Fin a) :
    lieS E a i j (atEmb τ Complex.I) = Complex.I • (Eop τ i j - Eop (ComplexEmbedding.conjugate τ) i j) := by sorry

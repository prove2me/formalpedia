-- Prove2me | Theorems.hex_39.hex_d8.Thm_GlobalTheory_PlaceSum_adicAbv_natCast_ne_one_iff
-- name    : GlobalTheory.PlaceSum.adicAbv_natCast_ne_one_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:45:06.07948+00:00
-- url     : https://prove2.me/theorems/39d8a94e-9a68-5f59-81a9-b513c1e1421c
-- title:
--   Place Sum: adic Abv nat Cast ne one iff
-- statement:
--   The Place Sum construction uses the adic Abv nat Cast ne one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteSetResidueLogBound.lean#L45-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteSetResidueLogBound.lean#L45-L49

import Mathlib
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DegFrame
import Definitions.hex_5b.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteSetResidueLogBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.ShFam.Pad
open GlobalTheory GlobalTheory.PlaceSum
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.PlaceSum.adicAbv_natCast_ne_one_iff (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
    HeightOneSpectrum.adicAbv F v (n : F) ≠ 1 ↔ (n : 𝓞 F) ∈ v.asIdeal := by sorry

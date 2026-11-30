-- Prove2me | Theorems.hex_17.hex_57.Thm_GlobalTheory_qz_torsion_zmod_embedding
-- name    : GlobalTheory.qz_torsion_zmod_embedding
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:34:50.193801+00:00
-- url     : https://prove2.me/theorems/17574ef5-6f63-5296-8a2f-d3837dba0017
-- title:
--   Global Theory: qz torsion zmod embedding
-- statement:
--   The Global Theory construction uses the qz torsion zmod embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/QzTorsionZmodEmbedding.lean#L42-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/QzTorsionZmodEmbedding.lean#L42-L99

import Mathlib
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_64.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QzTorsionZmodEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology
open GlobalTheory

theorem GlobalTheory.qz_torsion_zmod_embedding (l : ℕ) [Fact l.Prime] :
    (∀ a : QZ l, ∃ r : ℕ, (l : ℤ_[l]) ^ r • a = 0) ∧
    ∀ r : ℕ, ∃ ι : ZMod (l ^ r) →+ QZ l, Function.Injective ι ∧
      (∀ a : QZ l, (l : ℤ_[l]) ^ r • a = 0 ↔ a ∈ Set.range ι) ∧
      ∀ (x : ℤ_[l]) (y : ZMod (l ^ r)), ι (PadicInt.toZModPow r x * y) = x • ι y := by sorry

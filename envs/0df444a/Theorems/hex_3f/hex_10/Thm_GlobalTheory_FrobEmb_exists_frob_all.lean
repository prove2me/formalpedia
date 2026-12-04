-- Prove2me | Theorems.hex_3f.hex_10.Thm_GlobalTheory_FrobEmb_exists_frob_all
-- name    : GlobalTheory.FrobEmb.exists_frob_all
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:53:20.965482+00:00
-- url     : https://prove2.me/theorems/3f101093-2017-5af8-8a5e-c3b7e19dd0e2
-- title:
--   Frob Emb: exists frob all
-- statement:
--   The Frob Emb construction uses the exists frob all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusPowerEmbedding.lean#L12-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusPowerEmbedding.lean#L12-L25

import Mathlib
import Definitions.hex_33.hex_a2.Def_Formalism_SharpRestriction_Divisibility_WeightThresholdDefs
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_d4.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlTieOfInertCore
import Definitions.hex_5f.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPowerEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsLocalRing Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.DegreeFormula
set_option linter.style.haveILetI false
open GlobalTheory GlobalTheory.FrobEmb

theorem GlobalTheory.FrobEmb.exists_frob_all (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
    (hc : ∀ a b : E ≃ₐ[ℚ] E, a * b = b * a) (p : ℕ) (hp : p.Prime) :
    ∃ σ : E ≃ₐ[ℚ] E, ∀ (P : Ideal (𝓞 E)) [P.IsPrime] [P.LiesOver (Ideal.span {(p : ℤ)})], IsArithFrobAt ℤ σ P := by sorry

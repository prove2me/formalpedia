-- Prove2me | Theorems.hex_3e.hex_9e.Thm_GlobalTheory_UnramifiedConj_le_map_comap_of_le_conj
-- name    : GlobalTheory.UnramifiedConj.le_map_comap_of_le_conj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:42:05.406449+00:00
-- url     : https://prove2.me/theorems/3e9e9dec-d77c-4c77-8ae3-bef735ff16bd
-- title:
--   Unramified Conj: le map comap of le conj
-- statement:
--   The Unramified Conj construction uses the le map comap of le conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LeMapComapOfLeConjMaximalCmData.lean#L36-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LeMapComapOfLeConjMaximalCmData.lean#L36-L96

import Mathlib
import Definitions.hex_28.hex_e3.Def_Formalism_LocalRingCardinality_DataSpaces
import Definitions.hex_96.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeMapComapOfLeConjMaximalCmData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.UnramifiedConj

theorem GlobalTheory.UnramifiedConj.le_map_comap_of_le_conj (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E] (hc : Formalism.BasicNotions.CMData F E) (P Q : Ideal (𝓞 E)) (hQ : Q.IsMaximal)
    (h1 : P ≤ Q) (h2 : P ≤ Q.comap (RingOfIntegers.mapRingHom (starRingEnd E))) :
    P ≤ Ideal.map (algebraMap (𝓞 F) (𝓞 E)) (Q.comap (algebraMap (𝓞 F) (𝓞 E))) := by sorry

-- Prove2me | solution 1 for GlobalTheory.T.le_map_comap_of_le_conj_maximal_cmData
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:17:55.352226+00:00
-- url     : https://prove2.me/submissions/e9d1b9d6-7fd2-49fc-af64-7397f0e4a6ed

import Mathlib
import Definitions.hex_96.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeMapComapOfLeConjMaximalCmData
import Definitions.hex_28.hex_e3.Def_Formalism_LocalRingCardinality_DataSpaces
import Definitions.hex_b1.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeMapComapOfLeConjMaximalCmDataStatement
import Theorems.hex_3e.hex_9e.Thm_GlobalTheory_UnramifiedConj_le_map_comap_of_le_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E], Formalism.BasicNotions.CMData F E → ∀ (P Q : Ideal (𝓞 E)), Q.IsMaximal → P ≤ Q → P ≤ Q.comap (RingOfIntegers.mapRingHom (starRingEnd E)) → P ≤ Ideal.map (algebraMap (𝓞 F) (𝓞 E)) (Q.comap (algebraMap (𝓞 F) (𝓞 E))) := by
  first | exact @GlobalTheory.UnramifiedConj.le_map_comap_of_le_conj | exact GlobalTheory.UnramifiedConj.le_map_comap_of_le_conj | (intros; apply GlobalTheory.UnramifiedConj.le_map_comap_of_le_conj <;> assumption)
end _root_.GlobalTheory.T

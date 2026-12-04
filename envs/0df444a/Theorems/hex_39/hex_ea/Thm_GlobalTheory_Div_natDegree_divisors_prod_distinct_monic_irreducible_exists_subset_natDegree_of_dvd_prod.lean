-- Prove2me | Theorems.hex_39.hex_ea.Thm_GlobalTheory_Div_natDegree_divisors_prod_distinct_monic_irreducible_exists_subset_natDegree_of_dvd_prod
-- name    : GlobalTheory.Div.natDegree_divisors_prod_distinct_monic_irreducible.exists_subset_natDegree_of_dvd_prod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:28:44.114722+00:00
-- url     : https://prove2.me/theorems/39ea9b01-1a06-53e3-9c2b-092b13c8f81c
-- title:
--   nat Degree divisors prod distinct monic irreducible: exists subset nat Degree of dvd prod
-- statement:
--   The nat Degree divisors prod distinct monic irreducible construction uses the exists subset nat Degree of dvd prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NatDegreeDivisorsProdDistinctMonicIrreducible.lean#L10-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NatDegreeDivisorsProdDistinctMonicIrreducible.lean#L10-L36

import Mathlib
import Definitions.hex_6a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabelsCharOne
import Definitions.hex_62.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterFormula
import Definitions.hex_eb.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesLabelExistsUniqueGLn
import Definitions.hex_5f.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatDegreeDivisorsProdDistinctMonicIrreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters GlobalTheory.ParamLabel
open GlobalTheory GlobalTheory.Div GlobalTheory.Div.natDegree_divisors_prod_distinct_monic_irreducible

theorem GlobalTheory.Div.natDegree_divisors_prod_distinct_monic_irreducible.exists_subset_natDegree_of_dvd_prod {k : Type} [Field k] {ι : Type} (P : ι → k[X])
    (hP : ∀ c, Irreducible (P c)) (s : Finset ι) :
    ∀ q : k[X], q ∣ ∏ c ∈ s, P c → ∃ A : Finset ι, A ⊆ s ∧ ∑ c ∈ A, (P c).natDegree = q.natDegree := by sorry

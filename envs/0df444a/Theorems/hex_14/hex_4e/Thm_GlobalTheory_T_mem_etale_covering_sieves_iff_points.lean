-- Prove2me | Theorems.hex_14.hex_4e.Thm_GlobalTheory_T_mem_etale_covering_sieves_iff_points
-- name    : GlobalTheory.T.mem_etale_covering_sieves_iff_points
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:37:00.050023+00:00
-- url     : https://prove2.me/theorems/144e5be7-12d2-5787-b96a-559f03b0c321
-- title:
--   T: mem etale covering sieves iff points
-- statement:
--   The T construction uses the mem etale covering sieves iff points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleMemIffPointsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleMemIffPointsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_c7.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleMemIffPoints
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_bb.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleMemIffPointsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mem_etale_covering_sieves_iff_points : ∀ (U : Scheme.{0}) (S : Sieve U), S ∈ Scheme.etaleTopology.{0} U ↔ ∀ u : U, ∃ (V : Scheme.{0}) (j : V ⟶ U) (v : V), Etale j ∧ j v = u ∧ S.arrows j := by sorry

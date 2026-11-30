-- Prove2me | Theorems.hex_15.hex_35.Thm_GlobalTheory_T_restrictScalars_resolution_comparison
-- name    : GlobalTheory.T.restrictScalars_resolution_comparison
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T01:33:15.75545+00:00
-- url     : https://prove2.me/theorems/1535db90-1338-5719-ad82-491b8fed6498
-- title:
--   T: restrict Scalars resolution comparison
-- statement:
--   The T construction uses the restrict Scalars resolution comparison property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictScalarsResolutionComparisonStatement.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictScalarsResolutionComparisonStatement.lean#L9-L13

import Mathlib
import Definitions.hex_75.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictScalarsResolutionComparison
import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_69.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrPreservesHomology
import Definitions.hex_94.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictScalarsResolutionComparisonStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.restrictScalars_resolution_comparison : ∀ (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S) (F : Shv S), ∃ ρ : SemiMap (res S F) (res R ((restr φ).obj F)), (∀ (U : Scheme.{0}) (a : Sec F U), ρ.app U 0 (Sec.map (resι S F) a) = Sec.map (resι R ((restr φ).obj F)) (show Sec ((restr φ).obj F) U from a)) ∧ ∀ (E : Spc) (n : ℤ), Function.Bijective (ρ.op.app E n) := by sorry

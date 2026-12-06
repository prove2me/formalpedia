-- Prove2me | Theorems.hex_08.hex_a4.Thm_P2M_GlobalTheory_T_isCuspidal_of_isCuspForm__8a4efa2af832
-- name    : P2M_GlobalTheory_T_isCuspidal_of_isCuspForm__8a4efa2af832
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:52:35.278928+00:00
-- url     : https://prove2.me/theorems/08a40107-80ff-598b-9058-8abc7e975a87
-- title:
--   P2 M Global Theory T is Cuspidal of is Cusp Form  8a4efa2af832: P2 M Global Theory T is Cuspidal of is Cusp Form  8a4efa2af832
-- statement:
--   The P2 M Global Theory T is Cuspidal of is Cusp Form  8a4efa2af832 construction uses the P2 M Global Theory T is Cuspidal of is Cusp Form  8a4efa2af832 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermEqZeroStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermEqZeroStatement.lean#L8-L9

import Mathlib
import Definitions.hex_8f.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermEqZero
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_f4.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermEqZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep Formalism.UG GlobalTheory.LFun Matrix
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_isCuspidal_of_isCuspForm__8a4efa2af832 : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (φ : Sm E a), IsCuspForm φ → GroundTheory.Automorphic.AutomorphicForm.IsCuspidal (K := E) (n := a) φ.1 := by sorry

alias «GlobalTheory».«T».«isCuspidal_of_isCuspForm'» := P2M_GlobalTheory_T_isCuspidal_of_isCuspForm__8a4efa2af832

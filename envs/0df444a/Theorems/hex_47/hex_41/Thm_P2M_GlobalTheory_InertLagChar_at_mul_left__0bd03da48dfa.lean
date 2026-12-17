-- Prove2me | Theorems.hex_47.hex_41.Thm_P2M_GlobalTheory_InertLagChar_at_mul_left__0bd03da48dfa
-- name    : P2M_GlobalTheory_InertLagChar_at_mul_left__0bd03da48dfa
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:17:58.619548+00:00
-- url     : https://prove2.me/theorems/4741ae06-b99c-5219-9d66-90236ea541e4
-- title:
--   P2 M Global Theory Inert Lag Char at mul left  0bd03da48dfa: P2 M Global Theory Inert Lag Char at mul left  0bd03da48dfa
-- statement:
--   The P2 M Global Theory Inert Lag Char at mul left  0bd03da48dfa construction uses the P2 M Global Theory Inert Lag Char at mul left  0bd03da48dfa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledWeilOperatorDiagonalIntegralHeisenbergPoi.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledWeilOperatorDiagonalIntegralHeisenbergPoi.lean#L14-L16

import Mathlib
import Definitions.hex_7a.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagWZero
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_09.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeisenbergActsByLocalSchrodinger
import Definitions.hex_ac.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerPreservesSchwartzBruhat
import Definitions.hex_de.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticFormEqZeroOfLagrangianAtPlace
import Definitions.hex_0d.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdaptedPlaneSeesaw
import Definitions.hex_f0.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledWeilOperatorDiagonalIntegralHeisenbergPoi
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels MeasureTheory GlobalTheory.LatVac GlobalTheory.InertVacLag GlobalTheory.InertLagChar
open scoped TensorProduct Matrix GlobalTheory.VacAny
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.InertLagChar

theorem P2M_GlobalTheory_InertLagChar_at_mul_left__0bd03da48dfa {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {v : Pl F}
    {a b c : Type} [Fintype b] (P : Matrix a b (AE F E)) {z : Matrix b c (AE F E)} (hz : At (evFin F v) z) :
    At (evFin F v) (P * z) := by sorry

alias «GlobalTheory».«InertLagChar».«at_mul_left'» := P2M_GlobalTheory_InertLagChar_at_mul_left__0bd03da48dfa

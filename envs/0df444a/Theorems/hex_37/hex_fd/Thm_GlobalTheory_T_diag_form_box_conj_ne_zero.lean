-- Prove2me | Theorems.hex_37.hex_fd.Thm_GlobalTheory_T_diag_form_box_conj_ne_zero
-- name    : GlobalTheory.T.diag_form_box_conj_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:47:34.895644+00:00
-- url     : https://prove2.me/theorems/37fd860b-e650-5cc1-b84b-1a0e98fe21bf
-- title:
--   T: diag form box conj ne zero
-- statement:
--   The T construction uses the diag form box conj ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagFormBoxConjNeZeroStatement.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagFormBoxConjNeZeroStatement.lean#L20-L22

import Mathlib
import Definitions.hex_43.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagFormBoxConjNeZero
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_5b.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsDblOf
import Definitions.hex_ea.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjLinApply
import Definitions.hex_53.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicWeilRepSchrodingerModelUnique
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_ec.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerRestriction
import Definitions.hex_93.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StarMemAdelicSchwartzSpaceNumberField
import Definitions.hex_ea.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalLagrangianInvariantForm
import Definitions.hex_eb.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagFormBoxConjNeZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.MixXChar GlobalTheory.DblEval
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.diag_form_box_conj_ne_zero : ∀ (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ] (g : (κ → AF F) → ℂ),
    g ∈ schA F κ → g ≠ 0 → GlobalTheory.DiagForm.lDiag F κ (boxFun g (fun x => starRingEnd ℂ (g x))) ≠ 0 := by sorry

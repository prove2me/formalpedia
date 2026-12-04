-- Prove2me | Theorems.hex_06.hex_dc.Thm_GlobalTheory_JSW_sum_pos_superdiag
-- name    : GlobalTheory.JSW.sum_pos_superdiag
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:57:19.772349+00:00
-- url     : https://prove2.me/theorems/06dc4d8e-dec6-5e72-8891-a39852c9c392
-- title:
--   JSW: sum pos superdiag
-- statement:
--   The JSW construction uses the sum pos superdiag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WhitMulLocGLDiagPowOfFixed.lean#L109-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WhitMulLocGLDiagPowOfFixed.lean#L109-L126

import Mathlib
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_a0.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShintaniFormulaStatement
import Definitions.hex_25.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFormGLContinuous
import Definitions.hex_b4.hex_91.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Functional
import Definitions.hex_62.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhitMulLocGLDiagPowOfFixed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.LFun GlobalTheory.PRep Formalism.UG
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.MultiplicityOne
open GlobalTheory GlobalTheory.JSW
variable {E : Type} [Field E] [NumberField E] {a : ℕ}

theorem GlobalTheory.JSW.sum_pos_superdiag {M : Type} [AddCommMonoid M] (f : Fin a → Fin a → M) :
    ∑ p ∈ Finset.univ.filter (fun p : Pos a => (p.1.2 : ℕ) = p.1.1 + 1 ∧ 0 ≤ (p.1.2 : ℕ)), f p.1.1 p.1.2 =
      ∑ i : Fin a, ∑ j ∈ Finset.univ.filter (fun j : Fin a => (j : ℕ) = (i : ℕ) + 1), f i j := by sorry

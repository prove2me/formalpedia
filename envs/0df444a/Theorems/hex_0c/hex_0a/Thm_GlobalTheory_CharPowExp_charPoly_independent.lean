-- Prove2me | Theorems.hex_0c.hex_0a.Thm_GlobalTheory_CharPowExp_charPoly_independent
-- name    : GlobalTheory.CharPowExp.charPoly_independent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:30:50.166817+00:00
-- url     : https://prove2.me/theorems/0c0a2bbd-8fb7-5465-a47f-b7875e5da0a5
-- title:
--   Char Pow Exp: char Poly independent
-- statement:
--   The Char Pow Exp construction uses the char Poly independent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterPolynomialCoefficientsInvariant.lean#L13-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterPolynomialCoefficientsInvariant.lean#L13-L24

import Mathlib
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
import Definitions.hex_a4.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentialPolynomialCharSpanStatement
import Definitions.hex_13.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpansionRestrictionTwoCharactersStatement
import Definitions.hex_ca.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterPolynomialCoefficientsInvariant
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.CharPowExp
open Polynomial

theorem GlobalTheory.CharPowExp.charPoly_independent (G : Type) [CommGroup G] (L : G → ℝ) (hL : ∀ x y, L (x * y) = L x + L y) (h0 : ∃ t, L t ≠ 0)
    (ι : Type) [Fintype ι] (χ : ι → G →* ℂˣ) (hχ : Function.Injective χ) (P : ι → ℂ[X])
    (h : ∀ t, ∑ i, (P i).eval ((L t : ℝ) : ℂ) * ((χ i t : ℂˣ) : ℂ) = 0) : ∀ i, P i = 0 := by sorry

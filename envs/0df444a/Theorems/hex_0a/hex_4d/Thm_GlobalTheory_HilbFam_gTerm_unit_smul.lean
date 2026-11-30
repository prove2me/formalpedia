-- Prove2me | Theorems.hex_0a.hex_4d.Thm_GlobalTheory_HilbFam_gTerm_unit_smul
-- name    : GlobalTheory.HilbFam.gTerm_unit_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T14:22:40.727072+00:00
-- url     : https://prove2.me/theorems/0a4dbd07-86f9-4665-9aaa-fa20b5ab0e36
-- title:
--   Hilb Fam: g Term unit smul
-- statement:
--   The Hilb Fam construction uses the g Term unit smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertEisensteinSummandUnitSmul.lean#L27-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertEisensteinSummandUnitSmul.lean#L27-L38

import Mathlib
import Definitions.hex_e5.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasLevelStd
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_99.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertEisensteinSummandUnitSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField UpperHalfPlane GlobalTheory.HilbFam GlobalTheory.QFam
open GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization (Emb Frac latM qPow upperHalf cK omegaFactor IsPartialZeta HasExpansion)
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (iterD partialD)
open scoped Classical MatrixGroups nonZeroDivisors
open GlobalTheory GlobalTheory.HilbFam
set_option autoImplicit false
open NumberField UpperHalfPlane
open scoped Classical MatrixGroups nonZeroDivisors

theorem GlobalTheory.HilbFam.gTerm_unit_smul : ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (k : ℕ) (σ : ℂ) (b a : _root_.GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization.Emb F → ℂ)
    (ε : (𝓞 F)ˣ) (x : Fin 2 → F), Even k → _root_.GlobalTheory.HilbFam.gTerm k σ b a (ε • x) = _root_.GlobalTheory.HilbFam.gTerm k σ b a x := by sorry

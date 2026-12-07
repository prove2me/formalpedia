-- Prove2me | Theorems.hex_06.hex_a9.Thm_GlobalTheory_FracIdealIndex_relIndex_smul_eq_absNorm
-- name    : GlobalTheory.FracIdealIndex.relIndex_smul_eq_absNorm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T18:54:35.743152+00:00
-- url     : https://prove2.me/theorems/06a95810-016e-509e-8247-6c3e5723f62c
-- title:
--   Frac Ideal Index: rel Index smul eq abs Norm
-- statement:
--   The Frac Ideal Index construction uses the rel Index smul eq abs Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelIndexIdealSmulFractionalIdealEqAbsNormNumberF.lean#L11-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelIndexIdealSmulFractionalIdealEqAbsNormNumberF.lean#L11-L50

import Mathlib
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_21.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexIdealSmulFractionalIdealEqAbsNormNumberF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HermTools GlobalTheory.HilbertSamuel GlobalTheory.HSChoice GlobalTheory.HSShort
set_option autoImplicit false
open GlobalTheory GlobalTheory.FracIdealIndex

theorem GlobalTheory.FracIdealIndex.relIndex_smul_eq_absNorm : ∀ (F : Type) [Field F] [NumberField F] (I : Submodule (𝓞 F) F) (p : Ideal (𝓞 F)), p ≠ ⊥ → I ≠ ⊥ → (∃ c : 𝓞 F, c ≠ 0 ∧ ∀ y ∈ I, c • y ∈ (1 : Submodule (𝓞 F) F)) → (p • I).toAddSubgroup.relIndex I.toAddSubgroup = Ideal.absNorm p := by sorry

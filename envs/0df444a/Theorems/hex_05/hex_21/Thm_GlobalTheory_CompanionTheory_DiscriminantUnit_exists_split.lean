-- Prove2me | Theorems.hex_05.hex_21.Thm_GlobalTheory_CompanionTheory_DiscriminantUnit_exists_split
-- name    : GlobalTheory.CompanionTheory.DiscriminantUnit.exists_split
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:25:26.983679+00:00
-- url     : https://prove2.me/theorems/052103c0-3b42-5cf2-bf46-68f96de18781
-- title:
--   Discriminant Unit: exists split
-- statement:
--   The Discriminant Unit construction uses the exists split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedQuadraticConditionFour.lean#L189-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedQuadraticConditionFour.lean#L189-L232

import Mathlib
import Definitions.hex_b6.hex_90.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_QuadAtOf
import Definitions.hex_d6.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedQuadraticConditionFour
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DiscriminantUnit
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen PositivityTheory.SiegelWeilFormula.Gunr
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.CompanionTheory.DiscriminantUnit.exists_split {d : ℕ} {bs : Module.Basis (Fin d) F E} {v : HeightOneSpectrum (𝓞 F)}
    {S : Subring (Fv F v ⊗[F] E)} {σS : S →+* S} {ϖ : v.adicCompletionIntegers F}
    (hH : QuadHyp σ bs v S σS ϖ) :
    ∃ u : S, IsUnit (u - σS u) ∧ ∀ a, ∃ x y, σS x = x ∧ σS y = y ∧ a = x + y * u := by sorry

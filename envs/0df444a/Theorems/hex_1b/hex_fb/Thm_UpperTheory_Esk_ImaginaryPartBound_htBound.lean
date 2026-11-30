-- Prove2me | Theorems.hex_1b.hex_fb.Thm_UpperTheory_Esk_ImaginaryPartBound_htBound
-- name    : UpperTheory.Esk.ImaginaryPartBound.htBound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:13:06.202804+00:00
-- url     : https://prove2.me/theorems/1bfb5e23-7027-4641-95f8-343855b65bd5
-- title:
--   Imaginary Part Bound: ht Bound
-- statement:
--   The Imaginary Part Bound construction uses the ht Bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/ImaginaryPartBoundProof.lean#L250-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/ImaginaryPartBoundProof.lean#L250-L287

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_f4.hex_07.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ImaginaryPartBoundProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.ImaginaryPartBound
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)

theorem UpperTheory.Esk.ImaginaryPartBound.htBound (hE : E0d) (hD : D.Ax) (a : Gf) (Cm : ℝ) (hCm : ∀ s, s ≠ 0 → ∀ x, D.hf s (x * a⁻¹) ≤ Cm * D.hf s x)
    (γ : PG F) (ω : D.Om) (z : D.Xs) (hfix : γ • z = z) (h10 : γ.out 1 0 ≠ 0) (hT : γ • ω ∈ T D a ω) :
    D.HtY ![0, 1] (ω, z) ^ 2 ≤ Cm := by sorry

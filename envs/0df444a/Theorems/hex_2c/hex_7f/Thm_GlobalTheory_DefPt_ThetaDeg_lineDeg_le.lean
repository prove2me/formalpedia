-- Prove2me | Theorems.hex_2c.hex_7f.Thm_GlobalTheory_DefPt_ThetaDeg_lineDeg_le
-- name    : GlobalTheory.DefPt.ThetaDeg.lineDeg_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:11:55.710342+00:00
-- url     : https://prove2.me/theorems/2c7fa03e-7595-5d1f-a90c-85c84c225b74
-- title:
--   Theta Deg: line Deg le
-- statement:
--   The Theta Deg construction uses the line Deg le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLineDegreeGeHalfDetLieDefinitePoint.lean#L261-L308
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLineDegreeGeHalfDetLieDefinitePoint.lean#L261-L308

import Mathlib
import Definitions.hex_f4.hex_31.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EigLatLe
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
import Definitions.hex_da.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FiniteNotLocFrOne
import Definitions.hex_57.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKeySectionValuationBoundsDifferent
import Definitions.hex_3a.hex_40.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyFamOne
import Definitions.hex_96.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaKeyRuleTriangularFrameChangeFourthPower
import Definitions.hex_57.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniversalTripleFibresBaseChangeKeyData
import Definitions.hex_cd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsHomFamilyOfPureTypeComplexTriple
import Definitions.hex_dd.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_NormMulDetGram
import Definitions.hex_cd.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLineDegreeGeHalfDetLieDefinitePoint
import Theorems.hex_db.hex_37.Thm_GlobalTheory_ZH_WeightBound_support
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DefPt GlobalTheory.DefPt.ThetaDeg
open CategoryTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.FlatLine GlobalTheory.Frames GlobalTheory.LamT GlobalTheory.KeyFourth
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke.FibreFramesOnModels GlobalTheory.IndefiniteRowSideFullHecke.DifferentConjugateDefects GlobalTheory.KeyIntegralVal
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.DefPt.ThetaDeg.lineDeg_le {K : Type} [Field K] [NumberField K] {J : Type} [Fintype J] {k : K} (hk : k ≠ 0)
    (a : HeightOneSpectrum (𝓞 K) → ℝ) (b o : J → HeightOneSpectrum (𝓞 K) → ℝ) (m : J → ℝ) (N : (K →+* ℂ) → ℝ)
    (x : J → (K →+* ℂ) → ℝ) (C L : ℝ) (hN : ∀ σ, 0 < N σ) (ha : (Function.support a).Finite)
    (hb : ∀ j, (Function.support (b j)).Finite) (ho : ∀ j, (Function.support (o j)).Finite)
    (hL : ∀ j, ∑ᶠ w, o j w * lw K w = L)
    (h₁ : ∀ σ, 4 * ∑ j, Real.log (x j σ) + Real.log ‖σ k‖ + 4 * Real.log (N σ) = C)
    (h₂ : ∀ w, 4 * ∑ j, b j w + (vAdd w k : ℝ) - 8 * a w ≤ 4 * ∑ j, m j * o j w) :
    (∑ j, lineDeg (x j) (b j)) / 2 + C / 8 - (∑ j, m j) * L / 2 ≤ lineDeg (fun σ => (Real.sqrt (N σ))⁻¹) a := by sorry

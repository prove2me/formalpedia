-- Prove2me | Theorems.hex_2e.hex_84.Thm_PositivityTheory_Rg_Rs_JDict_ct_eq_smul
-- name    : PositivityTheory.Rg.Rs.JDict.ct_eq_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T19:12:53.582926+00:00
-- url     : https://prove2.me/theorems/2e84a287-67d1-51bb-81c8-e231e1d7bb7a
-- title:
--   JDict: ct eq smul
-- statement:
--   The JDict construction uses the ct eq smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/NormalisedExistence/ExistsNormed.lean#L67-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/NormalisedExistence/ExistsNormed.lean#L67-L87

import Definitions.hex_ee.hex_1f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ExpNegGlue
import Definitions.hex_e3.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleModuleDetDiagUnitsPosIdele
import Definitions.hex_cf.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLeftInvariantOfIsAutForm
import Definitions.hex_07.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsAddHaarMeasureUnipMeasure
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_4c.hex_3f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_NormalisedExistence_ExistsNormed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.Reduction
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.JDict
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
variable (E) (N r : ℕ)
omit [IsTotallyComplex E]

theorem PositivityTheory.Rg.Rs.JDict.ct_eq_smul [m : MeasurableSpace (BlockIx N r → Ad E)] [hb : BorelSpace (BlockIx N r → Ad E)]
    (μ : Measure (BlockIx N r → Ad E)) (𝓕 : Set (BlockIx N r → Ad E)) (hμ : μ.IsAddHaarMeasure)
    (h𝓕 : IsAddFundamentalDomain (ratN E N r) 𝓕 μ) :
    ∃ c : ℝ, 0 < c ∧ ∀ φ : GA E N → ℂ, IsLeftInvariant φ → ∀ g,
      ∫ x in 𝓕, φ (unip x * g) ∂μ = (c : ℂ) * constantTerm r φ g := by sorry

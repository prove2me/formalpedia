-- Prove2me | Theorems.hex_34.hex_93.Thm_PositivityTheory_Rg_Rs_JExpNegGlue_intOn
-- name    : PositivityTheory.Rg.Rs.JExpNegGlue.intOn
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:34:38.680569+00:00
-- url     : https://prove2.me/theorems/349374e0-ec4f-5a18-acf6-b4e480d4e2dc
-- title:
--   JExp Neg Glue: int On
-- statement:
--   The JExp Neg Glue construction uses the int On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/ExponentialGluing/DecTranslate.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/ExponentialGluing/DecTranslate.lean#L23-L25

import Definitions.hex_ee.hex_1f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ExpNegGlue
import Definitions.hex_49.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableOnFundamentalDomain
import Definitions.hex_cf.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLeftInvariantOfIsAutForm
import Definitions.hex_a1.hex_27.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ExponentialGluing_DecTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.JExpNegGlue
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [LocallyCompactSpace G] [T2Space G]
variable (μ : Measure G) [μ.IsHaarMeasure] (ρ : ℝ) (a : ℝ → G)

theorem PositivityTheory.Rg.Rs.JExpNegGlue.intOn {H : G → ℂ} (hH : Continuous H) {Q : Set G} (hQ : IsCompact Q) (t : ℝ) :
    IntegrableOn (fun g => ‖H (a t * g)‖ ^ 2) Q μ := by sorry

-- Prove2me | Theorems.hex_28.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_Fl_projectionCoeffs_smul
-- name    : GlobalTheory.CompanionTheory.Ar.Fl.projectionCoeffs_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:50:24.442821+00:00
-- url     : https://prove2.me/theorems/286d93b1-42a3-5c95-9471-149ee75bb559
-- title:
--   Fl: projection Coeffs smul
-- statement:
--   The Fl construction uses the projection Coeffs smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/DCompl.lean#L100-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/DCompl.lean#L100-L104

import Definitions.hex_57.hex_c4.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_DBlock
import Definitions.hex_99.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsLocalBasisStatement
import Definitions.hex_a0.hex_50.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_DCompl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.CompanionTheory.Ar.Fl.projectionCoeffs_smul (D : Datum H) {p : ℕ} (x' : Fin p → D.La) (c : 𝓞 E) (y : D.La) :
    projectionCoeffs D x' (c • y) = IsCMField.complexConj E (c : E) • projectionCoeffs D x' y := by sorry

-- Prove2me | Theorems.hex_08.hex_66.Thm_PositivityTheory_Xj7N_fac_nsmul
-- name    : PositivityTheory.Xj7N.fac_nsmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:08:56.066478+00:00
-- url     : https://prove2.me/theorems/086675e8-25e9-5bb6-b0c5-fb0f2e70d9f9
-- title:
--   Xj7 N: fac nsmul
-- statement:
--   The Xj7 N construction uses the fac nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/NefModelVolumes/NormGenValLe.lean#L27-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/NefModelVolumes/NormGenValLe.lean#L27-L41

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_68.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WedgeNrmLeOfWedgeNormLe
import Definitions.hex_e2.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemSpanCuspOn
import Definitions.hex_c6.hex_ed.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsVanBdOfMemExtVanZ
import Definitions.hex_ae.hex_ef.Def_Development_WeilBound_CoreStatements_ProjectiveValuations_NonemptyToroidalFlagBundle
import Definitions.hex_5c.hex_7c.Def_Development_WeilBound_CoreStatements_NefModelVolumes_Nvuonto
import Definitions.hex_97.hex_90.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ExtVanSectionHasCuspFormMatchStatement
import Definitions.hex_d2.hex_a5.Def_Development_WeilBound_CoreStatements_NefModelVolumes_NormGenValLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open PositivityTheory PositivityTheory.Xj7N
open GlobalTheory GlobalTheory.CompHS GlobalTheory.Adelic
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {r : ℕ}

theorem PositivityTheory.Xj7N.fac_nsmul {K : Type} [Field K] [Algebra c.F K] {U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r} {y : FrPt Xo c K}
    {ρ : K →+* ℂ} (F : InfFr U y ρ) (x : ℝ) {G : WTZ E} (hG : Even G.2) (n : ℕ) :
    F.fac x (n • G) = F.fac x G ^ n := by sorry

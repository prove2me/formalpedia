-- Prove2me | Theorems.hex_06.hex_c6.Thm_GlobalTheory_CompanionTheory_Ar_Small_hasVal_const
-- name    : GlobalTheory.CompanionTheory.Ar.Small.hasVal_const
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T18:14:29.663872+00:00
-- url     : https://prove2.me/theorems/06c6ab23-c407-574e-9c92-bd00504d3f11
-- title:
--   Small: has Val const
-- statement:
--   The Small construction uses the has Val const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Statements/GeometryStatements/GoodTwistGoodTwist.lean#L70-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Statements/GeometryStatements/GoodTwistGoodTwist.lean#L70-L79

import Mathlib
import Definitions.hex_19.hex_52.Def_Formalism_LocalToGlobal_ProjectiveLattices_L2DefiniteCuspForms
import Definitions.hex_6f.hex_bb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplier
import Definitions.hex_6b.hex_5c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjEmbRtOfNe
import Definitions.hex_f7.hex_a9.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_GoodTwistGoodTwist
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Small
open MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj (Rul Ix ex sec Unf IsUnf GoodEmb goodOf rdU laU relab FrPt FrMap FromTest)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l}
variable {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {S : Finset ℕ}
  {RM : Top.RootModel (CMType H) (D.p + D.q)}
  {Sys : PB.AnSys (Top.dimFl (CMType H) (D.p + D.q)) (Option (RootIx D))} {Fx : FixedData Y Sys}
  {Or : RootOrigin Y S RM Fx}

theorem GlobalTheory.CompanionTheory.Ar.Small.hasVal_const {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω F : Type} [Field Ω] [Field F]
    [Algebra F Ω] {y : (Σ k, ι k) → Ω} {σ : F →+* ℂ} {z : (Σ k, ι k) → ℂ} (hz : LiesOver y σ z) {θ : F} {v : ℂ}
    (hv : HasVal y 0 (algebraMap F Ω θ) z v) : v = σ θ := by sorry

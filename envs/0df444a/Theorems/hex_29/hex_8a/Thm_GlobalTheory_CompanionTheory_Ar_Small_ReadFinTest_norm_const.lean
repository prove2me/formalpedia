-- Prove2me | Theorems.hex_29.hex_8a.Thm_GlobalTheory_CompanionTheory_Ar_Small_ReadFinTest_norm_const
-- name    : GlobalTheory.CompanionTheory.Ar.Small.ReadFinTest.norm_const
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T09:42:24.23432+00:00
-- url     : https://prove2.me/theorems/298ac7f2-2b20-5eba-be2c-209982219b3b
-- title:
--   Read Fin Test: norm const
-- statement:
--   The Read Fin Test construction uses the norm const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Statements/GeometryStatements/ExistsAlgPtOff.lean#L125-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Statements/GeometryStatements/ExistsAlgPtOff.lean#L125-L138

import Mathlib
import Definitions.hex_6f.hex_f9.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ReadsRootsFinZero
import Definitions.hex_41.hex_0e.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ExistsAlgPtOff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Small.ReadFinTest
open MvPolynomial NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj (Rul Ix ex sec ramOverZ)
open GlobalTheory.CompanionTheory.Ar.Ref (pjSys UnifAll)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {S : Finset ℕ}
  {RM : Top.RootModel (CMType H) (D.p + D.q)}
  {Sys : PB.AnSys (Top.dimFl (CMType H) (D.p + D.q)) (Option (RootIx D))} {Fx : FixedData Y Sys}
set_option synthInstance.maxHeartbeats 200000

theorem GlobalTheory.CompanionTheory.Ar.Small.ReadFinTest.norm_const {Or : RootOrigin Y S RM Fx} (Fr : GenFrame Or) {p : ℕ} [hp : Fact p.Prime]
    {z : (Σ k, RM.ι k) → PadicAlgCl p} (hz : z ∈ algPts p (mCoordIdeal RM.y)) {la : HeightOneSpectrum (𝓞 c.F)}
    (he : 0 < ramOverZ la) {x : (pjSys Xo c).Pt la} {t : Ix D → ℝ} (h : ReadsSecFin Fr z x t) {a : c.F} (ha : a ≠ 0)
    {v : PadicAlgCl p} (hv : HasVal RM.y 0 (Or.𝔐.cst a) z v) :
    ‖v‖ = (p : ℝ) ^ (-((Ref.vl la a : ℝ) / ramOverZ la)) := by sorry

-- Prove2me | Theorems.hex_2f.hex_09.Thm_GlobalTheory_CompanionTheory_Ar_Sl_KeyBadModel_unit_of_good
-- name    : GlobalTheory.CompanionTheory.Ar.Sl.KeyBadModel.unit_of_good
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:18:36.924232+00:00
-- url     : https://prove2.me/theorems/2f09bd57-7e12-5a17-94d0-2d62c66eb025
-- title:
--   Key Bad Model: unit of good
-- statement:
--   The Key Bad Model construction uses the unit of good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Statements/GeometryStatements/KeyPBOfKeyOver.lean#L36-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Statements/GeometryStatements/KeyPBOfKeyOver.lean#L36-L44

import Mathlib
import Definitions.hex_1d.hex_f5.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_KeyBadSt
import Definitions.hex_e6.hex_67.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_KeyPBOfKeyOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.KeyBadModel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.CompanionTheory.Ar.Sl.KeyBadModel.unit_of_good (κ : GlobalTheory.KeyCl.Rule) (hκ : GlobalTheory.KeyCl.UnitSp κ) {R K : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K] (t : SAB H (Sp R))
    (th : t.PP.L.Sec) (x : KeyIn K) (v : Fin x.P.g → (epsR R ⟶ t.G)) (h : KeyOver (algebraMap R K) t th x v)
    (hv : IsLieBasis v) (hab : IsAbelianScheme t.G) (hd : SmoothOfRelativeDimension x.P.g t.G.hom)
    (hs : Out.Sym t.G t.PP.L) (ha : Out.RelAmple t.G t.PP.L) (hk : Out.KTriv t.G t.PP.L)
    (hth : ∀ s : Sp R, ∃ y : t.G.left, t.G.hom y = s ∧ y ∈ Out.nonzeroLocus th) :
    ∃ u : Rˣ, (κ K x : K) = algebraMap R K u := by sorry

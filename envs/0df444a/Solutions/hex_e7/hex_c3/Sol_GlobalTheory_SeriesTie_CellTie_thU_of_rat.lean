-- Prove2me | solution 1 for GlobalTheory.SeriesTie.CellTie.thU_of_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:56:05.458493+00:00
-- url     : https://prove2.me/submissions/77b68002-79fa-4e17-b958-cf7d5552f970

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleEmptyOfGood
import Definitions.hex_29.hex_12.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsSplitOfMemAdmissibleConjugatePairPlaces
import Definitions.hex_3f.hex_26.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GoodSetupCountEqZeroOffBadPlaces

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum
  IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries
open Formalism.IndefR.Links (PolF Vc Wc)
open Neutral.B1 (Ideles)
open GlobalTheory.HeckeGal (Gab toAb IsGlobalArtin)
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx)
open Formalism.L2.Host (embLL0)
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.SeriesTie
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
attribute [instance] Setup.finCl
variable {ρ : Setup X} (hρ : ρ.Good) (Y : NExp D.R D.host D.what₂ D.LL0 N X) {i : X.Tw} {j : Fin D.R.m} {b : Bool}
  (rd : Rd ρ Y i j b)
variable {Y}
open GlobalTheory.SeriesTie.CellTie
variable {hρ rd} (T : CellTie hρ Y rd)
include T
namespace GlobalTheory.SeriesTie.CellTie
theorem _root_.solution (hR : RatUniv rd) {Q : Finset (Pl D.host.E)} (M : ℕ) (hQ : InRange X i Q) {d : Y.Dat i ((j : ℕ) + 1) b}
    (hd : Disjoint Q (Y.lev i _ b d)) : ∃ x, (∀ a, rd (x a) = ρ.xi i j b Y Q M (T.cls d) (T.coef d) a) ∧
      Y.thU i _ b Q M d = grpSum Y (ρ.ch i) Q M x := by
  choose x hx using hR Q M hQ _ _ _ (T.dat d) fun v hv h => Finset.disjoint_left.1 hd hv ((T.lev_iff d v).2 h)
  exact ⟨x, hx, T.thU_eq Q M d hQ x hx⟩
end GlobalTheory.SeriesTie.CellTie

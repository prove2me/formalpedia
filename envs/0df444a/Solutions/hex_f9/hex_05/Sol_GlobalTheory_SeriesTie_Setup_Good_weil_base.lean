-- Prove2me | solution 1 for GlobalTheory.SeriesTie.Setup.Good.weil_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:55:45.291268+00:00
-- url     : https://prove2.me/submissions/2f91a64e-37de-45fd-aea3-9550e14d4720

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleEmptyOfGood
import Definitions.hex_29.hex_12.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsSplitOfMemAdmissibleConjugatePairPlaces
import Definitions.hex_3f.hex_26.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GoodSetupCountEqZeroOffBadPlaces
import Theorems.hex_92.hex_7c.Thm_Formalism_L2_Col_GSD_triv_good
import Theorems.hex_aa.hex_39.Thm_GlobalTheory_ExportSeries_Twist_triv_good
import Theorems.hex_10.hex_fb.Thm_GlobalTheory_ExportSeries_splitSet_empty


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
open GlobalTheory.SeriesTie.Setup
variable (ρ : Setup X) (i : X.Tw) (j : Fin D.R.m) (b : Bool)
namespace GlobalTheory.SeriesTie.Setup
namespace Good
theorem _root_.solution {ρ : Setup X} (h : ρ.Good) (i : X.Tw) (j : Fin D.R.m) (b : Bool) :
    (ρ.B i j b).IsWeil 1 (ρ.om i j b 1) := h.weil i j b (Twist.triv Circle ∅) (Twist.triv_good splitSet_empty)
end Good
end GlobalTheory.SeriesTie.Setup

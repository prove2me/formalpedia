-- Prove2me | solution 1 for GlobalTheory.SeriesTie.Setup.Good.isCoefRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:11:52.014095+00:00
-- url     : https://prove2.me/submissions/6035e769-6c58-4d03-adec-83fcd362b79f

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleEmptyOfGood
import Definitions.hex_29.hex_12.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsSplitOfMemAdmissibleConjugatePairPlaces
import Definitions.hex_3f.hex_26.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GoodSetupCountEqZeroOffBadPlaces
import Theorems.hex_8a.hex_3f.Thm_GlobalTheory_SeriesTie_embLL0_labLL0
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range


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
theorem _root_.solution {ρ : Setup X} (h : ρ.Good) (i : X.Tw) (b : Bool) :
    IsCoefRing (embLL0 D) (labLL0 D) (ρ.eO i b).range := by
  refine ⟨embLL0_labLL0, fun a => ?_⟩
  have h1 : IsIntegral (X.O i) (sideEmb X i b a) :=
    a.isIntegral_coe.map_of_comp_eq (Int.castRingHom _) (sideEmb X i b) (RingHom.ext_int _ _)
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 h1
  exact ⟨y, by rw [← h.e_LL0 i b, ← hy]; rfl⟩
end Good
end GlobalTheory.SeriesTie.Setup

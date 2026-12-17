-- Prove2me | solution 1 for GlobalTheory.ShFam.GalCarry.Tw.eig_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T03:04:24.618929+00:00
-- url     : https://prove2.me/submissions/d58887bf-1077-42a8-bd61-17c5ff71d450

import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsStableOfNoBoundary
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Theorems.hex_18.hex_27.Thm_GlobalTheory_ShFam_GalCarry_Tw_embK_emb
import Theorems.hex_65.hex_37.Thm_GlobalTheory_ShFam_GalCarry_Tw_lie_act
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam.Pad
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.GalCarry
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
open GlobalTheory.ShFam.GalCarry.Tw
variable {Z : Model Xo c β} (T : Tw Z)
variable {R : Type} [CommRing R] {φ φ' : c.F →+* R} {x x' : Sp R ⟶ Z.X}
namespace GlobalTheory.ShFam.GalCarry.Tw
theorem _root_.solution (hx : x ≫ T.ρ.hom = x') (τ : E →+* ℂ) (v : TanM x Z.t.G) :
    (∀ a, actR Z.t.act a v = φ (embK c (T.emb τ) a) • v) ↔
      ∀ a, actR Z.t.act a (T.lie hx v) = φ (embK c τ a) • T.lie hx v := by
  refine ⟨fun h a => ?_, fun h a => (T.lie hx).injective ?_⟩
  · obtain ⟨a, rfl⟩ := T.σ.surjective a
    rw [← T.lie_act, h, map_smul, T.embK_emb]
  · rw [T.lie_act, h, map_smul, T.embK_emb]
end GlobalTheory.ShFam.GalCarry.Tw

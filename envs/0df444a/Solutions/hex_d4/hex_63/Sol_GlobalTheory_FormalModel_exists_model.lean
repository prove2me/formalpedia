-- Prove2me | solution 1 for GlobalTheory.FormalModel.exists_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T02:48:39.170484+00:00
-- url     : https://prove2.me/submissions/68dd0312-db68-40f9-8767-339b52a7759a

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_ed.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsPullbackPow
import Definitions.hex_90.hex_65.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsPointOfIffThick
import Definitions.hex_6e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsGtPtGenRelRField
import Definitions.hex_3c.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGrpPullbackThick
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_1f.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCocycleUnit
import Theorems.hex_8b.hex_d3.Thm_GlobalTheory_FormalModel_exists_carries
import Theorems.hex_40.hex_27.Thm_GlobalTheory_FormalModel_Carries_isPullback
import Theorems.hex_20.hex_68.Thm_GlobalTheory_FormalModel_Carries_succ
import Theorems.hex_97.hex_21.Thm_GlobalTheory_FormalModel_Carries_invariant
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_73.hex_84.Thm_GlobalTheory_ExtensionMul_exists_represents_pow
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_de.hex_65.Thm_GlobalTheory_KS_AdjDlog_thick
import Theorems.hex_17.hex_8c.Thm_GlobalTheory_KS_InvHom_thick
import Theorems.hex_58.hex_86.Thm_GlobalTheory_PolDeg_IsMumfordOf_unif
import Theorems.hex_6f.hex_07.Thm_GlobalTheory_SecGlue_Can_isPullback
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_b9.hex_6f.Thm_GlobalTheory_ZH_ParTranslate_exists_carries
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_ac.hex_26.Thm_GlobalTheory_ZM_IsGaloisCover_isPullback
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_ZM_SegreCoord_bc
import Theorems.hex_4f.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_maps_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum GlobalTheory.TorusModel GlobalTheory.TorusCoordPull
open GlobalTheory GlobalTheory.FormalModel
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {ρ : R →+* R'} {D : DegPre R}
  {D' : DegPre R'} (hD : IsPullDeg ρ D D')
namespace GlobalTheory.FormalModel
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], Base R → ∀ (R' : Type) [CommRing R'] [IsDomain R'] [IsLocalRing R'] (ρ : R →+* R') (D : DegData R (maximalIdeal R)) (D' : DegData R' (maximalIdeal R')) (hD : IsPullDeg ρ D.toPre D'.toPre) (A' : PolAV (Sp (FractionRing R'))) (G' : Over (Sp R')) [GrpObj G'] [IsCommMonObj G'] (U' : Unif (maximalIdeal R') D' A' G') (a : GalAct ρ hD U'), ∃ (Y : Over (Sp R)) (φ : ∀ e : ℕ, (thickObj R' (maximalIdeal R') e G').left ⟶ Y.left), Smooth Y.hom ∧ (∀ e, IsPullback (φ e) (thickObj R' (maximalIdeal R') e G').hom Y.hom (thick R' (maximalIdeal R') e ≫ spMap ρ)) ∧ (∀ e, thickMap R' (maximalIdeal R') e G' ≫ φ (e + 1) = φ e) ∧ (∀ e σ, ∃ h : (thickObj R' (maximalIdeal R') e G').left ⟶ (thickObj R' (maximalIdeal R') e G').left, h ≫ (pullback.fst G'.hom (thick R' (maximalIdeal R') e)) = (pullback.fst G'.hom (thick R' (maximalIdeal R') e)) ≫ a.act σ ∧ h ≫ φ e = φ e) := by
  intro R _ _ _ hR R' _ _ _ ρ D D' hD A' G' _ _ U' a
  have : IsNoetherianRing R := hR.1.1
  obtain ⟨Y, _, _, Φ, hΦ, hY, -⟩ := GlobalTheory.ExtensionMul.exists_represents_pow R D.toPre
  choose φ hφ using fun e => exists_carries hD hΦ (U'.gt e)
  refine ⟨Y, φ, hY, fun e => (hφ e).isPullback hΦ U'.toUnifPre, fun e => (hφ e).succ hΦ U'.toUnifPre (hφ (e + 1)),
    fun e σ => ?_⟩
  obtain ⟨p, bc, hbc, ⟨_, -, _, -, hl⟩, hp⟩ := a.unif σ
  obtain ⟨m, h₁, h₂, h₃, -⟩ := hl e
  refine ⟨m, by rw [← hbc]; exact h₁, (hφ e).invariant hΦ p hp h₂ fun x => ?_⟩
  obtain ⟨hψ, H⟩ := h₃ x
  exact (maps_iff p.w _ _ _ _ _ m _ (GeneratorPullback.pullAlong_le _ _ _ _ _ hψ) (fun _ => rfl)).1 H
end GlobalTheory.FormalModel

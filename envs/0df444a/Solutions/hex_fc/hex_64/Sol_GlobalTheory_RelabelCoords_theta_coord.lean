-- Prove2me | solution 1 for GlobalTheory.RelabelCoords.theta_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:28:17.800485+00:00
-- url     : https://prove2.me/submissions/b5a5224d-1420-46c1-b71a-1911e45a2cb1

import Mathlib
import Definitions.hex_1b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WithISelf
import Definitions.hex_2d.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsCoordPtFibre
import Definitions.hex_0f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomTransport
import Definitions.hex_33.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsThetaPtDown
import Definitions.hex_01.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsIffOfThetaLevelPullback
import Definitions.hex_8f.hex_81.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTorsionMapsCompatibleInLevelStatement
import Definitions.hex_80.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaPointsCoordsRelabelledTwistedDataSeries
import Theorems.hex_dd.hex_c9.Thm_GlobalTheory_RelabelCoords_isCoordPt_unit_mul
import Theorems.hex_21.hex_8a.Thm_GlobalTheory_RelabelCoords_twRel_unique
import Theorems.hex_33.hex_90.Thm_GlobalTheory_RelabelCoords_series_iso
import Theorems.hex_83.hex_1b.Thm_GlobalTheory_AmpleSpan_IsRatio_unique
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_07.hex_e2.Thm_GlobalTheory_ConstFam_SecThrough_unique
import Theorems.hex_2b.hex_64.Thm_GlobalTheory_Ex_Mdl_admissible_base_of_complete_dvr
import Theorems.hex_9f.hex_fa.Thm_GlobalTheory_Ex_isCoordPt_one_iff
import Theorems.hex_13.hex_46.Thm_GlobalTheory_FullExtend_isCoordPt_move
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_95.hex_82.Thm_GlobalTheory_IsRatioFamily_unique
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_13.hex_a5.Thm_GlobalTheory_SecRingIso_Corresp_unique
import Theorems.hex_74.hex_bd.Thm_GlobalTheory_SecRingIso_FnCorresp_unique
import Theorems.hex_19.hex_d1.Thm_GlobalTheory_T_uniformisation_torsion_maps_compatible_in_level
import Theorems.hex_d4.hex_0d.Thm_GlobalTheory_ThetaCoord_isThetaPtOver_of_subsingleton
import Theorems.hex_d2.hex_68.Thm_GlobalTheory_ThetaNest_isThetaPtOver_down
import Theorems.hex_97.hex_4e.Thm_GlobalTheory_ThetaNest_isThetaPt_of_over
import Theorems.hex_23.hex_d7.Thm_GlobalTheory_ThetaPtUp_isThetaPtOver_down
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_74.hex_42.Thm_GlobalTheory_VVRank_pullM_id
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex GlobalTheory.Relabel
open GlobalTheory GlobalTheory.RelabelCoords
namespace GlobalTheory.RelabelCoords
theorem _root_.solution : GlobalTheory.UT.LL → BrGtSt → TXSt → EVSt → AllD fun {E} _ _ _ {H} D => ∀ (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [CharZero C] (o : Full D C) (M : Mdl o) (I : FullI o) (N N' : NumD C) (ν' : NumOf M.P.D.toPre C N') (k : ℕ) (β : N.Form k) (u : Cˣ) (r : ℕ → Cˣ) (J : NumD.Iso (N.twist β u) N') (q : ∀ j : ℕ, D.La → N.QT j), (∀ j, 0 < j → ∀ x, ∃ (q' : N'.QT j) (p' : QkPt M.P.D.toPre C j) (z : TFK (R := M.W) C ⟶ M.P.A.A), TwJ β u (r j) J (q j x) q' ∧ ν'.QPt p' q' ∧ z.left = (I.ev j x).left ≫ M.φ ∧ M.P.ToA C j p' z) → ∀ m, Odd m → ∀ p : D.La → (N.twist β u).QT (m ^ 2), (∀ x, TwRel β u (r (m ^ 2)) (q _ x) (p x)) → (withI o I).Theta m (fun x => (N.twist β u).tx m (p x)) ∧ ∀ j, 0 < j → ∀ z (p₀ : (N.twist β u).QT j), TwRel β u (r j) (q j z) p₀ → (withI o I).Coord m (I.ev j z) fun x => (N.twist β u).ev m (p x) p₀.1.2 := by
  intro hL hB hT hE E _ _ _ H D C _ _ _ _ _ o M I N N' ν' k β u r J q hq m hm p hp
  have hm2 : 0 < m ^ 2 := pow_pos hm.pos 2
  choose q' p' x htw hqp hx hA using hq (m ^ 2) hm2
  have hJ : ∀ a, (q' a).1.1.toAdd = J.e (p a).1.1.toAdd ∧ J.Rel (p a).1.2 (q' a).1.2 := fun a => by
    obtain ⟨p₁, h₁, h₂⟩ := htw a
    rwa [twRel_unique h₁ (hp a)] at h₂
  let τ : (baseOver (Sp C)).left ⟶ (TFK (R := M.W) C).left := 𝟙 (Sp C)
  have : IsIso τ := inferInstanceAs (IsIso (𝟙 (Sp C)))
  have hτ : τ ≫ (TFK (R := M.W) C).hom = (baseOver (Sp C)).hom ≫ jFK (R := M.W) C := rfl
  have hx' : ∀ a, τ ≫ (x a).left = (I.ev (m ^ 2) a).left ≫ M.φ := fun a => (Category.id_comp _).trans (hx a)
  have hk : ∀ a, I.ev (m ^ 2) a ^ (m ^ 2) = 1 := fun a => (I.onto _ hm2 _).2 ⟨a, rfl⟩
  have hs : Subsingleton (Sp C) := inferInstanceAs (Subsingleton (PrimeSpectrum C))
  have hn : Nonempty (Sp C) := inferInstanceAs (Nonempty (PrimeSpectrum C))
  have hτv : ∀ (c : Cˣ) (a : C), fnOf (c * a) = (unitOn c).val * (show Γ(Sp C, ⊤) from τ.appTop.hom (fnOf a)) := fun c a =>
    map_mul (Scheme.ΓSpecIso (CommRingCat.of C)).inv.hom _ _
  refine ⟨?_, fun j hj z p₀ h₀ => ?_⟩
  · have Q := hT M.W _ M.cdv rfl M.P.D M.P.A M.t.G M.t.semi M.P.U C M.ext N' ν' m hm D.La p' q' x hA hqp
    have : Subsingleton (TFK (R := M.W) C).left := hs
    have : Nonempty (TFK (R := M.W) C).left := hn
    have : Subsingleton (baseOver (Sp C)).left := hs
    have Q₁ := ThetaPtUp.isThetaPtOver_down τ M.cart M.lb hτ hx' hk (ThetaCoord.isThetaPtOver_of_subsingleton _ Q)
    have Q₂ := (isCoordPt_one_iff o.P m (T := baseOver (Sp C)) _ _).2 ⟨hm, Q.2.1, Q₁⟩
    have Q₃ := isCoordPt_unit_mul (v := fun a => fnOf ((N.twist β u).tx m (p a))) (unitOn J.lam⁻¹)
      (fun a => by rw [(series_iso J hm (hJ a).1 (hJ a).2).1]; exact hτv _ _) Q₂
    exact ThetaNest.isThetaPt_of_over _ hm Q.2.1 ((isCoordPt_one_iff _ _ _ _).1 Q₃).2.2
  · obtain ⟨q₁, p₁, y, ⟨p₂, t₁, -, t₂⟩, hq₁, hy, hA₁⟩ := hq j hj z
    obtain rfl := twRel_unique h₀ t₁
    let q₄ : N'.QT (j * 4) := ⟨(q₁.1.1 ^ 4, q₁.1.2), by
      rw [NumD.mem_QT, pow_mul, N'.mem_QT.1 q₁.2, toAdd_pow, NumD.io_nsmul]⟩
    have B := hB M.W M.P.D.toPre M.P.D.psi_even M.P.D.tau_bimult C N' ν'
    obtain ⟨p₄, hp₄⟩ := (B.2.2.2.2 (j * 4)).2.1 q₄
    have e₁ : p₄.y = 4 • p₁.y := by
      rw [← hp₄.1, ← hq₁.1, ← map_nsmul]; rfl
    have e₂ : p₄.g = p₁.g := (B.2.1 q₁.1.2).unique hp₄.2 hq₁.2
    have := M.admissible_base_of_complete_dvr.2
    have hA₄ := ((GlobalTheory.T.uniformisation_torsion_maps_compatible_in_level hL M.W _ M.admissible_base_of_complete_dvr.1 M.P.D M.P.A M.t.G M.t.semi M.P.U C j 4 (j * 4) hj (by norm_num) rfl
      p₁ p₄ y).1 e₁ e₂).1 hA₁
    have Q := hE M.W _ M.cdv rfl M.P.D M.P.A M.t.G M.t.semi M.P.U C M.ext N' ν' m hm D.La p' q' x hA hqp
      (j * 4) (by omega) p₄ q₄ y hA₄ hp₄
    have Q₁ := FullExtend.isCoordPt_move τ M.cart M.lb τ (𝟙 _) (Category.comp_id _) hτ (fun th h s => by
      obtain ⟨c, hc⟩ := h s
      have e := VVRank.pullM_id M.P.A.A M.P.A.isLB 1 (SecM.ofSec M.P.A.A th)
      exact ⟨c, fun j => (hc j).trans (congrArg (_ * ·) (congrArg (fun q => q.1 j) e).symm)⟩)
      hx' hk (z := I.ev j z) ((Category.id_comp _).trans hy) Q
    exact isCoordPt_unit_mul (v := fun a => fnOf ((N.twist β u).ev m (p a) p₀.1.2))
      (unitOn (J.lam * J.h p₀.1.2.b ^ (m ^ 2))⁻¹)
      (fun a => by rw [(series_iso J hm (hJ a).1 (hJ a).2).2 _ _ t₂]; exact hτv _ _) Q₁
end GlobalTheory.RelabelCoords

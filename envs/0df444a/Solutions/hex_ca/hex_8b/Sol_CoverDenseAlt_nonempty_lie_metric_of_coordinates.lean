-- Prove2me | solution 1 for CoverDenseAlt.nonempty_lie_metric_of_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:42:22.918425+00:00
-- url     : https://prove2.me/submissions/1e9666d9-b6c2-4f23-9381-80784e3d42d4

import Definitions.hex_db.hex_1c.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_FrameBasis
import Definitions.hex_ae.hex_60.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_RhoEventually
import Definitions.hex_62.hex_53.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsAtComplexEmbedding
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_e4.hex_a5.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_NonemptyLieMetricOfCoordinates
import Theorems.hex_9f.hex_89.Thm_CoverDenseAlt_Met_chart_cover
import Theorems.hex_a8.hex_09.Thm_CoverDenseAlt_Met_chi_conj
import Theorems.hex_e3.hex_fc.Thm_CoverDenseAlt_Met_chi_smul
import Theorems.hex_47.hex_62.Thm_CoverDenseAlt_Met_co_conj
import Theorems.hex_be.hex_b3.Thm_CoverDenseAlt_Met_co_eq
import Theorems.hex_31.hex_91.Thm_CoverDenseAlt_Met_co_val
import Theorems.hex_05.hex_0d.Thm_CoverDenseAlt_Met_evp_conj
import Theorems.hex_82.hex_83.Thm_CoverDenseAlt_Met_evp_smul
import Theorems.hex_69.hex_60.Thm_CoverDenseAlt_Met_exists_chi
import Theorems.hex_6e.hex_15.Thm_CoverDenseAlt_Met_exists_core
import Theorems.hex_8f.hex_59.Thm_CoverDenseAlt_Met_exists_rho_pos
import Theorems.hex_7f.hex_7e.Thm_CoverDenseAlt_Met_frame_basis
import Theorems.hex_27.hex_d6.Thm_CoverDenseAlt_Met_rho_cont
import Theorems.hex_95.hex_af.Thm_CoverDenseAlt_Met_rho_eventually
import Theorems.hex_dd.hex_0a.Thm_CoverDenseAlt_Met_rho_ne
import Theorems.hex_af.hex_2e.Thm_CoverDenseAlt_Met_rho_nonneg
import Theorems.hex_be.hex_81.Thm_CoverDenseAlt_Met_unitAt_iff
import Theorems.hex_c1.hex_65.Thm_CoverDenseAlt_Met_val_evp
import Theorems.hex_ba.hex_51.Thm_CoverDenseAlt_Met_vl_cont
import Theorems.hex_b2.hex_92.Thm_CoverDenseAlt_Met_vl_eq
import Theorems.hex_06.hex_26.Thm_CoverDenseAlt_Met_wt_cont
import Theorems.hex_91.hex_07.Thm_CoverDenseAlt_Met_wt_ne
import Theorems.hex_88.hex_cf.Thm_CoverDenseAlt_Met_wt_nonneg
import Theorems.hex_42.hex_19.Thm_GlobalTheory_CompanionTheory_Ar_CptModel_unitAt_iff
import Theorems.hex_88.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_ne_zero
import Theorems.hex_ed.hex_62.Thm_GlobalTheory_CompanionTheory_Ar_Flat_TrivRed_mono
import Theorems.hex_d6.hex_0c.Thm_GlobalTheory_CompanionTheory_Ar_HodgeForm_conj
import Theorems.hex_24.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_HodgeIP_conj
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_cb.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_IsGrNorm_pos
import Theorems.hex_7c.hex_cd.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_ArchB_in_chart
import Theorems.hex_31.hex_e7.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_PullCoords_coordsAt_field
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_56.hex_98.Thm_GlobalTheory_CompanionTheory_Ar_lieLat_isVB_of_smooth
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_16.hex_54.Thm_GlobalTheory_T_local_ring_points_existsUnique
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CoverDenseAlt
open Met GlobalTheory.CompanionTheory.Ar.RootHt
namespace CoverDenseAlt
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω) (ξ : Sp Ω ⟶ X), CharZero Ω → (∀ q : X, genPt ξ ⤳ q) → CoordTie ℤ ξ (fun c' : (k : K) → J k => ∏ k, y ⟨k, c' k⟩) → ∀ (G : Over X) [GrpObj G] [IsCommMonObj G] [Smooth G.hom] (Li : Type) [AddCommGroup Li] [Module Ω Li] (M : LieModel G ξ Li), Nonempty (LieMetric M y) := by
  classical
  intro X Ω _ K _ J _ y ξ _ hall tie G _ _ _ Li _ _ M
  have hξ := tie.gen
  have key := GlobalTheory.T.local_ring_points_existsUnique X Ω ξ K J y tie ℂ
  choose n P B hB hcov using fun c => chart_cover tie (lieLat_isVB_of_smooth X Ω ξ G Li M hξ inferInstance).1 c
  choose wz hwz using fun z : Sp ℂ ⟶ X => key.2.1 z (hall _)
  let Λ := Σ c : (k : K) → J k, Fin (n c)
  let f : Λ → ((Σ k, J k) → ℂ) → ℝ := fun l => wt l.1 (P l.1 l.2)
  have hf : ∀ w l, 0 ≤ f l w := fun w l => wt_nonneg _ _ _
  have hne : ∀ {z : Sp ℂ ⟶ X} {w}, CoordsAt ξ y z w → ∀ k, ∃ i, w ⟨k, i⟩ ≠ 0 :=
    fun h k => (h.1 k).imp fun _ hi => hi.ne_zero
  have frame : ∀ {z : Sp ℂ ⟶ X} {w}, CoordsAt ξ y z w → ∀ l, f l w ≠ 0 →
      M.lat.IsFrameAt (B l.1 l.2) ⟨centre z, hall _⟩ := by
    intro z w h l hl
    obtain ⟨h1, h2⟩ := wt_ne hl
    exact hB _ _ _ (ArchB.in_chart (hall _) h h1) ((unitAt_iff hξ _ (val_evp (hall _) h l.1 h1 _)).2 h2)
  have pos : ∀ {z : Sp ℂ ⟶ X} {w}, CoordsAt ξ y z w → ∃ l, 0 < f l w := by
    intro z w h
    obtain ⟨c, hc, hc'⟩ := exists_chi (hne h)
    obtain ⟨l, hl⟩ := hcov c _ (ArchB.in_chart (hall _) h hc)
    refine ⟨⟨c, l⟩, mul_pos (lt_max_of_lt_right (by rw [hc']; norm_num)) (norm_pos_iff.2 ?_)⟩
    exact (unitAt_iff hξ _ (val_evp (hall _) h c hc _)).1 hl
  have indep : ∀ {z : Sp ℂ ⟶ X} {w}, CoordsAt ξ y z w → ∀ l, rho f l (wz z) = rho f l w := by
    intro z w h l
    obtain ⟨a, ha⟩ := ((key.2.2 z w (hall _) h).2 _).1 (hwz z)
    have : ∀ m, f m (wz z) = f m w := fun m => by
      simp only [f, wt]
      rw [ha, chi_smul _ w (fun k => (a k : ℂ)) fun k => (a k).ne_zero,
        evp_smul _ _ w (fun k => (a k : ℂ)) fun k => (a k).ne_zero]
    simp only [rho, this]
  have hcj : ∀ (z : Sp ℂ ⟶ X) l, rho f l (wz (spMap (starRingEnd ℂ) ≫ z)) = rho f l (wz z) := by
    intro z l
    rw [indep (PullCoords.coordsAt_field (starRingEnd ℂ) (hwz z))]
    have : ∀ m, f m (fun p => starRingEnd ℂ (wz z p)) = f m (wz z) := fun m => by
      simp only [f, wt]
      rw [chi_conj, evp_conj, RCLike.norm_conj]
    simp only [rho, this]
  refine ⟨{ ip := fun z v v' => ∑ l : Λ, (rho f l (wz z) : ℂ) *
              ∑ i, starRingEnd ℂ (co M (B l.1 l.2) z v i) * co M (B l.1 l.2) z v' i
            herm := fun z V _ _ Mz => ?_
            conj := fun z v w v' w' hv hw => ?_
            cont := fun a b => ?_ }⟩
  · have h : ∀ l : Λ, ∃ g : V →ₗ[ℂ] (Fin (Module.finrank Ω Li) → ℂ), rho f l (wz z) ≠ 0 →
        Function.Injective g ∧ ∀ u, co M (B l.1 l.2) z (Mz.pt u) = g u := by
      intro l
      by_cases hl : rho f l (wz z) = 0
      · exact ⟨0, fun h => (h hl).elim⟩
      obtain ⟨β, hβ, -⟩ := frame_basis hξ M _ z _ (frame (hwz z) l (rho_ne f (hf _) hl)) Mz
      exact ⟨β.equivFun.toLinearMap, fun _ => ⟨β.equivFun.injective, fun u => co_eq M _ z Mz β hβ u⟩⟩
    choose g hg using h
    obtain ⟨l₀, h₀⟩ := exists_rho_pos f (pos (hwz z))
    obtain ⟨core, hcore⟩ := exists_core (fun l => rho f l (wz z)) (fun l => rho_nonneg f l _) g l₀ h₀ (hg l₀ h₀.ne').1
    refine ⟨core, fun a b => (hcore a b).trans (Finset.sum_congr rfl fun l _ => ?_)⟩
    by_cases hl : rho f l (wz z) = 0
    · simp only [hl, Complex.ofReal_zero, zero_mul]
    · rw [(hg l hl).2, (hg l hl).2]
  · rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : rho f l (wz (spMap (starRingEnd ℂ) ≫ z)) = 0
    · rw [← hcj z l]
      simp only [hl, Complex.ofReal_zero, zero_mul, map_zero]
    · have hfr := frame (hwz _) l (rho_ne f (hf _) hl)
      rw [map_mul, Complex.conj_ofReal, hcj, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [co_conj hξ M _ z _ hfr v v' hv, co_conj hξ M _ z _ hfr w w' hw, map_mul]
  · refine ⟨fun w => ∑ l : Λ, (rho f l w : ℂ) *
      ∑ i, starRingEnd ℂ (vl ξ y ((B l.1 l.2).repr a i) w) * vl ξ y ((B l.1 l.2).repr b i) w, ?_, ?_⟩
    · rintro w₀ ⟨z₀, va, vb, h₀, ha, hb⟩
      have hc : ∀ l, ContinuousAt (f l) w₀ := fun l => wt_cont _ _ (hne h₀)
      refine ContinuousWithinAt.mono (t := {w | ∃ z : Sp ℂ ⟶ X, CoordsAt ξ y z w}) ?_
        fun w ⟨z, _, _, h, _⟩ => ⟨z, h⟩
      refine tendsto_finset_sum _ fun l _ => ?_
      by_cases hl : f l w₀ = 0
      · have h1 := rho_eventually f hc (hf _) (pos h₀) hl
        refine (ContinuousAt.continuousWithinAt ((continuousAt_const (y := (0 : ℂ))).congr (h1.mono fun v hv => ?_)))
        simp only [hv, Complex.ofReal_zero, zero_mul]
      · have hfr := frame h₀ l hl
        refine ContinuousWithinAt.mul
          (Complex.continuous_ofReal.continuousAt.comp (rho_cont f hc l)).continuousWithinAt
          (tendsto_finset_sum _ fun i _ => ContinuousWithinAt.mul ?_ ?_)
        · exact Complex.continuous_conj.continuousAt.comp_continuousWithinAt
            (vl_cont hall tie h₀ (co_val hξ M _ z₀ _ hfr ha i))
        · exact vl_cont hall tie h₀ (co_val hξ M _ z₀ _ hfr hb i)
    · intro z w va vb h ha hb
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [indep h]
      by_cases hl : rho f l w = 0
      · simp only [hl, Complex.ofReal_zero, zero_mul]
      · have hfr := frame h l (rho_ne f (hf _) hl)
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [vl_eq hall tie h (co_val hξ M _ z _ hfr ha i), vl_eq hall tie h (co_val hξ M _ z _ hfr hb i)]
end CoverDenseAlt

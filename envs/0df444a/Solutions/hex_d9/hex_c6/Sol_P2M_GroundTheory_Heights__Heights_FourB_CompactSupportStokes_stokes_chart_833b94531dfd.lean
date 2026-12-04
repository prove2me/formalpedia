-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FourB_CompactSupportStokes_stokes_chart_833b94531dfd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T13:31:38.884089+00:00
-- url     : https://prove2.me/submissions/d90276d2-7f84-46bc-be1c-bebcaf0a4849

import Mathlib
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_df.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_CompactSupportStokes
import Theorems.hex_98.hex_9e.Thm_P2M_GroundTheory_Heights__Heights_FourB_CompactSupportStokes_integralWith_cons_sum_70630cb3bd6d
import Theorems.hex_41.hex_ee.Thm_P2M_GroundTheory_Heights__Heights_FourB_CompactSupportStokes_piece_eq_zero_e4c34e9ca0e7
import Theorems.hex_95.hex_0f.Thm_ReciprocityTheory_AnForm_M_st_trans_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FourB GroundTheory.Heights₂.Heights.FourB.CompactSupportStokes
open MeasureTheory Filter Topology Set ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M FinHolAtlas
open scoped ContDiff Manifold
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace GroundTheory.Heights₂.Heights.FourB.CompactSupportStokes
theorem _root_.solution [T2Space X] (A : FinHolAtlas (e + 1) X) (χ : ChartPartition A)
    (Φ : Fin e → LocPot X) (hΦ : ∀ i, IsPotential A (Φ i)) (j : Fin A.n) (w : X → ℝ)
    (hw : A.Smooth w) (hwc : IsCompact (tsupport w)) (hwj : tsupport w ⊆ (A.chart j).source) :
    integralWith A χ (Fin.cons (LocPot.ofFun w) Φ) (fun _ => 1) = 0 := by
  classical
  have hCc : IsCompact ((A.chart j) '' tsupport w) :=
    hwc.image_of_continuousOn ((A.chart j).continuousOn.mono hwj)
  have hCt : (A.chart j) '' tsupport w ⊆ (A.chart j).target := by
    rintro _ ⟨x, hx, rfl⟩; exact (A.chart j).map_source (hwj hx)

  obtain ⟨O, hO⟩ : ∃ O : (Fin (e + 1) → ℂ) → Set (Fin (e + 1) → ℂ), ∀ p,
      O p = (A.chart j).target ∩ (A.chart j).symm ⁻¹' ⋂ i, (Φ i).U ((A.chart j).symm p) :=
    ⟨_, fun _ => rfl⟩
  have hOo : ∀ p, IsOpen (O p) := fun p => by
    rw [hO]
    exact (A.chart j).isOpen_inter_preimage_symm (isOpen_iInter_of_finite fun i => (Φ i).isOpen_U _)
  have hpO : ∀ p ∈ (A.chart j) '' tsupport w, O p ∈ 𝓝 p := fun p hp => by
    refine (hOo p).mem_nhds ?_
    rw [hO]
    exact ⟨hCt hp, mem_iInter.2 fun i => (Φ i).mem_U _⟩
  obtain ⟨t, -, hcov⟩ := hCc.elim_nhds_subcover O hpO
  obtain ⟨β, hβ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, Fin (e + 1) → ℂ)
    hCc.isClosed (fun p : t => O p.1) (fun p => hOo p.1) (by
      intro y hy
      obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 (hcov hy)
      exact mem_iUnion.2 ⟨⟨p, hp⟩, hyp⟩)
  have hβs : ∀ p, ContDiff ℝ ∞ (β p) := fun p => contMDiff_iff_contDiff.1 (β p).contMDiff

  obtain ⟨wp, hwp⟩ : ∃ wp : t → X → ℝ, ∀ p x, wp p x = β p (A.chart j x) * w x :=
    ⟨_, fun _ _ => rfl⟩
  have hsum : (fun x => ∑ p, wp p x) = w := by
    funext x
    simp only [hwp]
    rw [← Finset.sum_mul]
    by_cases hx : x ∈ tsupport w
    · have h1 : ∑ p, β p (A.chart j x) = 1 := by
        rw [← finsum_eq_sum_of_fintype]
        exact β.sum_eq_one ⟨x, hx, rfl⟩
      rw [h1, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  have hwps : ∀ p, A.Smooth (wp p) := by
    intro p k
    apply contDiffOn_of_locally_contDiffOn
    rintro y ⟨hy, -⟩
    by_cases hyj : (A.chart k).symm y ∈ (A.chart j).source
    · refine ⟨(A.chart k).target ∩ (A.chart k).symm ⁻¹' (A.chart j).source,
        (A.chart k).isOpen_inter_preimage_symm (A.chart j).open_source, ⟨hy, hyj⟩, ?_⟩
      have h1 : ContDiffOn ℝ ∞ ((β p) ∘ (A.chart j ∘ (A.chart k).symm))
          ((A.chart k).target ∩ (A.chart k).symm ⁻¹' (A.chart j).source) :=
        (hβs p).comp_contDiffOn (st_trans_smooth A k j)
      refine ((h1.mono fun z hz => hz.2).mul ((hw k).mono fun z hz => hz.1)).congr ?_
      intro z _
      simp only [Function.comp_apply, hwp]
    · have hyw : (A.chart k).symm y ∉ tsupport w := fun h => hyj (hwj h)
      refine ⟨(A.chart k).target ∩ (A.chart k).symm ⁻¹' (tsupport w)ᶜ,
        (A.chart k).isOpen_inter_preimage_symm (isClosed_tsupport w).isOpen_compl, ⟨hy, hyw⟩, ?_⟩
      refine (contDiffOn_const (c := (0 : ℝ))).congr ?_
      intro z hz
      simp only [Function.comp_apply, hwp]
      rw [image_eq_zero_of_notMem_tsupport hz.2.2, mul_zero]
  have hwpw : ∀ p, tsupport (wp p) ⊆ tsupport w := fun p => by
    refine closure_minimal ?_ (isClosed_tsupport w)
    intro x hx
    rw [Function.mem_support, hwp] at hx
    exact subset_tsupport _ (right_ne_zero_of_mul hx)
  have hwpG : ∀ p : t, tsupport (wp p) ⊆ (A.chart j).source ∩ (A.chart j) ⁻¹' O p.1 := by
    intro p
    have hcl : IsClosed (tsupport w ∩ (A.chart j) ⁻¹' tsupport (β p)) :=
      ((A.chart j).continuousOn.mono hwj).preimage_isClosed_of_isClosed (isClosed_tsupport w)
        (isClosed_tsupport _)
    refine (closure_minimal ?_ hcl).trans ?_
    · intro x hx
      rw [Function.mem_support, hwp] at hx
      exact ⟨subset_tsupport _ (right_ne_zero_of_mul hx), subset_tsupport _ (left_ne_zero_of_mul hx)⟩
    · rintro x ⟨hx1, hx2⟩
      exact ⟨hwj hx1, hβ p hx2⟩
  have hL := integralWith_cons_sum A χ Φ hΦ Finset.univ wp hwps hwc hwpw
  rw [hsum] at hL
  rw [hL]
  refine Finset.sum_eq_zero fun p _ => ?_
  refine piece_eq_zero A χ Φ hΦ j _ ((A.chart j).isOpen_inter_preimage (hOo p.1)) inter_subset_left
    (fun _ => (A.chart j).symm p.1) ?_ (wp p) (hwps p)
    (hwc.of_isClosed_subset (isClosed_tsupport _) (hwpw p)) (hwpG p)
  intro i x hx
  have h1 := hx.2
  rw [mem_preimage, hO] at h1
  have h2 := mem_iInter.1 h1.2 i
  rwa [(A.chart j).left_inv hx.1] at h2
end GroundTheory.Heights₂.Heights.FourB.CompactSupportStokes

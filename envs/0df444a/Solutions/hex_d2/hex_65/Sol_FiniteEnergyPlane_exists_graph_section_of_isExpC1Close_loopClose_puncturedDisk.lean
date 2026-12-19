-- Prove2me | solution 1 for FiniteEnergyPlane.exists_graph_section_of_isExpC1Close_loopClose_puncturedDisk
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-19T14:52:11.555625+00:00
-- url     : https://prove2.me/submissions/6ca3186e-e3c6-4084-add7-0dfddfd7caca
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.hex_6f.hex_ea.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart
import Definitions.hex_57.hex_8e.Def_FredholmBanach_Setting
import Theorems.hex_2d.hex_66.Thm_FiniteEnergyPlane_exists_diffeo_close_of_isExpC1Close_puncturedDisk
import Theorems.hex_40.hex_57.Thm_FiniteEnergyPlane_exists_weighted_third_deriv_bound_of_close_puncturedDisk
import Theorems.hex_c4.hex_f0.Thm_FiniteEnergyPlane_exists_graph_param_of_close_graphChart
import Theorems.hex_d2.hex_de.Thm_FiniteEnergyPlane_graphDbarPoint_eq_zero_of_graph_comp_eq
import Theorems.hex_b9.hex_06.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

/- SEC_EQ_SPLIT -/
theorem cylWeight_pos {Γ₀ : Finset ℂ} {z : ℂ} (hz : z ∉ (Γ₀ : Set ℂ)) : 0 < cylWeight Γ₀ z :=
  Finset.prod_pos fun w hw => norm_pos_iff.2 (sub_ne_zero.2 fun h => hz (h ▸ hw))

theorem exists_cylWeight_rpow_le (Γ₀ : Finset ℂ) (β : ℝ) (hβ : 0 < β) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ z ∈ ball (0 : ℂ) 1, cylWeight Γ₀ z ^ β ≤ M := by
  have hc : Continuous (cylWeight Γ₀) := by unfold cylWeight; fun_prop
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (hc.rpow_const (fun _ => Or.inr hβ.le)).continuousOn
  exact ⟨max 1 M, le_max_left _ _, fun z hz =>
    (le_abs_self _).trans ((hM z (ball_subset_closedBall hz)).trans (le_max_right _ _))⟩

theorem exists_graph_section_of_isExpC1Close_loopClose_puncturedDisk_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (C : ℝ)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2))
    (p₀ : Λ) (hp₀ : ‖p₀‖ < δ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1)
    (hu₀ : IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀) (hemb₀ : IsEmbeddedOnDisk Γ₀ u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1))
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ)
    (hlift : ∃ g : ℝ × ℝ → ℂ, Continuous g ∧ ∀ t b : ℝ, |b| < c →
      g (t, b) ∈ ball (0 : ℂ) ρ ∧ Φ (ccwLoop 1 t, (b : ℂ)) = e (g (t, b))) :
    ∀ α : ℝ, 0 < α → ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ β : ℝ, 0 < β ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∃ K : ℝ, ∀ κ : ℝ, 0 < κ →
      ∃ ε : ℝ, 0 < ε ∧ ∀ p : Λ, ‖p‖ < δ → ∀ (Γ : Finset ℂ) (u : ℂ → V 1),
        Γ.Nonempty → IsDiskCurve H (J p) e z₀ (ball 0 ρ) Γ u → IsEmbeddedOnDisk Γ u →
        0 < dlambdaEnergy H (ball 0 1 \ Γ) u →
        (∀ z ∈ Γ, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u (cylEndAt z) Q (-1)) →
        ‖p - p₀‖ < ε → IsExpC1Close H r α ε Γ u Γ₀ u₀ →
        (∃ c c₀ : ℝ → ℂ, HasDiskBoundary e z₀ (ball 0 ρ) u c ∧
          HasDiskBoundary e z₀ (ball 0 ρ) u₀ c₀ ∧ ∀ t, dist (c t) (c₀ t) < ε) →
        ∃ v : ℂ → ℂ, ContDiffOn ℝ ∞ v (Γ₀ : Set ℂ)ᶜ ∧ (∀ t : ℝ, (v (ccwLoop 1 t)).im = 0) ∧
          ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ‖v z‖ < c ∧
            ‖v z‖ ≤ κ * cylWeight Γ₀ z ^ β ∧
            cylWeight Γ₀ z * ‖iteratedFDeriv ℝ 1 v z‖ ≤ κ * cylWeight Γ₀ z ^ β ∧
            cylWeight Γ₀ z ^ 3 * ‖iteratedFDeriv ℝ 3 v z‖ ≤ K ∧
            graphDbarPoint Φ (Jtilde H (J p)) (z, v z, iteratedFDeriv ℝ 1 v z) = 0 := by
  have hend₁ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1) :=
    fun z hz => (hend₀ z hz).imp fun _ h => h.2
  obtain ⟨r₁, hr₁, hN⟩ := exists_diffeo_close_of_isExpC1Close_puncturedDisk H hH e ρ z₀ J δ hcomp
    p₀ hp₀ Γ₀ u₀ hu₀ hemb₀ hend₁
  obtain ⟨κ₀, hκ₀, K₀, hR⟩ := exists_weighted_third_deriv_bound_of_close_puncturedDisk H hH e ρ he
    z₀ hz₀ J δ hcomp hsmooth p₀ hp₀ Γ₀ u₀ hu₀ hend₁ r₁ hr₁
  intro α hα
  obtain ⟨r₀, hr₀, β, hβ, hN⟩ := hN α hα
  obtain ⟨M, hM1, hM⟩ := exists_cylWeight_rpow_le Γ₀ β hβ
  obtain ⟨K', hG⟩ := exists_graph_param_of_close_graphChart H hH e ρ he Γ₀ hu₀.1 u₀ hu₀.2.1 c Φ hΦ
    hlift β hβ K₀
  refine ⟨r₀, hr₀, β, hβ, fun r hr hrr => ⟨K', fun κ hκ => ?_⟩⟩
  obtain ⟨κ₁, hκ₁, hG⟩ := hG κ hκ
  have hm : 0 < min κ₁ (min (κ₀ / M) (1 / 2)) := lt_min hκ₁ (lt_min (by positivity) (by norm_num))
  obtain ⟨ε, hε, hN⟩ := hN r hr hrr (min κ₁ (min (κ₀ / M) (1 / 2))) hm
  have hM0 : 0 < M := by linarith
  have hmκ₀ : min κ₁ (min (κ₀ / M) (1 / 2)) ≤ κ₀ :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans (div_le_self hκ₀.le hM1)
  refine ⟨min ε (min κ₀ κ₁), lt_min hε (lt_min hκ₀ hκ₁), ?_⟩
  intro p hp Γ u hΓ hu hemb hpos hend hpp hcl hloop
  obtain ⟨c₁, c₀, hc₁, hc₀, hcc⟩ := hloop
  have hcl' : IsExpC1Close H r α ε Γ u Γ₀ u₀ := by
    obtain ⟨σ, h1, h2, h3⟩ := hcl
    have hle : min ε (min κ₀ κ₁) ≤ ε := min_le_left _ _
    refine ⟨σ, fun z => (h1 z).trans_le hle, fun z hz hw =>
      ⟨(h2 z hz hw).1.trans_le hle, (h2 z hz hw).2.trans_le hle⟩, fun z => ?_⟩
    obtain ⟨s, hs⟩ := h3 z
    exact ⟨s, fun q hq => ⟨(hs q hq).1.trans (by gcongr), (hs q hq).2.trans (by gcongr)⟩⟩
  obtain ⟨ψ, hψ, hψb, hψΓ, hψr, hψ3, hclose⟩ := hN p hp Γ u hu hcl'
  have hψball : ∀ z ∈ ball (0 : ℂ) 1, ψ z ∈ ball (0 : ℂ) 1 := fun z hz => by
    by_contra hc
    have h1 : 1 ≤ ‖ψ z‖ := by simpa using hc
    have h2 : ψ z = z := hψb.1 (hψr _ (hr₁.le.trans h1))
    rw [h2] at h1
    exact absurd h1 (not_le.2 (by simpa using hz))
  have hψΓ' : ∀ z, z ∉ (Γ₀ : Set ℂ) → ψ z ∉ (Γ : Set ℂ) := fun z hz h => by
    rw [← hψΓ] at h
    obtain ⟨x, hx, hxz⟩ := h
    exact hz (hψb.1 hxz ▸ hx)
  have hψcirc : ∀ t, ψ (ccwLoop 1 t) = ccwLoop 1 t := fun t => by
    apply hψr
    have : ‖ccwLoop 1 t‖ = 1 := by simp [ccwLoop, Complex.norm_exp]
    rw [this]; exact hr₁.le
  have hmaps : MapsTo ψ (closedBall 0 1 \ (Γ₀ : Set ℂ)) (closedBall 0 1 \ (Γ : Set ℂ)) := by
    rintro z ⟨hz, hzΓ⟩
    refine ⟨?_, hψΓ' z hzΓ⟩
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
    · exact ball_subset_closedBall (hψball z (by simpa using h))
    · rw [hψr z (h ▸ hr₁.le)]; exact hz
  have hUs : ContDiffOn ℝ ∞ (fun x => u (ψ x)) (closedBall 0 1 \ (Γ₀ : Set ℂ)) :=
    hu.2.1.comp hψ.contDiffOn hmaps
  have hK₀ := hR p hp (hpp.trans_le ((min_le_right _ _).trans (min_le_left _ _))) Γ u ψ hu hψ hψb
    hψΓ hψr (fun k hk z => (hψ3 k hk z).trans hmκ₀)
    (fun z hz => by
      have hw : min κ₁ (min (κ₀ / M) (1 / 2)) * cylWeight Γ₀ z ^ β ≤ κ₀ := by
        calc min κ₁ (min (κ₀ / M) (1 / 2)) * cylWeight Γ₀ z ^ β ≤ κ₀ / M * M := by
              gcongr
              · exact Real.rpow_nonneg (cylWeight_pos hz.2).le _
              · exact (min_le_right _ _).trans (min_le_left _ _)
              · exact hM z hz.1
          _ = κ₀ := by field_simp
      exact ⟨(hclose z hz).1.trans (by gcongr), (hclose z hz).2.trans (by gcongr)⟩)
    ⟨c₁, c₀, hc₁, hc₀, fun t => (hcc t).trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  obtain ⟨v, pr, hv, hvr, hpr, hprd, hb⟩ := hG (fun x => u (ψ x)) hUs
    (fun z hz => by
      have hw0 := Real.rpow_nonneg (cylWeight_pos hz.2).le β
      have hw : min κ₁ (min (κ₀ / M) (1 / 2)) * cylWeight Γ₀ z ^ β ≤ κ₁ * cylWeight Γ₀ z ^ β :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hw0
      exact ⟨(hclose z hz).1.trans (by gcongr), (hclose z hz).2.trans (by gcongr)⟩) hK₀
    ⟨c₁, c₀, fun t => ⟨(hc₁.1 t).1, by simpa only [hψcirc t] using (hc₁.1 t).2⟩, hc₀.1,
      fun t => (hcc t).trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  refine ⟨v, hv, hvr, fun z hz => ⟨(hb z hz).1, (hb z hz).2.1, (hb z hz).2.2.1, (hb z hz).2.2.2, ?_⟩⟩
  obtain ⟨x, hx, rfl⟩ := hpr.2.2 hz
  have hD : IsOpen (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) := isOpen_ball.sdiff Γ₀.finite_toSet.isClosed
  obtain ⟨hc, R, hR1, hΦs, hΦb, -⟩ := hΦ
  have hmem : (pr x, v (pr x)) ∈ (ball (0 : ℂ) R \ (Γ₀ : Set ℂ)) ×ˢ ball (0 : ℂ) c :=
    ⟨⟨ball_subset_ball hR1.le hz.1, hz.2⟩, by simpa using (hb _ hz).1⟩
  have hopen : IsOpen ((ball (0 : ℂ) R \ (Γ₀ : Set ℂ)) ×ˢ ball (0 : ℂ) c) :=
    (isOpen_ball.sdiff Γ₀.finite_toSet.isClosed).prod isOpen_ball
  refine graphDbarPoint_eq_zero_of_graph_comp_eq Φ _ (fun y => u (ψ y)) v pr x (hprd x hx).1
    (hprd x hx).2.1 ((hv.contDiffAt (Γ₀.finite_toSet.isClosed.isOpen_compl.mem_nhds hz.2)).differentiableAt
      (by simp)) ((hΦs.contDiffAt (hopen.mem_nhds hmem)).differentiableAt (by simp))
    (hΦb _ hmem.1 _ hmem.2).2 ?_ ?_
  · filter_upwards [hD.mem_nhds hx] with y hy using (hprd y hy).2.2
  · intro a
    have hψx : ψ x ∈ ball (0 : ℂ) 1 \ (Γ : Set ℂ) := ⟨hψball x hx.1, hψΓ' x hx.2⟩
    obtain ⟨hud, huJ⟩ := hu.2.2.2.1 _ hψx
    have hψd : DifferentiableAt ℝ ψ x := (hψ.differentiable (by simp)) x
    have hcompd : fderiv ℝ (fun y => u (ψ y)) x = (fderiv ℝ u (ψ x)).comp (fderiv ℝ ψ x) :=
      fderiv_comp x hud hψd
    have hψ1 : ‖fderiv ℝ ψ x - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 2 := by
      have h := hψ3 1 (by norm_num) x
      rw [norm_iteratedFDeriv_one, fderiv_fun_sub hψd differentiableAt_fun_id, fderiv_fun_id] at h
      exact h.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hinj : Function.Injective (fderiv ℝ ψ x) := by
      refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
      have h := (fderiv ℝ ψ x - ContinuousLinearMap.id ℝ ℂ).le_of_opNorm_le hψ1 a
      simp only [ContinuousLinearMap.sub_apply, ha, ContinuousLinearMap.id_apply, zero_sub,
        norm_neg] at h
      exact norm_le_zero_iff.1 (by linarith)
    have hsurj : Function.Surjective (fderiv ℝ ψ x) :=
      LinearMap.injective_iff_surjective (f := (fderiv ℝ ψ x : ℂ →ₗ[ℝ] ℂ)).1 hinj
    have hu0 : u (ψ x) ≠ 0 := hu.2.2.1 _ ⟨ball_subset_closedBall hψx.1, hψx.2⟩
    have hJJ := (jtilde_isAlmostComplexOn H hH (J p) (hcomp p hp)).1.2.2 (u (ψ x)) hu0
    obtain ⟨a', ha'⟩ := hsurj (Complex.I * fderiv ℝ ψ x a)
    refine ⟨a', ?_⟩
    rw [hcompd]
    simp only [ContinuousLinearMap.comp_apply, ha']
    generalize fderiv ℝ ψ x a = b
    have h1 : Jtilde H (J p) (u (ψ x)) (fderiv ℝ u (ψ x) Complex.I) = -fderiv ℝ u (ψ x) 1 := by
      unfold JHolomorphic.dbarJ at huJ
      exact (neg_eq_of_add_eq_zero_right huJ).symm
    have h2 : Jtilde H (J p) (u (ψ x)) (fderiv ℝ u (ψ x) 1) = fderiv ℝ u (ψ x) Complex.I := by
      have h := congrArg (fun L : V 1 →L[ℝ] V 1 => L (fderiv ℝ u (ψ x) Complex.I)) hJJ
      simp only [ContinuousLinearMap.comp_apply, h1, map_neg, ContinuousLinearMap.neg_apply,
        ContinuousLinearMap.id_apply, neg_inj] at h
      exact h
    have hb1 : b = b.re • (1 : ℂ) + b.im • Complex.I := by
      apply Complex.ext <;> simp
    have hb2 : Complex.I * b = b.re • Complex.I - b.im • (1 : ℂ) := by
      apply Complex.ext <;> simp
    rw [hb2, map_sub, map_smul, map_smul]
    conv_lhs => rw [hb1, map_add, map_smul, map_smul, map_add, map_smul, map_smul, h1, h2]
    rw [smul_neg, sub_eq_add_neg]

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (C : ℝ)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [TopologicalSpace.SeparableSpace Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2))
    (p₀ : Λ) (hp₀ : ‖p₀‖ < δ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ₀ : Γ₀.Nonempty)
    (hu₀ : IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀) (hemb₀ : IsEmbeddedOnDisk Γ₀ u₀)
    (hpos₀ : 0 < dlambdaEnergy H (ball 0 1 \ Γ₀) u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1))
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ)
    (hlift : ∃ g : ℝ × ℝ → ℂ, Continuous g ∧ ∀ t b : ℝ, |b| < c →
      g (t, b) ∈ ball (0 : ℂ) ρ ∧ Φ (ccwLoop 1 t, (b : ℂ)) = e (g (t, b))) :
    ∀ α : ℝ, 0 < α → ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ β : ℝ, 0 < β ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∃ K : ℝ, ∀ κ : ℝ, 0 < κ →
      ∃ ε : ℝ, 0 < ε ∧ ∀ p : Λ, ‖p‖ < δ → ∀ (Γ : Finset ℂ) (u : ℂ → V 1),
        Γ.Nonempty → IsDiskCurve H (J p) e z₀ (ball 0 ρ) Γ u → IsEmbeddedOnDisk Γ u →
        0 < dlambdaEnergy H (ball 0 1 \ Γ) u →
        (∀ z ∈ Γ, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u (cylEndAt z) Q (-1)) →
        ‖p - p₀‖ < ε → IsExpC1Close H r α ε Γ u Γ₀ u₀ →
        (∃ c c₀ : ℝ → ℂ, HasDiskBoundary e z₀ (ball 0 ρ) u c ∧
          HasDiskBoundary e z₀ (ball 0 ρ) u₀ c₀ ∧ ∀ t, dist (c t) (c₀ t) < ε) →
        ∃ v : ℂ → ℂ, ContDiffOn ℝ ∞ v (Γ₀ : Set ℂ)ᶜ ∧ (∀ t : ℝ, (v (ccwLoop 1 t)).im = 0) ∧
          ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ‖v z‖ < c ∧
            ‖v z‖ ≤ κ * cylWeight Γ₀ z ^ β ∧
            cylWeight Γ₀ z * ‖iteratedFDeriv ℝ 1 v z‖ ≤ κ * cylWeight Γ₀ z ^ β ∧
            cylWeight Γ₀ z ^ 3 * ‖iteratedFDeriv ℝ 3 v z‖ ≤ K ∧
            graphDbarPoint Φ (Jtilde H (J p)) (z, v z, iteratedFDeriv ℝ 1 v z) = 0 :=
  exists_graph_section_of_isExpC1Close_loopClose_puncturedDisk_aux H hH e ρ he z₀ hz₀ C J δ hcomp hsmooth p₀ hp₀ Γ₀ u₀ hu₀ hemb₀ hend₀ c Φ hΦ hlift

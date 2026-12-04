-- Prove2me | solution 1 for FiniteEnergyPlane.energy_ge_of_mapsTo_ball_of_boundary_mem_submodule
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-04T17:18:04.868389+00:00
-- url     : https://prove2.me/submissions/0d8a263e-c427-4738-88ce-4e998adff585

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting
import Theorems.hex_d7.hex_5e.Thm_FiniteEnergyPlane_energy_ge_of_mapsTo_ball
import Theorems.hex_79.hex_7c.Thm_FiniteEnergyPlane_monotoneOn_energy_ratio_of_boundary
import Theorems.hex_03.hex_29.Thm_FiniteEnergyPlane_fderivWithin_I_mul_mem_of_sphere_mem
import Theorems.hex_f5.hex_5d.Thm_FiniteEnergyPlane_exists_fderiv_ne_zero_notMem_submodule_of_not_subset
import Theorems.hex_6a.hex_5b.Thm_FiniteEnergyPlane_exists_cutoff
import Theorems.hex_68.hex_dc.Thm_FiniteEnergyPlane_bracket_le_of_norm_sub_le
import Theorems.hex_b5.hex_a8.Thm_FiniteEnergyPlane_exists_lipschitz_near_compact



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

set_option maxHeartbeats 1000000 in
theorem energy_ge_of_mapsTo_ball_of_boundary_mem_submodule_aux {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (J : F → F →L[ℝ] F) (O : Set F)
    (hJ : JHolomorphic.IsAlmostComplexOn J O) (L : Submodule ℝ F) (J₀ : F →L[ℝ] F)
    (hJL : ∀ y ∈ O, y ∈ L → J y = J₀) (hJ₀L : ∀ a ∈ L, ∀ b ∈ L, inner ℝ (J₀ a) b = 0)
    (Q : Set F) (hQ : IsCompact Q) (hQO : Q ⊆ O) (hQL : ∀ y ∈ Q, y ∈ L) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Q, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ U : Set ℂ, IsOpen U → ¬ closedBall (0 : ℂ) 1 ⊆ U → ∀ u : ℂ → F,
        ContDiffOn ℝ ∞ u (U ∩ closedBall 0 1) →
        JHolomorphic.IsJHolomorphicOn J (U ∩ ball 0 1) u →
        (∀ z ∈ U ∩ sphere (0 : ℂ) 1, u z ∈ L) →
        Set.MapsTo u (U ∩ closedBall 0 1) (ball x r) →
        (∀ K : Set F, IsCompact K → K ⊆ ball x r →
          IsCompact (U ∩ closedBall 0 1 ∩ u ⁻¹' K)) →
        x ∈ u '' (U ∩ closedBall 0 1) →
        ENNReal.ofReal (c * r ^ 2) ≤ ∫⁻ z in U ∩ ball 0 1, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) := by
  classical
  rcases Q.eq_empty_or_nonempty with hQe | ⟨x₀, hx₀⟩
  · exact ⟨1, one_pos, 1, one_pos, fun x hx => by simp [hQe] at hx⟩
  obtain ⟨hO, hJC, hJJO⟩ := hJ
  have hJ0 : J₀.comp J₀ = -ContinuousLinearMap.id ℝ F := by
    rw [← hJL x₀ (hQO hx₀) (hQL x₀ hx₀)]; exact hJJO x₀ (hQO hx₀)
  have hJJ : ∀ v, J₀ (J₀ v) = -v := fun v => by
    simpa using congrArg (fun T : F →L[ℝ] F => T v) hJ0
  have hLc : IsClosed (L : Set F) := Submodule.closed_of_finiteDimensional L
  -- constants
  set b := max ‖J₀‖ 1 with hbdef
  have hb1 : 1 ≤ b := le_max_right _ _
  have hb0 : 0 < b := by linarith
  have hJb : ‖J₀‖ ≤ b := le_max_left _ _
  have hJn : ∀ v, ‖J₀ v‖ ≤ b * ‖v‖ := fun v =>
    (J₀.le_opNorm v).trans (mul_le_mul_of_nonneg_right hJb (norm_nonneg _))
  set γ := 1 + b ^ 2 with hγ
  have hγ1 : 1 ≤ γ := by nlinarith
  have hγ0 : 0 < γ := by linarith
  -- Lipschitz bound for `J` near `Q`
  obtain ⟨δ, hδ, Λ, hΛ, hLip⟩ :=
    exists_lipschitz_near_compact hO (hJC.of_le (by exact_mod_cast le_top)) hQ hQO
  -- interior monotonicity on a closed thickening of `Q`
  have hKc : IsCompact (cthickening (δ / 2) Q) := hQ.cthickening
  have hKO : cthickening (δ / 2) Q ⊆ O := by
    rw [hQ.cthickening_eq_biUnion_closedBall (by linarith)]
    intro y hy
    simp only [mem_iUnion] at hy
    obtain ⟨p, hp, hyp⟩ := hy
    exact (hLip p hp).1 (closedBall_subset_closedBall (by linarith) hyp)
  obtain ⟨ri, hri, ci, hci, hint⟩ :=
    energy_ge_of_mapsTo_ball J O ⟨hO, hJC, hJJO⟩ _ hKc hKO
  obtain ⟨φ, hφc, hφ1, hφ0, hφb, hφd, hφd0, Mφ, hMφ⟩ := exists_cutoff
  set r₀ := min (min (δ / 2) ri) (1 / (4 * γ ^ 2 * b * (Λ + 1))) with hr₀
  have hr₀δ : r₀ ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hr₀i : r₀ ≤ ri := (min_le_left _ _).trans (min_le_right _ _)
  have hr₀Λ : r₀ ≤ 1 / (4 * γ ^ 2 * b * (Λ + 1)) := min_le_right _ _
  have hr₀0 : 0 < r₀ := lt_min (lt_min (by linarith) hri) (by positivity)
  set κ := 2 * (((1 + b ^ 2) * b + 2 * (1 + b ^ 2) ^ 2 * b) * Λ) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  set X := Real.exp (κ * r₀) with hX
  have hX1 : 1 ≤ X := Real.one_le_exp (by positivity)
  set k := 3 / (4 * (b + 2) ^ 2) with hk
  have hk0 : 0 < k := by positivity
  -- pure algebra, done in a small context
  have hkb : k * (b + 2) ^ 2 = 3 / 4 := by rw [hk]; field_simp
  have h3γ : (1 + b ^ 2) * b * (1 / (4 * (1 + b ^ 2) ^ 2 * b)) = 1 / (4 * (1 + b ^ 2)) := by
    field_simp; try ring
  have hcancel : ∀ X' A T : ℝ, X' ≠ 0 → T ≠ 0 → X' * A / T ^ 2 * (T ^ 2 / X') = A := by
    intro X' A T h1 h2; field_simp
  have halg : ∀ d' r' X' : ℝ, d' ≠ 0 → X' ≠ 0 → γ * b * (k * ci / (900 * γ ^ 3 * b * X') * r' ^ 2) =
      k * (ci * (d' / 2) ^ 2) / (5 * γ * d') ^ 2 * ((r' / 3) ^ 2 / X') := by
    intro d' r' X' hd' hX'; rw [hk]; field_simp; ring
  have h5γ : 5 * γ * (1 / (20 * γ)) = 1 / 4 := by field_simp; ring
  have hΛr₀ : Λ * r₀ ≤ 1 / (4 * γ ^ 2 * b) := by
    calc Λ * r₀ ≤ Λ * (1 / (4 * γ ^ 2 * b * (Λ + 1))) := mul_le_mul_of_nonneg_left hr₀Λ hΛ
      _ = 1 / (4 * γ ^ 2 * b) * (Λ / (Λ + 1)) := by field_simp
      _ ≤ 1 / (4 * γ ^ 2 * b) * 1 := by
          gcongr; rw [div_le_one (by linarith)]; linarith
      _ = 1 / (4 * γ ^ 2 * b) := mul_one _
  refine ⟨r₀, hr₀0, k * ci / (900 * γ ^ 3 * b * X), by positivity, ?_⟩
  intro x hxQ r hr hrr₀ U hU hD u huC hhol hbdry hmaps hprop hximg
  have hxL : x ∈ L := hQL x hxQ
  have hxO : closedBall x δ ⊆ O := (hLip x hxQ).1
  have hballδ : ball x r ⊆ closedBall x δ :=
    (ball_subset_closedBall).trans (closedBall_subset_closedBall (by linarith))
  have huO : ∀ z ∈ U ∩ closedBall 0 1, u z ∈ O := fun z hz => hxO (hballδ (hmaps hz))
  have hUB : U ∩ ball 0 1 ⊆ U ∩ closedBall 0 1 := inter_subset_inter_right _ ball_subset_closedBall
  -- the Cauchy–Riemann equation in the form `u_t = J(u) u_s`
  have hCR : ∀ z ∈ U ∩ ball 0 1, fderiv ℝ u z Complex.I = J (u z) (fderiv ℝ u z 1) := by
    intro z hz
    have h0 := (hhol z hz).2
    have hJJz := hJJO (u z) (huO z (hUB hz))
    have h1 := congrArg (J (u z)) h0
    have h2 : J (u z) (J (u z) (fderiv ℝ u z Complex.I)) = -fderiv ℝ u z Complex.I := by
      simpa using congrArg (fun T : F →L[ℝ] F => T (fderiv ℝ u z Complex.I)) hJJz
    simp only [JHolomorphic.dbarJ, map_add, h2, map_zero] at h1
    exact (eq_of_sub_eq_zero (by rw [← h1]; abel)).symm
  -- a point near `x` off `L`
  set J' : F → F →L[ℝ] F := fun y => if y ∈ L then J₀ else J y with hJ'
  have htr : ∀ y ∈ L, ∀ v ∈ L, J' y v ∈ L → v = 0 := by
    intro y hy v hv h
    simp only [hJ', if_pos hy] at h
    have h1 := hJ₀L v hv (J₀ v) h
    have h2 : J₀ v = 0 := by
      rw [real_inner_self_eq_norm_sq] at h1
      exact norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h1)
    have := hJJ v
    rw [h2, map_zero] at this
    exact neg_eq_zero.1 this.symm
  have hhol' : ∀ z ∈ U ∩ ball 0 1, fderiv ℝ u z Complex.I = J' (u z) (fderiv ℝ u z 1) := by
    intro z hz
    rw [hCR z hz]
    by_cases h : u z ∈ L
    · simp only [hJ', if_pos h, hJL (u z) (huO z (hUB hz)) h]
    · simp only [hJ', if_neg h]
  have hfib : IsCompact (U ∩ closedBall 0 1 ∩ u ⁻¹' {x}) :=
    hprop {x} isCompact_singleton (singleton_subset_iff.2 (mem_ball_self hr))
  set η := 1 / (20 * γ) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 / 20 := by
    rw [hη, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hγ1]
  obtain ⟨z', hz'U, hz'x, -, hz'L⟩ :=
    exists_fderiv_ne_zero_notMem_submodule_of_not_subset J' L htr hU hD
      (huC.of_le (by exact_mod_cast le_top)) hhol' hximg hfib (mul_pos hη0 hr)
  set q' := u z' with hq'
  set d := infDist q' (L : Set F) with hd
  have hd0 : 0 < d := (hLc.notMem_iff_infDist_pos ⟨0, L.zero_mem⟩).1 hz'L
  have hdx : d < η * r := by
    calc d ≤ dist q' x := infDist_le_dist_of_mem hxL
      _ = ‖q' - x‖ := dist_eq_norm _ _
      _ < η * r := hz'x
  have hηr : η * r ≤ r / 20 := by nlinarith only [hη1, hr]
  obtain ⟨p, hpL, hq'p⟩ := (infDist_lt_iff ⟨0, L.zero_mem⟩).1 (show d < 2 * d by linarith)
  have hq'p' : ‖q' - p‖ < 2 * d := by rwa [← dist_eq_norm]
  clear_value d
  have hpx : ‖p - x‖ < 3 * (η * r) := by
    calc ‖p - x‖ = ‖(q' - x) - (q' - p)‖ := by congr 1; abel
      _ ≤ ‖q' - x‖ + ‖q' - p‖ := norm_sub_le _ _
      _ < η * r + 2 * (η * r) := add_lt_add hz'x (by linarith)
      _ = 3 * (η * r) := by ring
  have hpδ : p ∈ closedBall x δ := by
    rw [mem_closedBall, dist_eq_norm]; linarith
  have hJp : J p = J₀ := hJL p (hxO hpδ) hpL
  -- the frozen structure near `p`
  set S := r / 2 with hS
  have hS0 : 0 < S := by positivity
  have hΛS : Λ * S ≤ 1 / (4 * (1 + b ^ 2) ^ 2 * b) := by
    have h1 := hΛr₀
    have h2 : Λ * S ≤ Λ * r₀ := mul_le_mul_of_nonneg_left (by linarith) hΛ
    linarith
  have hJA : ∀ z ∈ U ∩ closedBall 0 1, ‖J (u z) - J₀‖ ≤ Λ * ‖u z - p‖ := by
    intro z hz
    rw [← hJp]
    exact ((hLip x hxQ).2 (u z) (hballδ (hmaps hz))).2 p hpδ
  have hholBR : ∀ z ∈ U ∩ ball 0 1, ‖u z - p‖ < S →
      fderiv ℝ u z Complex.I = J (u z) (fderiv ℝ u z 1) ∧ ‖J (u z) - J₀‖ ≤ Λ * ‖u z - p‖ :=
    fun z hz _ => ⟨hCR z hz, hJA z (hUB hz)⟩
  have hbd : ∀ z ∈ U ∩ sphere (0 : ℂ) 1, u z ∈ L ∧
      fderivWithin ℝ u (U ∩ closedBall 0 1) z (Complex.I * z) ∈ L := by
    intro z hz
    refine ⟨hbdry z hz, fderivWithin_I_mul_mem_of_sphere_mem L hLc hU hz ?_ hbdry⟩
    exact (huC.differentiableOn (by simp)) z ⟨hz.1, sphere_subset_closedBall hz.2⟩
  have hpropBR : ∀ ρ, ρ < S → IsCompact {z | z ∈ U ∩ closedBall 0 1 ∧ ‖u z - p‖ ≤ ρ} := by
    intro ρ hρ
    have e : {z | z ∈ U ∩ closedBall 0 1 ∧ ‖u z - p‖ ≤ ρ} =
        U ∩ closedBall 0 1 ∩ u ⁻¹' closedBall p ρ := by
      ext z; simp [mem_closedBall, dist_eq_norm]
    rw [e]
    refine hprop _ (isCompact_closedBall p ρ) (fun y hy => ?_)
    rw [mem_closedBall, dist_eq_norm] at hy
    rw [mem_ball, dist_eq_norm]
    calc ‖y - x‖ = ‖(y - p) + (p - x)‖ := by congr 1; abel
      _ ≤ ‖y - p‖ + ‖p - x‖ := norm_add_le _ _
      _ < r := by linarith
  have hu2 : ContDiffOn ℝ 2 u (U ∩ closedBall 0 1) := huC.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  obtain ⟨hΦ, hmono⟩ := monotoneOn_energy_ratio_of_boundary J₀ hJ0 hb1 hJb L hJ₀L hΛ hS0 hΛS p hpL
    (fun z => J (u z)) hU hu2 hholBR hbd hpropBR
    hφc hφ0 hφb hφd hφd0 hMφ
  -- the frozen metric
  let gB : F →L[ℝ] F →L[ℝ] ℝ := innerSL ℝ + (innerSL ℝ).bilinearComp J₀ J₀
  have hg : ∀ v v', gB v v' = inner ℝ v v' + inner ℝ (J₀ v) (J₀ v') := fun v v' => rfl
  have hgN : ∀ v, ‖v‖ ^ 2 ≤ gB v v := fun v => by
    rw [hg, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    nlinarith only [sq_nonneg ‖J₀ v‖]
  have hgU : ∀ v, gB v v ≤ γ * ‖v‖ ^ 2 := fun v => by
    rw [hg, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    have h2 : ‖J₀ v‖ ^ 2 ≤ (b * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hJn v) 2
    rw [hγ]; nlinarith only [h2]
  have hgle : ∀ v v', |gB v v'| ≤ γ * ‖v‖ * ‖v'‖ := by
    intro v v'
    have h1 := abs_real_inner_le_norm v v'
    have h2 := abs_real_inner_le_norm (J₀ v) (J₀ v')
    have h4 : ‖J₀ v‖ * ‖J₀ v'‖ ≤ b * ‖v‖ * (b * ‖v'‖) :=
      mul_le_mul (hJn v) (hJn v') (norm_nonneg _) (by positivity)
    rw [hg]
    calc |inner ℝ v v' + inner ℝ (J₀ v) (J₀ v')| ≤ ‖v‖ * ‖v'‖ + ‖J₀ v‖ * ‖J₀ v'‖ :=
          (abs_add_le _ _).trans (add_le_add h1 h2)
      _ ≤ γ * ‖v‖ * ‖v'‖ := by rw [hγ]; nlinarith only [h4, mul_nonneg (norm_nonneg v) (norm_nonneg v')]
  set f : ℂ → ℝ := fun z => inner ℝ (u z - p) (u z - p) + inner ℝ (J₀ (u z - p)) (J₀ (u z - p))
    with hf
  set a : ℂ → ℝ := fun z => inner ℝ (J₀ (fderiv ℝ u z 1)) (fderiv ℝ u z Complex.I) +
    inner ℝ (J₀ (J₀ (fderiv ℝ u z 1))) (J₀ (fderiv ℝ u z Complex.I)) with ha
  set E : ℝ → ℝ := fun s => ∫ z in ball (0 : ℂ) 1,
    (U ∩ closedBall 0 1).indicator (fun z => φ ((s ^ 2)⁻¹ * f z)) z * a z with hE
  -- interior monotonicity at `q'`, radius `d / 2`
  set U' := U ∩ ball 0 1 ∩ u ⁻¹' ball q' (d / 2) with hU'
  have hcont : ContinuousOn u (U ∩ ball 0 1) := huC.continuousOn.mono hUB
  have hU'o : IsOpen U' := hcont.isOpen_inter_preimage (hU.inter isOpen_ball) isOpen_ball
  have hq'r : ball q' (d / 2) ⊆ ball x r := by
    intro y hy
    rw [mem_ball, dist_eq_norm] at hy ⊢
    calc ‖y - x‖ = ‖(y - q') + (q' - x)‖ := by congr 1; abel
      _ ≤ ‖y - q'‖ + ‖q' - x‖ := norm_add_le _ _
      _ < r := by linarith
  have hnotL : ∀ y ∈ ball q' (d / 2), y ∉ L := by
    intro y hy hyL
    have h1 : d ≤ dist q' y := by rw [hd]; exact infDist_le_dist_of_mem hyL
    rw [mem_ball, dist_comm] at hy
    linarith
  have hpropU' : ∀ K' : Set F, IsCompact K' → K' ⊆ ball q' (d / 2) →
      IsCompact (U' ∩ u ⁻¹' K') := by
    intro K' hK' hK'b
    have e : U' ∩ u ⁻¹' K' = U ∩ closedBall 0 1 ∩ u ⁻¹' K' := by
      ext z
      constructor
      · rintro ⟨⟨⟨hzU, hzb⟩, -⟩, hzK⟩
        exact ⟨⟨hzU, ball_subset_closedBall hzb⟩, hzK⟩
      · rintro ⟨⟨hzU, hzb⟩, hzK⟩
        have hzb' : z ∈ ball (0 : ℂ) 1 := by
          rcases (mem_closedBall.1 hzb).lt_or_eq with h | h
          · exact mem_ball.2 h
          · exact absurd (hbdry z ⟨hzU, mem_sphere.2 h⟩) (hnotL _ (hK'b hzK))
        exact ⟨⟨⟨hzU, hzb'⟩, hK'b hzK⟩, hzK⟩
    rw [e]
    exact hprop K' hK' (hK'b.trans hq'r)
  have hq'K : q' ∈ cthickening (δ / 2) Q :=
    mem_cthickening_of_dist_le q' x (δ / 2) Q hxQ (by rw [dist_eq_norm]; linarith)
  have hEi : ENNReal.ofReal (ci * (d / 2) ^ 2) ≤ ∫⁻ z in U', ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) :=
    hint q' hq'K (d / 2) (by positivity) (by linarith) U' hU'o u
    (huC.mono (fun z hz => hUB hz.1)) (fun z hz => hhol z hz.1) (fun z hz => hz.2) hpropU'
    ⟨z', ⟨hz'U, mem_ball_self (by positivity)⟩, rfl⟩
  -- the cutoff energy at the small scale `s₁`
  set s₁ := 5 * γ * d with hs₁
  have hs₁0 : 0 < s₁ := by positivity
  have h5γη : 5 * γ * η = 1 / 4 := by rw [hη]; exact h5γ
  have hs₁S : s₁ < S := by
    have : s₁ < 5 * γ * (η * r) := by rw [hs₁]; exact mul_lt_mul_of_pos_left hdx (by positivity)
    have e : 5 * γ * (η * r) = r / 4 := by rw [← mul_assoc, h5γη]; ring
    rw [hS]; linarith
  have hon : ∀ z ∈ U', ENNReal.ofReal (k * ‖fderiv ℝ u z‖ ^ 2) ≤
      ENNReal.ofReal ((U ∩ closedBall 0 1).indicator (fun z => φ ((s₁ ^ 2)⁻¹ * f z)) z * a z) := by
    intro z hz
    obtain ⟨hzUB, hzq⟩ := hz
    have hzq' : ‖u z - q'‖ < d / 2 := by
      rw [mem_preimage, mem_ball, dist_eq_norm] at hzq; exact hzq
    have hzp : ‖u z - p‖ < 5 / 2 * d := by
      calc ‖u z - p‖ = ‖(u z - q') + (q' - p)‖ := by congr 1; abel
        _ ≤ ‖u z - q'‖ + ‖q' - p‖ := norm_add_le _ _
        _ < 5 / 2 * d := by linarith
    have hfz : (s₁ ^ 2)⁻¹ * f z ≤ 1 / 4 := by
      have h1 : f z ≤ γ * (5 / 2 * d) ^ 2 :=
        (hgU _).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hzp.le 2) hγ0.le)
      have h2 : γ * (5 / 2 * d) ^ 2 ≤ s₁ ^ 2 / 4 := by
        rw [hs₁]; nlinarith only [mul_nonneg (mul_nonneg hγ0.le (sq_nonneg d)) (sub_nonneg.2 hγ1)]
      rw [inv_mul_le_iff₀ (by positivity)]; linarith only [h1, h2]
    rw [indicator_of_mem (hUB hzUB), hφ1 _ hfz, one_mul]
    apply ENNReal.ofReal_le_ofReal
    set w := fderiv ℝ u z 1 with hw
    have hy : fderiv ℝ u z Complex.I = J (u z) w := hCR z hzUB
    set ε := Λ * ‖u z - p‖ with hε
    have hεA : ‖J (u z) - J₀‖ ≤ ε := hJA z (hUB hzUB)
    have hε0 : 0 ≤ ε := by positivity
    have hγbε : (1 + b ^ 2) * b * ε ≤ 1 / 4 := by
      have h1 : ε ≤ Λ * S := mul_le_mul_of_nonneg_left (by linarith) hΛ
      have h2 : (1 + b ^ 2) * b * (Λ * S) ≤ (1 + b ^ 2) * b * (1 / (4 * (1 + b ^ 2) ^ 2 * b)) :=
        mul_le_mul_of_nonneg_left hΛS (by positivity)
      have h3 := h3γ
      have h4 : 1 / (4 * (1 + b ^ 2)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [sq_nonneg b]
      have h5 : (1 + b ^ 2) * b * ε ≤ (1 + b ^ 2) * b * (Λ * S) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith
    have hε1 : ε ≤ 1 := by
      have : 1 ≤ (1 + b ^ 2) * b := one_le_mul_of_one_le_of_one_le (by nlinarith only [sq_nonneg b]) hb1
      linarith only [le_mul_of_one_le_left hε0 this, hγbε]
    have hbr := (bracket_le_of_norm_sub_le J₀ (J (u z)) hJ0 hJb hεA w w).2
    rw [← hy] at hbr
    have haz : a z = inner ℝ (J₀ w) (fderiv ℝ u z Complex.I) +
        inner ℝ (J₀ (J₀ w)) (J₀ (fderiv ℝ u z Complex.I)) := rfl
    have hgw : 0 ≤ inner ℝ w w + inner ℝ (J₀ w) (J₀ w) := (sq_nonneg _).trans (hgN w)
    have hwa : 3 / 4 * ‖w‖ ^ 2 ≤ a z := by
      rw [haz]
      have h1 : (inner ℝ w w + inner ℝ (J₀ w) (J₀ w)) * (3 / 4) ≤
          (inner ℝ w w + inner ℝ (J₀ w) (J₀ w)) * (1 - (1 + b ^ 2) * b * ε) :=
        mul_le_mul_of_nonneg_left (by linarith) hgw
      have h2 := hgN w
      rw [hg] at h2
      linarith only [h1, h2, hbr]
    have hAn : ‖J (u z)‖ ≤ b + 1 := by
      calc ‖J (u z)‖ = ‖J₀ + (J (u z) - J₀)‖ := by congr 1; abel
        _ ≤ ‖J₀‖ + ‖J (u z) - J₀‖ := norm_add_le _ _
        _ ≤ b + 1 := add_le_add hJb (hεA.trans hε1)
    have hLh : ∀ h : ℂ, fderiv ℝ u z h = h.re • w + h.im • J (u z) w := by
      intro h
      have e : h = h.re • (1 : ℂ) + h.im • Complex.I := by
        apply Complex.ext <;> simp
      conv_lhs => rw [e]
      rw [map_add, map_smul, map_smul, hy]
    have hDu : ‖fderiv ℝ u z‖ ≤ (b + 2) * ‖w‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun h => ?_)
      rw [hLh]
      have hAw : ‖J (u z) w‖ ≤ (b + 1) * ‖w‖ :=
        ((J (u z)).le_opNorm w).trans (mul_le_mul_of_nonneg_right hAn (norm_nonneg _))
      calc ‖h.re • w + h.im • J (u z) w‖ ≤ |h.re| * ‖w‖ + |h.im| * ((b + 1) * ‖w‖) := by
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [norm_smul, Real.norm_eq_abs]
            · rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left hAw (abs_nonneg _)
        _ ≤ ‖h‖ * ‖w‖ + ‖h‖ * ((b + 1) * ‖w‖) :=
            add_le_add (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm h) (norm_nonneg _))
              (mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm h) (by positivity))
        _ = (b + 2) * ‖w‖ * ‖h‖ := by ring
    have h1 : ‖fderiv ℝ u z‖ ^ 2 ≤ ((b + 2) * ‖w‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hDu 2
    calc k * ‖fderiv ℝ u z‖ ^ 2 ≤ k * ((b + 2) * ‖w‖) ^ 2 := mul_le_mul_of_nonneg_left h1 hk0.le
      _ = 3 / 4 * ‖w‖ ^ 2 := by rw [mul_pow, ← mul_assoc, hkb]
      _ ≤ a z := hwa
  have hE1 : ENNReal.ofReal (k * (ci * (d / 2) ^ 2)) ≤ ENNReal.ofReal (E s₁) := by
    have hi := hΦ s₁ ⟨hs₁0, hs₁S⟩
    rw [show E s₁ = ∫ z in ball (0 : ℂ) 1, (U ∩ closedBall 0 1).indicator
        (fun z => φ ((s₁ ^ 2)⁻¹ * f z)) z * a z from rfl,
      ofReal_integral_eq_lintegral_ofReal hi.1
        ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall hi.2))]
    calc ENNReal.ofReal (k * (ci * (d / 2) ^ 2))
        = ENNReal.ofReal k * ENNReal.ofReal (ci * (d / 2) ^ 2) := ENNReal.ofReal_mul hk0.le
      _ ≤ ENNReal.ofReal k * ∫⁻ z in U', ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) :=
          mul_le_mul_right hEi _
      _ = ∫⁻ z in U', ENNReal.ofReal (k * ‖fderiv ℝ u z‖ ^ 2) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          simp_rw [ENNReal.ofReal_mul hk0.le]
      _ ≤ ∫⁻ z in U', ENNReal.ofReal ((U ∩ closedBall 0 1).indicator
            (fun z => φ ((s₁ ^ 2)⁻¹ * f z)) z * a z) := setLIntegral_mono' hU'o.measurableSet hon
      _ ≤ _ := lintegral_mono_set (fun z hz => hz.1.2)
  have hEnn : ∀ s, 0 < s → s < S → 0 ≤ E s := fun s hs hsS =>
    setIntegral_nonneg measurableSet_ball (hΦ s ⟨hs, hsS⟩).2
  have hEs₁ : k * (ci * (d / 2) ^ 2) ≤ E s₁ :=
    (ENNReal.ofReal_le_ofReal_iff (hEnn s₁ hs₁0 hs₁S)).1 hE1
  -- transport to the scale `S' = r / 3`
  set S' := r / 3 with hS'
  have hS'0 : 0 < S' := by positivity
  have hS'S : S' < S := by rw [hS', hS]; linarith
  have hs₁S' : s₁ ≤ S' := by
    have : s₁ < 5 * γ * (η * r) := by rw [hs₁]; exact mul_lt_mul_of_pos_left hdx (by positivity)
    have e : 5 * γ * (η * r) = r / 4 := by rw [← mul_assoc, h5γη]; ring
    rw [hS']; linarith
  have hm : Real.exp (κ * s₁) * E s₁ / s₁ ^ 2 ≤ Real.exp (κ * S') * E S' / S' ^ 2 :=
    hmono ⟨hs₁0, hs₁S⟩ ⟨hS'0, hS'S⟩ hs₁S'
  have hES' := hEnn S' hS'0 hS'S
  have hk1 : k * (ci * (d / 2) ^ 2) / s₁ ^ 2 ≤ Real.exp (κ * s₁) * E s₁ / s₁ ^ 2 := by
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact hEs₁.trans (le_mul_of_one_le_left (hEnn s₁ hs₁0 hs₁S) (Real.one_le_exp (by positivity)))
  have hk2 : Real.exp (κ * S') * E S' / S' ^ 2 ≤ X * E S' / S' ^ 2 := by
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hES'
    exact mul_le_mul_of_nonneg_left (by rw [hS']; linarith) hκ0
  have key := hk1.trans (hm.trans hk2)
  have hX0 : 0 < X := by positivity
  have hfinal : γ * b * (k * ci / (900 * γ ^ 3 * b * X) * r ^ 2) ≤ E S' := by
    have e : γ * b * (k * ci / (900 * γ ^ 3 * b * X) * r ^ 2) =
        k * (ci * (d / 2) ^ 2) / s₁ ^ 2 * (S' ^ 2 / X) := by
      rw [hs₁, hS']; exact halg d r X hd0.ne' hX0.ne'
    rw [e]
    calc k * (ci * (d / 2) ^ 2) / s₁ ^ 2 * (S' ^ 2 / X) ≤ X * E S' / S' ^ 2 * (S' ^ 2 / X) :=
          mul_le_mul_of_nonneg_right key (by positivity)
      _ = E S' := hcancel X (E S') S' hX0.ne' hS'0.ne'
  -- comparison with the Dirichlet energy
  have hIle : ENNReal.ofReal (E S') ≤
      ENNReal.ofReal (γ * b) * ∫⁻ z in U ∩ ball 0 1, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) := by
    have hi := hΦ S' ⟨hS'0, hS'S⟩
    rw [show E S' = ∫ z in ball (0 : ℂ) 1, (U ∩ closedBall 0 1).indicator
        (fun z => φ ((S' ^ 2)⁻¹ * f z)) z * a z from rfl,
      ofReal_integral_eq_lintegral_ofReal hi.1
        ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall hi.2)),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_indicator (hU.inter isOpen_ball).measurableSet]
    refine (setLIntegral_mono' measurableSet_ball (fun z hzb => ?_)).trans
      (setLIntegral_le_lintegral _ _)
    by_cases hz : z ∈ U
    · have hzUB : z ∈ U ∩ ball 0 1 := ⟨hz, hzb⟩
      rw [indicator_of_mem (hUB hzUB), indicator_of_mem hzUB, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hx : ‖fderiv ℝ u z 1‖ ≤ ‖fderiv ℝ u z‖ := by
        simpa using (fderiv ℝ u z).le_opNorm 1
      have hy : ‖fderiv ℝ u z Complex.I‖ ≤ ‖fderiv ℝ u z‖ := by
        simpa using (fderiv ℝ u z).le_opNorm Complex.I
      have hal : a z ≤ γ * b * ‖fderiv ℝ u z‖ ^ 2 := by
        have h1 : a z ≤ γ * ‖J₀ (fderiv ℝ u z 1)‖ * ‖fderiv ℝ u z Complex.I‖ :=
          (le_abs_self (gB (J₀ (fderiv ℝ u z 1)) (fderiv ℝ u z Complex.I))).trans (hgle _ _)
        have h2 : ‖J₀ (fderiv ℝ u z 1)‖ * ‖fderiv ℝ u z Complex.I‖ ≤
            b * ‖fderiv ℝ u z‖ * ‖fderiv ℝ u z‖ :=
          mul_le_mul ((hJn _).trans (mul_le_mul_of_nonneg_left hx hb0.le)) hy (norm_nonneg _)
            (by positivity)
        calc a z ≤ γ * ‖J₀ (fderiv ℝ u z 1)‖ * ‖fderiv ℝ u z Complex.I‖ := h1
          _ = γ * (‖J₀ (fderiv ℝ u z 1)‖ * ‖fderiv ℝ u z Complex.I‖) := by ring
          _ ≤ γ * (b * ‖fderiv ℝ u z‖ * ‖fderiv ℝ u z‖) := mul_le_mul_of_nonneg_left h2 hγ0.le
          _ = γ * b * ‖fderiv ℝ u z‖ ^ 2 := by ring
      have hφ' := hφb ((S' ^ 2)⁻¹ * f z)
      have hnn : 0 ≤ γ * b * ‖fderiv ℝ u z‖ ^ 2 := by positivity
      rcases le_or_gt 0 (a z) with ha0 | ha0
      · calc φ ((S' ^ 2)⁻¹ * f z) * a z ≤ 1 * a z := mul_le_mul_of_nonneg_right hφ'.2 ha0
          _ ≤ γ * b * ‖fderiv ℝ u z‖ ^ 2 := by rw [one_mul]; exact hal
      · exact (mul_nonpos_of_nonneg_of_nonpos hφ'.1 ha0.le).trans hnn
    · simp [hz]
  have hfin : ENNReal.ofReal (γ * b) * ENNReal.ofReal (k * ci / (900 * γ ^ 3 * b * X) * r ^ 2) ≤
      ENNReal.ofReal (E S') := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hfinal
  have hpos : ENNReal.ofReal (γ * b) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  exact (ENNReal.mul_le_mul_iff_right hpos ENNReal.ofReal_ne_top).1 (hfin.trans hIle)

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

theorem solution {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (J : F → F →L[ℝ] F) (O : Set F)
    (hJ : JHolomorphic.IsAlmostComplexOn J O) (L : Submodule ℝ F) (J₀ : F →L[ℝ] F)
    (hJL : ∀ y ∈ O, y ∈ L → J y = J₀) (hJ₀L : ∀ a ∈ L, ∀ b ∈ L, inner ℝ (J₀ a) b = 0)
    (Q : Set F) (hQ : IsCompact Q) (hQO : Q ⊆ O) (hQL : ∀ y ∈ Q, y ∈ L) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Q, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ U : Set ℂ, IsOpen U → ¬ closedBall (0 : ℂ) 1 ⊆ U → ∀ u : ℂ → F,
        ContDiffOn ℝ ∞ u (U ∩ closedBall 0 1) →
        JHolomorphic.IsJHolomorphicOn J (U ∩ ball 0 1) u →
        (∀ z ∈ U ∩ sphere (0 : ℂ) 1, u z ∈ L) →
        Set.MapsTo u (U ∩ closedBall 0 1) (ball x r) →
        (∀ K : Set F, IsCompact K → K ⊆ ball x r →
          IsCompact (U ∩ closedBall 0 1 ∩ u ⁻¹' K)) →
        x ∈ u '' (U ∩ closedBall 0 1) →
        ENNReal.ofReal (c * r ^ 2) ≤ ∫⁻ z in U ∩ ball 0 1, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) :=
  energy_ge_of_mapsTo_ball_of_boundary_mem_submodule_aux J O hJ L J₀ hJL hJ₀L Q hQ hQO hQL

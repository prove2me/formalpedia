-- Prove2me | solution 1 for FiniteEnergyPlane.false_of_blowup_at_boundary_scale
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-11T09:54:44.962631+00:00
-- url     : https://prove2.me/submissions/2e40255d-dfff-4826-9364-5142a4c54cbf

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_24.hex_78.Thm_FiniteEnergyPlane_exists_halfPlane_limit_of_gradNorm_le
import Theorems.hex_1b.hex_36.Thm_FiniteEnergyPlane_exists_halfPlane_rescaling_of_boundary_scale
import Theorems.hex_a4.hex_7d.Thm_FiniteEnergyPlane_exists_transverse_boundary_curve
import Theorems.hex_fc.hex_7d.Thm_FiniteEnergyPlane_exists_disk_of_halfPlane
import Theorems.hex_52.hex_fe.Thm_FiniteEnergyPlane_tendstoUniformlyOn_comp_of_injOn
import Theorems.hex_d0.hex_43.Thm_FiniteEnergyPlane_diskArea_lt_top
import Theorems.hex_05.hex_16.Thm_FiniteEnergyPlane_exists_leafExitMap
import Theorems.hex_20.hex_dd.Thm_FiniteEnergyPlane_exists_eq_of_locallyInjective_circleLoop
import Theorems.hex_59.hex_2d.Thm_FiniteEnergyPlane_false_of_circleLoops_concentrate
import Theorems.hex_78.hex_4e.Thm_FiniteEnergyPlane_energy_le_diskArea



/-! Glue for P fb9b3dbb: no blow-up at bounded distance from the boundary. -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem false_of_blowup_at_boundary_scale_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (e : ℂ → V 1) (z₀ : ℂ) (he : IsSpecialSpanningDisk H P e z₀)
    (K : Set ℂ) (hK : IsCompact K) (hK₁ : K ⊆ closedBall 0 1) (hK₀ : z₀ ∉ K)
    (q₁ q₂ q₃ : ℂ) (hq₁ : q₁ ∈ sphere (0 : ℂ) 1) (hq₂ : q₂ ∈ sphere (0 : ℂ) 1)
    (hq₃ : q₃ ∈ sphere (0 : ℂ) 1) (h₁₂ : q₁ ≠ q₂) (h₂₃ : q₂ ≠ q₃) (h₁₃ : q₁ ≠ q₃)
    (u : ℕ → ℂ → V 1) (c : ℕ → ℝ → ℂ) (hu : ∀ k, IsEmbeddedHoloDisk H J e z₀ K (u k))
    (hc : ∀ k, HasDiskBoundary e z₀ K (u k) (c k)) (hc₁ : ∀ k, SameLeaf e (c k 0) q₁)
    (hc₂ : ∀ k, SameLeaf e (c k (1 / 4)) q₂) (hc₃ : ∀ k, SameLeaf e (c k (1 / 2)) q₃)
    (ζ : ℕ → ℂ) (hζ : ∀ k, ζ k ∈ closedBall (0 : ℂ) 1) (R ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
    (hε0 : Tendsto ε atTop (𝓝 0)) (hεR : Tendsto (fun k => ε k * R k) atTop atTop)
    (hloc : ∀ k, ∀ y ∈ ball (0 : ℂ) 1, ‖y - ζ k‖ ≤ ε k → gradNorm H (u k) y ≤ 2 * R k)
    (p : ℕ → ℂ) (hp : ∀ k, p k ∈ ball (0 : ℂ) 1 ∧ ‖p k - ζ k‖ * R k ≤ 1)
    (hpR : ∀ k, R k ≤ 2 * gradNorm H (u k) (p k))
    (D : ℝ) (hD : ∀ k, (1 - ‖ζ k‖) * R k ≤ D) : False := by
  classical
  obtain ⟨⟨ρ, hemb, hnice⟩, -, hS, hL, -, -⟩ := id he
  obtain ⟨hz₀, hzero, -⟩ := hnice
  have hρ1 : 1 < ρ := hemb.2.1
  have hBρ : closedBall (0 : ℂ) 1 ⊆ ball 0 ρ := closedBall_subset_ball hρ1
  have hKρ : K ⊆ ball 0 ρ := hK₁.trans hBρ
  have hKch : ∀ z ∈ K, charField e z ≠ 0 := fun z hz h => by
    have := (hzero z (hKρ hz)).1 h
    rw [this] at hz; exact hK₀ hz
  have hV : charField e z₀ = 0 := (hzero z₀ (hBρ (ball_subset_closedBall hz₀))).2 rfl
  have hKz : ∀ z ∈ K, z ≠ z₀ := fun z hz h => hK₀ (h ▸ hz)
  have hKD : K ⊆ closedBall (0 : ℂ) 1 \ {z₀} := fun z hz => ⟨hK₁ hz, hKz z hz⟩
  have hecont : Continuous e := hemb.1.continuous
  have heinjK : InjOn e K := hemb.2.2.2.1.mono hKρ
  -- the leaf exit map
  obtain ⟨E, hEc, hEs, hEid, hEleaf, hEtr⟩ := exists_leafExitMap e hemb.1 z₀ hz₀ hV hL hS
  have hEK : ContinuousOn E K := hEc.mono hKD
  -- points of the circle
  have hsph : ∀ z ∈ sphere (0 : ℂ) 1, ∃ t : ℝ, ccwLoop 1 t = z := by
    intro z hz
    refine ⟨Complex.arg z / (2 * π), ?_⟩
    have h := Complex.norm_mul_exp_arg_mul_I z
    rw [mem_sphere_zero_iff_norm.1 hz, Complex.ofReal_one, one_mul] at h
    conv_rhs => rw [← h]
    simp only [ccwLoop, Complex.ofReal_one, one_mul]
    congr 1; push_cast; field_simp
  -- data of each disk
  have hdisk : ∀ k, ContDiffOn ℝ ∞ (u k) (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, u k z ≠ 0) ∧
      JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1) (u k) ∧
      energy H (ball 0 1) (u k) ≤ diskArea e := by
    intro k
    obtain ⟨⟨-, hsm, hne, hhol, hE, c', hbd⟩, -⟩ := hu k
    simp only [Finset.coe_empty, diff_empty] at hsm hne hhol hE
    refine ⟨hsm, hne, hhol, ?_⟩
    have hdc : IsDiskCurve H J e z₀ (closedBall 0 1) ∅ (u k) := by
      refine ⟨by simp, by simpa using hsm, by simpa using hne, by simpa using hhol,
        by simpa using hE, c k, ⟨fun t => ⟨hK₁ ((hc k).1 t).1, ((hc k).1 t).2⟩, (hc k).2⟩⟩
    have := energy_le_diskArea H hH J hJ P e z₀ he ∅ (u k) hdc (by simp)
    simpa using this
  have hbK : ∀ k, ∀ z ∈ sphere (0 : ℂ) 1, u k z ∈ e '' K := by
    intro k z hz
    obtain ⟨t, rfl⟩ := hsph z hz
    exact ⟨c k t, ((hc k).1 t).1, ((hc k).1 t).2.symm⟩
  have hnc : ∀ k, ∃ z₁ ∈ ball (0 : ℂ) 1, ∃ z₂ ∈ ball (0 : ℂ) 1, u k z₁ ≠ u k z₂ := by
    intro k
    refine ⟨0, by simp, 1 / 2, by simp [mem_ball_zero_iff]; norm_num, fun h => ?_⟩
    have := (hu k).2.1 (by simp) (by simp [mem_closedBall_zero_iff]; norm_num) h
    norm_num at this
  -- the boundary curves are `C¹` and transverse
  have hcB : ∀ k, ContDiff ℝ 1 (c k) ∧ Function.Periodic (c k) 1 := by
    intro k
    obtain ⟨hd, hn0, hhol, -⟩ := hdisk k
    obtain ⟨C, hC1, hCp, -, -, -, huniq⟩ := exists_transverse_boundary_curve H hH J hJ e ρ hemb K
      hK hKρ (u k) hd hn0 hhol (hbK k) (hnc k)
    have : c k = C := huniq (c k) fun s => (hc k).1 s
    rw [this]; exact ⟨hC1, hCp⟩
  have hctr : ∀ k t, liouville (e (c k t)) (fderiv ℝ e (c k t) (deriv (c k) t)) ≠ 0 := by
    intro k t
    obtain ⟨hd, hn0, hhol, -⟩ := hdisk k
    obtain ⟨C, -, -, -, -, hpos, huniq⟩ := exists_transverse_boundary_curve H hH J hJ e ρ hemb K
      hK hKρ (u k) hd hn0 hhol (hbK k) (hnc k)
    have : c k = C := huniq (c k) fun s => (hc k).1 s
    rw [this]; exact (hpos t).ne'
  -- the loops on the circle
  set γ : ℕ → ℝ → ℂ := fun k t => E (c k t) with hγdef
  have hcK : ∀ k t, c k t ∈ K := fun k t => ((hc k).1 t).1
  have hγc : ∀ k, Continuous (γ k) := fun k =>
    hEc.comp_continuous (hcB k).1.continuous fun t => hKD (hcK k t)
  have hγ1 : ∀ k t, ‖γ k t‖ = 1 := fun k t =>
    mem_sphere_zero_iff_norm.1 (hEs _ (hK₁ (hcK k t)) (hKz _ (hcK k t)))
  have hγp : ∀ k, Function.Periodic (γ k) 1 := fun k t => by
    simp only [hγdef]; rw [(hcB k).2 t]
  have hγi : ∀ k, InjOn (γ k) (Ico 0 1) := fun k =>
    ((hEtr (c k) (hcB k).1 (fun t => hK₁ (hcK k t)) (fun t => hKz _ (hcK k t))
      (hctr k)).2) (hc k).2
  have hγq : ∀ k, ∀ s q, SameLeaf e (c k s) q → q ∈ sphere (0 : ℂ) 1 → γ k s = q := by
    intro k s q hs hq
    simp only [hγdef]
    rw [hEleaf _ q (hK₁ (hcK k s)) (hKz _ (hcK k s)) hs, hEid q hq]
  -- shifting the sequence
  have hεR' : ∀ᶠ k in atTop, max (D + 2) 1 ≤ ε k * R k := hεR.eventually_ge_atTop _
  have hε1 : ∀ᶠ k in atTop, ε k ≤ 1 := hε0.eventually (ge_mem_nhds one_pos)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hεR'.and hε1)
  have hRpos : ∀ k, N₀ ≤ k → 0 < R k := by
    intro k hk
    have h1 := le_trans (le_max_right _ _) (hN₀ k hk).1
    have h2 := hε k
    by_contra hc'
    push_neg at hc'
    have : ε k * R k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h2.le hc'
    linarith
  have hRge : ∀ k, N₀ ≤ k → ε k * R k ≤ R k := by
    intro k hk
    have := hRpos k hk
    nlinarith [(hN₀ k hk).2]
  have hD0 : 0 ≤ D := by
    have h1 := hD N₀
    have h2 := hRpos N₀ le_rfl
    have h3 := mem_closedBall_zero_iff.1 (hζ N₀)
    nlinarith
  -- rescaling
  have hres : ∀ j : ℕ, ∃ t : ℝ, ∃ v : ℂ → V 1, ContDiffOn ℝ ∞ v {z | 0 ≤ z.im} ∧
      (∀ z : ℂ, 0 ≤ z.im → v z ≠ 0) ∧
      JHolomorphic.IsJHolomorphicOn (Jtilde H J) {z | 0 < z.im} v ∧
      energy H {z | 0 < z.im} v ≤ energy H (ball 0 1) (u (j + N₀)) ∧
      (∀ x : ℝ, v x = u (j + N₀) (ccwLoop 1 (t + Real.arctan (x / (2 * R (j + N₀))) / π))) ∧
      (∀ z : ℂ, 0 < z.im → ‖z‖ ≤ ε (j + N₀) * R (j + N₀) - D → gradNorm H v z ≤ 2) ∧
      ∃ w : ℂ, 0 < w.im ∧ ‖w‖ ≤ 2 * (1 + D) ∧ 1 ≤ 8 * gradNorm H v w := by
    intro j
    have hk : N₀ ≤ j + N₀ := Nat.le_add_left _ _
    obtain ⟨hd, hn0, hhol, -⟩ := hdisk (j + N₀)
    refine exists_halfPlane_rescaling_of_boundary_scale H hH J hJ (u (j + N₀)) hd hn0 hhol
      (ζ (j + N₀)) (hζ _) (R (j + N₀)) (ε (j + N₀)) D hD0 ?_ (hD _) (hloc _) (p (j + N₀))
      (hp _).1 (hp _).2 (hpR _)
    linarith [le_trans (le_max_left _ _) (hN₀ _ hk).1, hRge _ hk]
  choose t v hvs hv0 hvhol hvE hvb hvgrad wp hwim hwn hwg using hres
  set ρk : ℕ → ℝ := fun j => ε (j + N₀) * R (j + N₀) - D with hρk
  have hρt : Tendsto ρk atTop atTop := by
    have h := tendsto_atTop_add_const_right _ (-D) (hεR.comp (tendsto_add_atTop_nat N₀))
    refine h.congr fun j => ?_
    simp only [hρk, Function.comp]; ring
  have hFin := diskArea_lt_top e (hemb.1.of_le (by exact_mod_cast le_top))
  -- the half-plane limit
  obtain ⟨φ, hφ, w, hws, hw0, hwhol, hwE, hwb, -, hwnc, -, hconvQ⟩ :=
    exists_halfPlane_limit_of_gradNorm_le H hH J hJ e ρ hemb K hK hKρ hKch v ρk hρt
      (fun j => (hvs j).mono fun z hz => hz.1) (fun j z hz _ => hv0 j z hz)
      (fun j z hz => hvhol j z hz.1)
      (fun j x _ => by rw [hvb j x]; exact ⟨_, ((hc _).1 _).1, ((hc _).1 _).2.symm⟩)
      (diskArea e).toReal
      (fun j => by
        rw [ENNReal.ofReal_toReal hFin.ne]
        exact ((iSup₂_mono fun _ _ => lintegral_mono_set fun z hz => hz.1).trans
          (hvE j)).trans (hdisk _).2.2.2)
      (fun j z hz hzr => hvgrad j z hz hzr.le) (2 * (1 + D)) wp (fun j => ⟨hwim j, hwn j⟩)
      (1 / 8) (by norm_num) (fun j => by linarith [hwg j])
  -- closing up the limit
  obtain ⟨V', hV's, hV'0, hV'hol, hV'b, hV'nc, hV'w⟩ :=
    exists_disk_of_halfPlane H hH J hJ e ρ hemb K hK hKρ hKch w hws hw0 hwhol
      (lt_of_le_of_lt hwE ENNReal.ofReal_lt_top) hwb hwnc
  obtain ⟨C₀, hC₀1, hC₀p, hC₀K, hC₀e, hC₀pos, -⟩ :=
    exists_transverse_boundary_curve H hH J hJ e ρ hemb K hK hKρ V' hV's hV'0 hV'hol hV'b hV'nc
  -- the limit loop
  set σ : ℝ → ℝ := fun x => 1 / 2 + Real.arctan x / π with hσ
  have hσc : Continuous σ := continuous_const.add (Real.continuous_arctan.div_const _)
  have hσm : StrictMono σ := fun x y h => by
    simp only [hσ]
    have := Real.arctan_strictMono h
    have := Real.pi_pos
    linarith [div_lt_div_of_pos_right ‹Real.arctan x < Real.arctan y› Real.pi_pos]
  set g : ℝ → ℂ := fun x => E (C₀ (σ x)) with hgdef
  have hC₀D : ∀ s, C₀ s ∈ closedBall (0 : ℂ) 1 \ {z₀} := fun s => hKD (hC₀K s)
  have hEC : Continuous fun s => E (C₀ s) := hEc.comp_continuous hC₀1.continuous hC₀D
  have hgc : Continuous g := hEC.comp hσc
  have hEC1 : ∀ s, ‖E (C₀ s)‖ = 1 := fun s =>
    mem_sphere_zero_iff_norm.1 (hEs _ (hC₀D s).1 (hC₀D s).2)
  have hEClo := (hEtr C₀ hC₀1 (fun s => (hC₀D s).1) (fun s => (hC₀D s).2)
    (fun s => (hC₀pos s).ne')).1
  have hgl : ∀ x, ∃ δ > 0, InjOn g (ball x δ) := by
    intro x
    obtain ⟨η, hη, hinj⟩ := hEClo (σ x)
    obtain ⟨δ, hδ, hδη⟩ := Metric.continuous_iff.1 hσc x η hη
    refine ⟨δ, hδ, fun y₁ hy₁ y₂ hy₂ h => hσm.injective ?_⟩
    exact hinj (hδη y₁ hy₁) (hδη y₂ hy₂) h
  -- surjectivity off one point
  have hsurj := exists_eq_of_locallyInjective_circleLoop (fun s => E (C₀ s)) hEC
    (fun s => by simp only; rw [hC₀p s]) hEC1 hEClo
  have hgs : ∀ y : ℂ, ‖y‖ = 1 → y ≠ E (C₀ 0) → ∃ x, g x = y := by
    intro y hy hy0
    obtain ⟨s, hs⟩ := hsurj y hy
    set s' := Int.fract s with hs'
    have hEs' : E (C₀ s') = y := by
      rw [hs', Int.fract, ← hs]
      have := hC₀p.sub_int_mul_eq (x := s) ⌊s⌋
      rw [mul_one] at this
      rw [this]
    have h0 : 0 ≤ s' := Int.fract_nonneg s
    have h1 : s' < 1 := Int.fract_lt_one s
    have hne : s' ≠ 0 := fun h => hy0 (by rw [← hEs', h])
    have hpos : 0 < s' := lt_of_le_of_ne h0 (Ne.symm hne)
    refine ⟨Real.tan (π * (s' - 1 / 2)), ?_⟩
    have hp := Real.pi_pos
    have harc : Real.arctan (Real.tan (π * (s' - 1 / 2))) = π * (s' - 1 / 2) :=
      Real.arctan_tan (by nlinarith) (by nlinarith)
    simp only [hgdef, hσ]
    rw [harc, show 1 / 2 + π * (s' - 1 / 2) / π = s' by field_simp; ring]
    exact hEs'
  -- the reparametrizations
  set τ : ℕ → ℝ → ℝ := fun i x =>
    t (φ i) + Real.arctan (x / (2 * R (φ i + N₀))) / π with hτdef
  have hτc : ∀ i, Continuous (τ i) := fun i =>
    continuous_const.add ((Real.continuous_arctan.comp (continuous_id.div_const _)).div_const _)
  have hRt : Tendsto (fun i => R (φ i + N₀)) atTop atTop := by
    have h1 : Tendsto (fun i => ε (φ i + N₀) * R (φ i + N₀)) atTop atTop :=
      hεR.comp ((tendsto_add_atTop_nat N₀).comp hφ.tendsto_atTop)
    exact tendsto_atTop_mono (fun i => hRge _ (Nat.le_add_left _ _)) h1
  have hτ : ∀ L δ : ℝ, 0 < δ → ∀ᶠ i in atTop, ∀ x ∈ Icc (-L) L, |τ i x - τ i 0| < δ := by
    intro L δ hδ
    obtain ⟨η, hη, hηa⟩ := Metric.continuous_iff.1 Real.continuous_arctan 0 (δ * π)
      (mul_pos hδ Real.pi_pos)
    have hev := hRt.eventually_gt_atTop ((|L| + 1) / η)
    filter_upwards [hev, hRt.eventually_gt_atTop 0] with i hi hi0 x hx
    simp only [hτdef, zero_div, Real.arctan_zero, add_zero, add_sub_cancel_left]
    have hxL : |x| ≤ |L| := by
      rw [abs_le]; constructor <;> linarith [hx.1, hx.2, le_abs_self L, neg_abs_le L]
    have hsmall : dist (x / (2 * R (φ i + N₀))) 0 < η := by
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * R (φ i + N₀)),
        div_lt_iff₀ (by linarith)]
      have : (|L| + 1) < η * R (φ i + N₀) := by
        rw [div_lt_iff₀ hη] at hi; linarith
      nlinarith
    have h := hηa _ hsmall
    rw [Real.dist_eq, Real.arctan_zero, sub_zero] at h
    rw [abs_div, abs_of_pos Real.pi_pos, div_lt_iff₀ Real.pi_pos]
    exact h
  -- convergence of the reparametrized loops
  have hconv : ∀ L : ℝ, TendstoUniformlyOn (fun i x => γ (φ i + N₀) (τ i x)) g atTop
      (Icc (-L) L) := by
    intro L
    have hQ : IsCompact ((fun x : ℝ => (x : ℂ)) '' Icc (-L) L) :=
      isCompact_Icc.image Complex.continuous_ofReal
    have hQH : (fun x : ℝ => (x : ℂ)) '' Icc (-L) L ⊆ {z : ℂ | 0 ≤ z.im} := by
      rintro _ ⟨x, -, rfl⟩; simp
    have h1 := (hconvQ _ hQH hQ).comp (fun x : ℝ => (x : ℂ))
    have h2 : TendstoUniformlyOn (fun i (x : ℝ) => v (φ i) (x : ℂ)) (fun x : ℝ => w x) atTop
        (Icc (-L) L) :=
      h1.mono fun x hx => ⟨x, hx, rfl⟩
    have h3 : TendstoUniformlyOn (fun i x => e (c (φ i + N₀) (τ i x)))
        (fun x => e (C₀ (σ x))) atTop (Icc (-L) L) := by
      refine (h2.congr (Eventually.of_forall fun i x _ => ?_)).congr_right fun x _ => ?_
      · simp only
        rw [hvb (φ i) x, ((hc _).1 _).2]
      · simp only
        rw [hV'w x, hC₀e]
    exact tendstoUniformlyOn_comp_of_injOn hK hecont.continuousOn heinjK hEK
      (fun i x _ => hcK _ _) (fun x _ => hC₀K _) h3
  exact false_of_circleLoops_concentrate (fun i => γ (φ i + N₀)) (fun i => hγc _)
    (fun i => hγ1 _) (fun i => hγp _) (fun i => hγi _) q₁ q₂ q₃ h₁₂ h₂₃ h₁₃
    (fun i => hγq _ 0 q₁ (hc₁ _) hq₁) (fun i => hγq _ (1 / 4) q₂ (hc₂ _) hq₂)
    (fun i => hγq _ (1 / 2) q₃ (hc₃ _) hq₃) τ hτc hτ g hgc (fun x => hEC1 _) hgl
    (E (C₀ 0)) hgs hconv

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (e : ℂ → V 1) (z₀ : ℂ) (he : IsSpecialSpanningDisk H P e z₀)
    (K : Set ℂ) (hK : IsCompact K) (hK₁ : K ⊆ closedBall 0 1) (hK₀ : z₀ ∉ K)
    (q₁ q₂ q₃ : ℂ) (hq₁ : q₁ ∈ sphere (0 : ℂ) 1) (hq₂ : q₂ ∈ sphere (0 : ℂ) 1)
    (hq₃ : q₃ ∈ sphere (0 : ℂ) 1) (h₁₂ : q₁ ≠ q₂) (h₂₃ : q₂ ≠ q₃) (h₁₃ : q₁ ≠ q₃)
    (u : ℕ → ℂ → V 1) (c : ℕ → ℝ → ℂ) (hu : ∀ k, IsEmbeddedHoloDisk H J e z₀ K (u k))
    (hc : ∀ k, HasDiskBoundary e z₀ K (u k) (c k)) (hc₁ : ∀ k, SameLeaf e (c k 0) q₁)
    (hc₂ : ∀ k, SameLeaf e (c k (1 / 4)) q₂) (hc₃ : ∀ k, SameLeaf e (c k (1 / 2)) q₃)
    (ζ : ℕ → ℂ) (hζ : ∀ k, ζ k ∈ closedBall (0 : ℂ) 1) (R ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
    (hε0 : Tendsto ε atTop (𝓝 0)) (hεR : Tendsto (fun k => ε k * R k) atTop atTop)
    (hloc : ∀ k, ∀ y ∈ ball (0 : ℂ) 1, ‖y - ζ k‖ ≤ ε k → gradNorm H (u k) y ≤ 2 * R k)
    (p : ℕ → ℂ) (hp : ∀ k, p k ∈ ball (0 : ℂ) 1 ∧ ‖p k - ζ k‖ * R k ≤ 1)
    (hpR : ∀ k, R k ≤ 2 * gradNorm H (u k) (p k))
    (D : ℝ) (hD : ∀ k, (1 - ‖ζ k‖) * R k ≤ D) : False :=
  false_of_blowup_at_boundary_scale_aux H hH J hJ P e z₀ he K hK hK₁ hK₀ q₁ q₂ q₃ hq₁ hq₂ hq₃ h₁₂ h₂₃ h₁₃ u c hu hc hc₁ hc₂ hc₃ ζ hζ R ε hε hε0 hεR hloc p hp hpR D hD

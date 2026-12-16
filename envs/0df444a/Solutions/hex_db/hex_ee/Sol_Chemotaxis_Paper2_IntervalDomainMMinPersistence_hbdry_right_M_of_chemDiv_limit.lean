-- Prove2me | solution 1 for Chemotaxis.Paper2.IntervalDomainMMinPersistence.hbdry_right_M_of_chemDiv_limit
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:24:47.498583+00:00
-- url     : https://prove2.me/submissions/32fe4c8a-1a10-4ef8-9780-6433e20f36cc

import Definitions.hex_14.hex_c7.Def_Chemotaxis_Paper2_IntervalDomainMChemDivBoundaryLimit
import Definitions.hex_b1.hex_e2.Def_Chemotaxis_Paper2_IntervalDomainMChemDivCritical
import Mathlib

set_option maxSynthPendingDepth 3

section
open Set Filter Topology
noncomputable section
namespace Chemotaxis.MinPersistenceAtoms
/-- **Boundary (right) second-derivative test.** -/
theorem boundary_min_deriv2_llimit_nonneg
    {w : ℝ → ℝ} {η V : ℝ} (hη : 0 < η)
    (hwcont : ContinuousWithinAt w (Set.Iic 1) 1)
    (hmin : ∀ x ∈ Set.Ioo (1 - η) 1, w 1 ≤ w x)
    (hd1 : ∀ x ∈ Set.Ioo (1 - η) 1, HasDerivAt w (deriv w x) x)
    (hd2 : ∀ x ∈ Set.Ioo (1 - η) 1, HasDerivAt (deriv w) (deriv (deriv w) x) x)
    (hw'lim : Tendsto (deriv w) (nhdsWithin 1 (Set.Iio 1)) (nhds 0))
    (hw''lim : Tendsto (deriv (deriv w)) (nhdsWithin 1 (Set.Iio 1)) (nhds V)) :
    0 ≤ V := by
  by_contra hV
  push Not at hV
  have hVhalf : V / 2 < 0 := by linarith
  have hev : ∀ᶠ x in nhdsWithin 1 (Set.Iio 1), deriv (deriv w) x < V / 2 :=
    hw''lim.eventually_lt_const (by linarith)
  obtain ⟨δ, hδ_mem, hδ_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (Filter.inter_mem hev (Ioo_mem_nhdsLT (by linarith : 1 - η < 1)))
  have hδ_lt : δ < 1 := hδ_mem
  have hw''neg : ∀ x ∈ Set.Ioo δ 1, deriv (deriv w) x < 0 := fun x hx =>
    lt_trans (hδ_sub hx).1 hVhalf
  have hsubη : Set.Ioo δ 1 ⊆ Set.Ioo (1 - η) 1 := fun x hx => (hδ_sub hx).2
  -- `w'` antitone on `(δ,1)`.
  have hw'_anti : AntitoneOn (deriv w) (Set.Ioo δ 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo _ _) ?_ ?_ ?_
    · exact fun x hx => ((hd2 x (hsubη hx)).continuousAt).continuousWithinAt
    · intro x hx; rw [interior_Ioo] at hx
      exact (hd2 x (hsubη hx)).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Ioo] at hx
      rw [(hd2 x (hsubη hx)).deriv]; exact (hw''neg x hx).le
  -- `w' ≥ 0` on `(δ,1)` (antitone with left-limit `0` at the right end).
  have hw'_nonneg : ∀ x ∈ Set.Ioo δ 1, 0 ≤ deriv w x := by
    intro x hx
    refine le_of_tendsto hw'lim ?_
    filter_upwards [Ioo_mem_nhdsLT hx.2] with y hy
    exact hw'_anti hx ⟨lt_trans hx.1 hy.1, hy.2⟩ (le_of_lt hy.1)
  -- `w` monotone on `(δ,1)`.
  have hw_mono : MonotoneOn w (Set.Ioo δ 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _) ?_ ?_ ?_
    · exact fun x hx => ((hd1 x (hsubη hx)).continuousAt).continuousWithinAt
    · intro x hx; rw [interior_Ioo] at hx
      exact (hd1 x (hsubη hx)).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Ioo] at hx; exact hw'_nonneg x hx
  -- `w(x) ≤ w(1)` (monotone with left-limit `w(1)`); with `hmin`, `w(x)=w(1)`.
  have hw_le : ∀ x ∈ Set.Ioo δ 1, w x ≤ w 1 := by
    intro x hx
    have hcont1 : Tendsto w (nhdsWithin 1 (Set.Iio 1)) (nhds (w 1)) :=
      hwcont.mono_left (nhdsWithin_mono 1 Set.Iio_subset_Iic_self)
    refine ge_of_tendsto hcont1 ?_
    filter_upwards [Ioo_mem_nhdsLT hx.2] with y hy
    exact hw_mono hx ⟨lt_trans hx.1 hy.1, hy.2⟩ (le_of_lt hy.1)
  have hw_const : ∀ x ∈ Set.Ioo δ 1, w x = w 1 := fun x hx =>
    le_antisymm (hw_le x hx) (hmin x (hsubη hx))
  -- `w ≡ w 1` on the open `(δ,1)` ⇒ `w'' = 0` there ⇒ contradiction.
  set x₀ : ℝ := (δ + 1) / 2 with hx₀_def
  have hx₀_mem : x₀ ∈ Set.Ioo δ 1 := ⟨by simp only [hx₀_def]; linarith,
    by simp only [hx₀_def]; linarith⟩
  have hderiv0 : deriv w =ᶠ[nhds x₀] (fun _ => (0:ℝ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx₀_mem] with y hy
    have : w =ᶠ[nhds y] (fun _ => w 1) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hy)
        (fun z hz => hw_const z hz)
    rw [this.deriv_eq]; exact deriv_const y (w 1)
  have hd2_zero : deriv (deriv w) x₀ = 0 := by
    rw [hderiv0.deriv_eq]; exact deriv_const x₀ 0
  exact absurd hd2_zero (ne_of_lt (hw''neg x₀ hx₀_mem))
end Chemotaxis.MinPersistenceAtoms
end
end

open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain Chemotaxis.Paper2 Set Filter Topology
open Chemotaxis
open Chemotaxis.Paper2.IntervalDomainMMinPersistence

theorem solution
    {p : CM2Params} {T s M gchem : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hm : 1 ≤ p.m)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hs0 : 0 < s) (hsT : s < T) (hM : 0 ≤ M)
    (hu_le : ∀ x : intervalDomainPoint, u s x ≤ M)
    (hargmin : intervalDomainLift (u s) 1 =
      sInf (intervalDomainLift (u s) '' Set.Icc (0 : ℝ) 1))
    (hchem_lim : Tendsto (boundaryChemDivMReal p (u s) (v s))
      (nhdsWithin 1 (Set.Ioo (0 : ℝ) 1))
      (nhds (intervalDomainLift (u s) 1 * gchem)))
    (hgchem : |gchem| ≤ M ^ (p.m - 1) *
      Chemotaxis.MinPersistenceAtoms.fluxCoeffConst p.β (p.ν * M ^ p.γ)) :
    generalMMinGrowthRate p M *
        sInf (intervalDomainLift (u s) '' Set.Icc (0 : ℝ) 1) ≤
      deriv (fun r => intervalDomainLift (u r) 1) s := by
  have _ := hm
  have _ := hM
  have htmem : s ∈ Set.Ioo (0 : ℝ) T := ⟨hs0, hsT⟩
  obtain ⟨_, _, _, h6, h7, h8, _⟩ := hsol.regularity
  have hu_c2 : ContDiffOn ℝ 2 (intervalDomainLift (u s))
      (Set.Icc (0 : ℝ) 1) := (h7 s htmem).1.1
  have hu_c2_Ioo := hu_c2.mono Set.Ioo_subset_Icc_self
  have hliftcont := hu_c2.continuousOn
  have hNeu1 : Tendsto (deriv (intervalDomainLift (u s)))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := (h6 s htmem).1.2
  have h1Icc : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h01 : (0 : ℝ) < 1 := by norm_num
  let Gt : ℝ → ℝ := fun x =>
    deriv (fun r => intervalDomainLift (u r) x) s
  let R : ℝ → ℝ := fun x => intervalDomainLift (u s) x *
    (p.a - p.b * intervalDomainLift (u s) x ^ p.α)
  let CD : ℝ → ℝ := boundaryChemDivMReal p (u s) (v s)
  let minv : ℝ := intervalDomainLift (u s) 1
  have hfilter : nhdsWithin (1 : ℝ) (Set.Ioo 0 1) =
      nhdsWithin 1 (Set.Iio 1) :=
    nhdsWithin_Ioo_eq_nhdsLT h01
  have hCD_lim : Tendsto CD (nhdsWithin 1 (Set.Iio 1))
      (nhds (minv * gchem)) := by
    rw [← hfilter]
    simpa [CD, minv] using hchem_lim
  have hGt_cont : Tendsto Gt (nhdsWithin 1 (Set.Iio 1)) (nhds (Gt 1)) := by
    have hmaps : Set.MapsTo (fun w => (s, w)) (Set.Icc (0 : ℝ) 1)
        (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) :=
      fun w hw => ⟨htmem, hw⟩
    have hcomp : ContinuousOn Gt (Set.Icc (0 : ℝ) 1) :=
      h8.1.comp (Continuous.continuousOn
        (by fun_prop : Continuous fun w : ℝ => (s, w))) hmaps
    rw [← hfilter]
    exact (hcomp 1 h1Icc).mono_left
      (nhdsWithin_mono 1 Set.Ioo_subset_Icc_self)
  have hR_cont : Tendsto R (nhdsWithin 1 (Set.Iio 1)) (nhds (R 1)) := by
    have hRcontOn : ContinuousOn R (Set.Icc (0 : ℝ) 1) :=
      hliftcont.mul (continuousOn_const.sub (continuousOn_const.mul
        (hliftcont.rpow_const (fun _ _ => Or.inr p.hα.le))))
    rw [← hfilter]
    exact (hRcontOn 1 h1Icc).mono_left
      (nhdsWithin_mono 1 Set.Ioo_subset_Icc_self)
  have hpde_eq : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      deriv (deriv (intervalDomainLift (u s))) x =
        Gt x + p.χ₀ * CD x - R x := by
    intro x hx
    have hmem : (⟨x, Set.Ioo_subset_Icc_self hx⟩ : intervalDomainPoint)
        ∈ intervalDomainM.inside := by
      change x ∈ Set.Ioo (0 : ℝ) 1
      exact hx
    have hpu := hsol.pde_u htmem.1 htmem.2 hmem
    have etd : intervalDomainM.timeDeriv u s
        (⟨x, Set.Ioo_subset_Icc_self hx⟩ : intervalDomainPoint) = Gt x := by
      change deriv (fun r =>
        u r (⟨x, Set.Ioo_subset_Icc_self hx⟩ : intervalDomainPoint)) s = Gt x
      simp only [Gt]
      congr 1
      funext r
      rw [intervalDomainLift, dif_pos (Set.Ioo_subset_Icc_self hx)]
    have elap : intervalDomainM.laplacian (u s)
        (⟨x, Set.Ioo_subset_Icc_self hx⟩ : intervalDomainPoint) =
        deriv (deriv (intervalDomainLift (u s))) x := rfl
    have ecd : intervalDomainM.chemotaxisDiv p (u s) (v s)
        (⟨x, Set.Ioo_subset_Icc_self hx⟩ : intervalDomainPoint) = CD x := by
      change intervalDomainChemotaxisDivM p (u s) (v s)
          (⟨x, Set.Ioo_subset_Icc_self hx⟩ : intervalDomainPoint) = CD x
      simp [CD, boundaryChemDivMReal, Set.Ioo_subset_Icc_self hx]
    have eu : u s (⟨x, Set.Ioo_subset_Icc_self hx⟩ : intervalDomainPoint) =
        intervalDomainLift (u s) x := by
      rw [intervalDomainLift, dif_pos (Set.Ioo_subset_Icc_self hx)]
    rw [etd, elap, ecd, eu] at hpu
    simp only [R]
    linarith [hpu]
  let Vlim : ℝ := Gt 1 + p.χ₀ * (minv * gchem) - R 1
  have hCD_term : Tendsto (fun x => p.χ₀ * CD x)
      (nhdsWithin 1 (Set.Iio 1))
      (nhds (p.χ₀ * (minv * gchem))) := hCD_lim.const_mul p.χ₀
  have hderiv2_lim : Tendsto (deriv (deriv (intervalDomainLift (u s))))
      (nhdsWithin 1 (Set.Iio 1)) (nhds Vlim) := by
    refine ((hGt_cont.add hCD_term).sub hR_cont).congr' ?_
    rw [← hfilter]
    filter_upwards [self_mem_nhdsWithin] with x hx using (hpde_eq x hx).symm
  have hd1 : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (intervalDomainLift (u s))
        (deriv (intervalDomainLift (u s)) x) x :=
    fun x hx => (Chemotaxis.MinPersistenceAtoms.contDiffOn_two_hasDerivAt_pair
      isOpen_Ioo hu_c2_Ioo hx).1
  have hd2 : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (deriv (intervalDomainLift (u s)))
        (deriv (deriv (intervalDomainLift (u s))) x) x :=
    fun x hx => (Chemotaxis.MinPersistenceAtoms.contDiffOn_two_hasDerivAt_pair
      isOpen_Ioo hu_c2_Ioo hx).2
  have hwcont : ContinuousWithinAt (intervalDomainLift (u s))
      (Set.Iic 1) 1 := by
    refine (hliftcont 1 h1Icc).mono_of_mem_nhdsWithin ?_
    have hIcc_eq : Set.Icc (0 : ℝ) 1 = Set.Ici (0 : ℝ) ∩ Set.Iic 1 := by
      ext z
      simp [Set.mem_Icc, Set.mem_Ici, Set.mem_Iic]
    rw [hIcc_eq]
    exact Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds h01))
      self_mem_nhdsWithin
  have hbdd : BddBelow
      (intervalDomainLift (u s) '' Set.Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image_of_continuousOn hliftcont).bddBelow
  have hmin : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      intervalDomainLift (u s) 1 ≤ intervalDomainLift (u s) x := by
    intro x hx
    rw [hargmin]
    exact csInf_le hbdd (Set.mem_image_of_mem _ (Set.Ioo_subset_Icc_self hx))
  have hVlim : 0 ≤ Vlim :=
    Chemotaxis.MinPersistenceAtoms.boundary_min_deriv2_llimit_nonneg
      (η := 1) h01 hwcont
      (fun x hx => hmin x (by simpa using hx))
      (fun x hx => hd1 x (by simpa using hx))
      (fun x hx => hd2 x (by simpa using hx))
      hNeu1 hderiv2_lim
  have hminv : minv =
      sInf (intervalDomainLift (u s) '' Set.Icc (0 : ℝ) 1) := by
    exact hargmin
  have hminv_nonneg : 0 ≤ minv := by
    dsimp [minv]
    simpa [intervalDomainLift] using
      (hsol.u_pos_prime (x := (⟨1, h1Icc⟩ : intervalDomainPoint)) hs0 hsT).le
  have hminv_le : minv ≤ M := by
    dsimp [minv]
    simpa [intervalDomainLift] using
      hu_le (⟨1, h1Icc⟩ : intervalDomainPoint)
  have hpow_le : minv ^ p.α ≤ M ^ p.α :=
    Real.rpow_le_rpow hminv_nonneg hminv_le p.hα.le
  have hR1 : R 1 = minv * (p.a - p.b * minv ^ p.α) := rfl
  have hGt1 : deriv (fun r => intervalDomainLift (u r) 1) s = Gt 1 := rfl
  rw [hGt1, ← hminv]
  have hGt_ge : R 1 - p.χ₀ * (minv * gchem) ≤ Gt 1 := by
    dsimp [Vlim] at hVlim
    linarith
  have hR_lb : (p.a - p.b * M ^ p.α) * minv ≤ R 1 := by
    rw [hR1]
    have h1 : 0 ≤ p.b * (minv * M ^ p.α - minv * minv ^ p.α) :=
      mul_nonneg p.hb (sub_nonneg.mpr
        (mul_le_mul_of_nonneg_left hpow_le hminv_nonneg))
    nlinarith
  let Kchem := M ^ (p.m - 1) *
    Chemotaxis.MinPersistenceAtoms.fluxCoeffConst p.β (p.ν * M ^ p.γ)
  have hchem_lb : -(|p.χ₀| * Kchem) * minv ≤
      -p.χ₀ * (minv * gchem) := by
    have habs : |-p.χ₀ * (minv * gchem)| ≤ |p.χ₀| * Kchem * minv := by
      rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg hminv_nonneg]
      dsimp [Kchem]
      nlinarith [mul_nonneg (abs_nonneg p.χ₀) hminv_nonneg,
        mul_nonneg (abs_nonneg p.χ₀) (abs_nonneg gchem)]
    nlinarith [(abs_le.mp habs).1]
  have hkey : (p.a - (|p.χ₀| * Kchem + p.b * M ^ p.α)) * minv ≤
      R 1 - p.χ₀ * (minv * gchem) := by
    nlinarith [hR_lb, hchem_lb]
  simpa [generalMMinGrowthRate, generalMMinSlopeConst, Kchem] using
    (show (p.a - (|p.χ₀| * Kchem + p.b * M ^ p.α)) * minv ≤ Gt 1 by
      linarith [hkey, hGt_ge])

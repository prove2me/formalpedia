-- Prove2me | solution 1 for SheetDecomposition.ChartAlg.not_eventually_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:33:29.700398+00:00
-- url     : https://prove2.me/submissions/a2842320-9044-4d0a-8734-8193c8621c97

import Mathlib
import Definitions.hex_a8.hex_f5.Def_Development_WeilBound_CoreStatements_VolumeEquality_ChartMeetsAlg
import Theorems.hex_d2.hex_4c.Thm_SheetDecomposition_ChartAlg_exists_coords
import Theorems.hex_2b.hex_fd.Thm_SheetDecomposition_ChartAlg_eq_zero_of_eventually

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition SheetDecomposition.ChartAlg
open MvPolynomial Filter Topology
namespace SheetDecomposition.ChartAlg
theorem _root_.solution {σ : Type} [Fintype σ] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (P : Ideal (MvPolynomial σ ℤ)) [P.IsPrime]
    (hP : Algebra.trdeg ℤ (MvPolynomial σ ℤ ⧸ P) ≤ (Module.finrank ℂ E : Cardinal))
    (Γ : E → σ → ℂ) (w₀ : E) (L : E →L[ℂ] (σ → ℂ)) (hΓ : HasStrictFDerivAt Γ L w₀) (hL : Function.Injective L)
    (hv : ∀ f ∈ P, ∀ᶠ w in 𝓝 w₀, aeval (Γ w) f = 0) (g : MvPolynomial σ ℤ) (hg : g ∉ P) :
    ¬ ∀ᶠ w in 𝓝 w₀, aeval (Γ w) g = 0 := by
  classical
  intro hg0
  obtain ⟨κ, _, a, hcard, hsurj⟩ := exists_coords L.toLinearMap hL
  let Pa : (σ → ℂ) →L[ℂ] (κ → ℂ) := ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (a k)
  have hφ : HasStrictFDerivAt (fun w => fun k => Γ w (a k)) (Pa.comp L) w₀ :=
    Pa.hasStrictFDerivAt.comp w₀ hΓ
  have hrange : (Pa.comp L).range = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hmap := hφ.map_nhds_eq_of_surj hrange
  have htr : ∀ q : MvPolynomial κ ℤ, (∀ᶠ w in 𝓝 w₀, aeval (Γ w) (rename a q) = 0) → q = 0 := by
    intro q hq
    refine eq_zero_of_eventually q (fun k => Γ w₀ (a k)) ?_
    rw [← hmap, Filter.eventually_map]
    exact hq.mono fun w hw => by rw [aeval_rename] at hw; exact hw
  let x : κ → MvPolynomial σ ℤ ⧸ P := fun k => Ideal.Quotient.mk P (X (a k))
  have hx : ∀ q : MvPolynomial κ ℤ, aeval x q = Ideal.Quotient.mk P (rename a q) := by
    intro q
    have hh : (aeval x : MvPolynomial κ ℤ →ₐ[ℤ] MvPolynomial σ ℤ ⧸ P) =
        (Ideal.Quotient.mkₐ ℤ P).comp (rename a) := by
      ext k
      simp [x]
    rw [hh]
    rfl
  have hind : AlgebraicIndependent ℤ x := by
    rw [algebraicIndependent_iff_injective_aeval]
    refine (injective_iff_map_eq_zero _).2 fun q hq => htr q ?_
    rw [hx, Ideal.Quotient.eq_zero_iff_mem] at hq
    exact hv _ hq
  have hgbar : Ideal.Quotient.mk P g ≠ 0 := by
    rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  have htrans : Transcendental (Algebra.adjoin ℤ (Set.range x)) (Ideal.Quotient.mk P g) := by
    intro halg
    obtain ⟨r, hr0, t, ht⟩ := halg.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hgbar)
    have ht' : (r : MvPolynomial σ ℤ ⧸ P) = Ideal.Quotient.mk P g * t := ht
    have hr : (r : MvPolynomial σ ℤ ⧸ P) ∈ (aeval (R := ℤ) x).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact r.2
    obtain ⟨q, hq⟩ := hr
    have hq' : aeval x q = (r : MvPolynomial σ ℤ ⧸ P) := hq
    obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective t
    have hmem : rename a q - g * h ∈ P := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, ← hx, hq', ht', sub_self]
    have hq0 : q = 0 := htr q (((hv _ hmem).and hg0).mono fun w hw => by
      have h1 := hw.1
      rw [map_sub, map_mul, hw.2, zero_mul, sub_zero] at h1
      exact h1)
    apply hr0
    rw [hq0, map_zero] at hq'
    exact Subtype.ext (by simpa using hq'.symm)
  have hc := ((hind.option_iff_transcendental _).2 htrans).cardinalMk_le_trdeg
  rw [Cardinal.mk_option, Cardinal.mk_fintype, hcard] at hc
  have hlt := hc.trans hP
  exact absurd hlt (by norm_cast; omega)
end SheetDecomposition.ChartAlg

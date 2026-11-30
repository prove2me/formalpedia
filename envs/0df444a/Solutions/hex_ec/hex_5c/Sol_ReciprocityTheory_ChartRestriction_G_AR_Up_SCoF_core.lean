-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.SCoF.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:23:08.647633+00:00
-- url     : https://prove2.me/submissions/a2f5903d-215c-4781-a26a-05007df7c786

import Definitions.hex_a1.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SCoordStatementPfD
import Definitions.hex_b2.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SCoordStatementPfE
import Definitions.hex_02.hex_b8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SCoordStatementPfF
import Definitions.hex_12.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SCoordStatementPfG
import Theorems.hex_83.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_SCoF_part1
import Theorems.hex_5e.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_SCoG_finale
import Theorems.hex_94.hex_15.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_SCoG_target


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.SCoF
open MvPolynomial Filter Topology
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.SCoF
theorem _root_.solution {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω]
    {Fr : Type} [NormedAddCommGroup Fr] [NormedSpace ℂ Fr] {n N D : ℕ} (hD : n = D) (sg : K →+* ℂ)
    {dom Gen : Set Fr} (hdom : IsOpen dom) (hGs : Gen ⊆ dom) (hGd : dom ⊆ closure Gen)
    (pt : Fr → Ω →+* ℂ) (hpt : ∀ y ∈ Gen, (pt y).comp (algebraMap K Ω) = sg)
    (htr : Algebra.trdeg K Ω = D)
    (W : Fin (N + 1) → Fr → ℂ) (hW : ∀ j, DifferentiableOn ℂ (W j) dom)
    (u : Fin (N + 1) → Ω) (j0 : Fin (N + 1)) (hWu : ∀ y ∈ Gen, ∀ j, W j y = pt y (u j) * W j0 y)
    (c : EuclideanSpace ℂ (Fin n) → Fr) (hc : Differentiable ℂ c) {x : Fr} (hc0 : c 0 = x)
    (hx : x ∈ Gen) (hx0 : W j0 x ≠ 0) (jj : Fin n → Fin (N + 1))
    (hJ : (fderiv ℂ (fun z : EuclideanSpace ℂ (Fin n) => (WithLp.toLp 2 fun k =>
      W (jj k) (c z) / W j0 (c z) : EuclideanSpace ℂ (Fin n))) 0).det ≠ 0)
    (t : Fin (D + 1) × Fin (N + 1) → ℂ)
    (ht : ∀ Q : MvPolynomial (Fin (D + 1) × Fin (N + 1)) K, Q ≠ 0 → eval₂ sg t Q ≠ 0)
    (hs : ∀ i : Fin n, ∑ j, t ((Fin.cast hD i).succ, j) * W j x = 0)
    (hw : ∑ j, t (0, j) * W j x ≠ 0) :
    (fderiv ℂ (fun z : EuclideanSpace ℂ (Fin n) => (WithLp.toLp 2 fun i =>
      (∑ j, t ((Fin.cast hD i).succ, j) * W j (c z)) / (∑ j, t (0, j) * W j (c z)) :
        EuclideanSpace ℂ (Fin n))) 0).det ≠ 0 := by
  subst hD
  obtain ⟨Dv, hDv, M, w, hM, key, hrow⟩ :=
    part1 rfl sg hdom hGs hGd pt hpt htr W hW u j0 hWu c hc hc0 hx hx0 jj hJ t ht hs
  simp only [Fin.cast_eq_self] at hrow hs ⊢
  have hxd : c 0 ∈ dom := by rw [hc0]; exact hGs hx
  have hcx : ContinuousAt (fun z => W j0 (c z)) 0 :=
    ((hW j0).differentiableAt (hdom.mem_nhds hxd)).continuousAt.comp (hc 0).continuousAt
  have hx0' : W j0 (c 0) ≠ 0 := by rw [hc0]; exact hx0
  have hev : ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℂ (Fin n)), W j0 (c z) ≠ 0 := hcx.eventually_ne hx0'
  have hw' : ∑ j, t (0, j) * W j (c 0) ≠ 0 := by rw [hc0]; exact hw
  have hT := SCoG.target W c j0 hev Dv hDv t hx0' (by rw [hc0]; exact hs) hw'
  rw [hT.fderiv]
  exact SCoG.finale Dv t M w hM key hrow _ (div_ne_zero hw' hx0')
end ReciprocityTheory.ChartRestriction.G.AR.Up.SCoF

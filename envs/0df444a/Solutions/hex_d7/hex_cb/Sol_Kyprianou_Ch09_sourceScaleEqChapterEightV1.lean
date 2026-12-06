-- Prove2me | solution 1 for Kyprianou.Ch09.sourceScaleEqChapterEightV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T18:38:43.539569+00:00
-- url     : https://prove2.me/submissions/e2948d6d-931b-4a31-9258-7009a14484c8

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_fd.hex_bf.Thm_AvramDividend_Classical_continuousOn_Ioi_eq_of_laplace_eq
import Mathlib.Topology.Order.DenselyOrdered

open MeasureTheory Filter Set Topology
open scoped NNReal Topology
set_option autoImplicit false

theorem solution (ψ : ℝ → ℝ) (q : ℝ) (W V : ℝ → ℝ)
    (hW : Kyprianou.Ch09.B1.IsScale ψ q W)
    (hV : Kyprianou.Ch08.IsQScale ψ q V)
    (hDom : Kyprianou.Ch08.IsScaleTransformDomainBridge ψ q) :
    W = V := by
  let b := max 0 (Kyprianou.Ch08.Phi ψ q)
  have hP : ∀ x : ℝ, 0 < x → W x = V x := by
    apply AvramDividend.Classical.continuousOn_Ioi_eq_of_laplace_eq W V b
      (hW.2.2.1.mono Ioi_subset_Ici_self) (hV.2.2.2.1.mono Ioi_subset_Ici_self)
      (fun x hx => hW.2.1 x hx.le) (fun x _ => hV.2.2.1 x)
    intro θ hθ
    have h0 : 0 ≤ θ := ((le_max_left _ _).trans_lt hθ).le
    have hφ : Kyprianou.Ch08.Phi ψ q < θ := (le_max_right _ _).trans_lt hθ
    obtain ⟨hWi,hWl⟩ := hW.2.2.2 θ h0 (sub_pos.mpr ((hDom.2 θ h0).mp hφ))
    obtain ⟨hVi,hVl⟩ := hV.2.2.2.2.2 θ h0 hφ
    refine ⟨?_,hVi,?_⟩
    · simpa only [IntegrableOn,restrict_Ioi_eq_restrict_Ici] using hWi
    · rw [restrict_Ioi_eq_restrict_Ici,hWl,← restrict_Ioi_eq_restrict_Ici,hVl]
  funext x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [hW.1 _ hx,hV.2.1 _ hx]
  · have hWc : Tendsto W (𝓝[>] (0 : ℝ)) (𝓝 (W 0)) :=
      ((hW.2.2.1 0 (Set.mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self).tendsto
    have hVc : Tendsto V (𝓝[>] (0 : ℝ)) (𝓝 (V 0)) :=
      ((hV.2.2.2.1 0 (Set.mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self).tendsto
    have he : W =ᶠ[𝓝[>] (0 : ℝ)] V := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact hP y hy
    exact tendsto_nhds_unique (hWc.congr' he) hVc
  · exact hP x hx

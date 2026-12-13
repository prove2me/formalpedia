-- Prove2me | solution 1 for RefractedLevy2010.Bridges.scalePairRootDomains
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T10:28:48.616357+00:00
-- url     : https://prove2.me/submissions/09b3e3bf-f0d6-4f01-8a69-0fbcde7b2ce6

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_1f.hex_a2.Thm_AvramDividend_Classical_levy_laplace_exponent_continuousOn_nonnegative
import Theorems.hex_3e.hex_c0.Thm_AvramDividend_Classical_levy_laplace_exponent_convexOn_nonnegative
import Theorems.hex_a5.hex_ad.Thm_Kyprianou_Ch08_StageB_source_result81_convex_root_bridge
import Theorems.hex_d6.hex_51.Thm_RefractedLevy2010_Bridges_shiftedExponentCommonTail
import Theorems.hex_98.hex_28.Thm_RefractedLevy2010_Bridges_shiftedRootStrictOrder

open AvramDividend.Classical RefractedLevy2010 MeasureTheory Filter Set
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ q : ℝ) (hδ : RefractedLevy2010.Standing X δ) (hq : 0 ≤ q) :
    IsScaleTransformDomainBridge X.ψ q ∧
    IsScaleTransformDomainBridge (fun θ => X.ψ θ - δ*θ) q ∧
    (0 < q → 0 < Phi X.ψ q ∧ Phi X.ψ q < Phi (fun θ => X.ψ θ - δ*θ) q) := by
  let ψ' : ℝ → ℝ := fun θ => X.ψ θ - δ*θ
  have hzero : X.ψ 0 = 0 := by
    simp [SpectrallyNegativeLevy.ψ, laplaceExponent]
  have hz' : ψ' 0 = 0 := by simp [ψ', hzero]
  have hc := levy_laplace_exponent_continuousOn_nonnegative X
  have hc' : ContinuousOn ψ' (Ici 0) :=
    hc.sub (continuous_const.mul continuous_id).continuousOn
  have hcv := levy_laplace_exponent_convexOn_nonnegative X
  have hlin : ConcaveOn ℝ (Ici (0 : ℝ)) (fun t => δ*t) := by
    refine ⟨convex_Ici _, fun x _ y _ a b _ _ _ => ?_⟩
    simp only [smul_eq_mul]
    ring_nf
    rfl
  have hcv' : ConvexOn ℝ (Ici (0 : ℝ)) ψ' := hcv.sub hlin
  have htail (t : ℝ) : ∃ β : ℝ, 1 ≤ β ∧ ∀ θ ≥ β, t < ψ' θ ∧ t < X.ψ θ := by
    obtain ⟨β,hβ,h⟩ := RefractedLevy2010.Bridges.shiftedExponentCommonTail X δ (max 0 t)
      hδ (le_max_left _ _)
    exact ⟨β,hβ,fun θ hθ => ⟨(le_max_right _ _).trans_lt (h θ hθ).1,
      (le_max_right _ _).trans_lt (h θ hθ).2⟩⟩
  have hdom := source_result81_convex_root_bridge X.ψ hzero hcv
    (hc.mono Ioi_subset_Ici_self) (fun t => by
      obtain ⟨β,hβ,h⟩ := htail t
      exact ⟨β, zero_lt_one.trans_le hβ,(h β le_rfl).2⟩) q hq
  have hdom' := source_result81_convex_root_bridge ψ' hz' hcv'
    (hc'.mono Ioi_subset_Ici_self) (fun t => by
      obtain ⟨β,hβ,h⟩ := htail t
      exact ⟨β,zero_lt_one.trans_le hβ,(h β le_rfl).1⟩) q hq
  have ht : Tendsto ψ' atTop atTop := by
    apply tendsto_atTop.mpr
    intro t
    obtain ⟨β,_,h⟩ := htail t
    exact eventually_atTop.mpr ⟨β, fun θ hθ => (h θ hθ).1.le⟩
  exact ⟨hdom,hdom',fun hq' => RefractedLevy2010.Bridges.shiftedRootStrictOrder X.ψ δ q
    (Phi X.ψ q) (Phi ψ' q) hδ.1 hq' hzero hc' ht
    ⟨hdom.1.2.1,hdom.1.2.2⟩ ⟨hdom'.1.2.1,hdom'.1.2.2⟩⟩

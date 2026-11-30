-- Prove2me | solution 1 for SmallGainISS.OmegaPath.lemma_8_5
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T17:39:01.818498+00:00
-- url     : https://prove2.me/submissions/a0ffd7a3-3a03-49e5-a6b5-0931406810a9

import Definitions.hex_ca.hex_9a.Def_SmallGainISS_Lyapunov_Gains
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity


open scoped NNReal
open Filter Topology
namespace SmallGainISS.OmegaPath

/-- Lemma 8.5 (p. 22). For `ρ ∈ 𝒦∞` there is `ρ̃ ∈ 𝒦∞` with `(id + ρ)⁻¹ = id - ρ̃`: `ρ̃ ≤ id`
(so the subtraction is the real one) and `r ↦ r - ρ̃(r)` is the two-sided inverse of `r ↦ r + ρ(r)`. -/
theorem _root_.solution (ρ : ℝ≥0 → ℝ≥0) (hρ : SmallGainISS.Lyapunov.IsKInf ρ) :
    ∃ ρt : ℝ≥0 → ℝ≥0, SmallGainISS.Lyapunov.IsKInf ρt ∧ (∀ r, ρt r ≤ r) ∧
      Function.LeftInverse (fun r => r - ρt r) (fun r => r + ρ r) ∧
      Function.RightInverse (fun r => r - ρt r) (fun r => r + ρ r) := by
  classical
  obtain ⟨⟨hc,hm,hz⟩,hbdd⟩ := hρ
  let F (r : ℝ≥0) := r + ρ r
  have hFc : Continuous F := continuous_id.add hc
  have hFm : StrictMono F := strictMono_id.add_monotone hm.monotone
  have hF0 : F 0 = 0 := by simp [F,hz]
  have hFsurj : Function.Surjective F := by
    intro r
    have hr : r ∈ Set.Icc (F 0) (F r) := ⟨by simp [hF0],by dsimp [F]; exact le_self_add⟩
    obtain ⟨s,_,hs⟩ := intermediate_value_Icc (show (0:ℝ≥0) ≤ r from zero_le) hFc.continuousOn hr
    exact ⟨s,hs⟩
  let e := hFm.orderIsoOfSurjective F hFsurj
  have he (r : ℝ≥0) : e r = F r := rfl
  have hE0 : e 0 = 0 := (he 0).trans hF0
  have hInv0 : e.symm 0 = 0 := by simpa only [hE0] using e.symm_apply_apply (0 : ℝ≥0)
  let σ (r : ℝ≥0) := ρ (e.symm r)
  have hsum (r : ℝ≥0) : e.symm r + σ r = r := by
    change F (e.symm r) = r
    exact e.apply_symm_apply r
  have hsub (r : ℝ≥0) : r - σ r = e.symm r := by
    calc
      _ = (e.symm r + σ r) - σ r := congrArg (fun x : ℝ≥0 => x - σ r) (hsum r).symm
      _ = _ := add_tsub_cancel_right _ _
  refine ⟨σ, ⟨⟨hc.comp e.symm.continuous,hm.comp e.symm.strictMono,by simp [σ,hInv0,hz]⟩,?_⟩,?_,?_,?_⟩
  · intro hb
    apply hbdd
    obtain ⟨M,hM⟩ := hb
    refine ⟨M,?_⟩
    rintro _ ⟨r,rfl⟩
    exact hM ⟨e r,by simp [σ]⟩
  · intro r
    exact (le_add_of_nonneg_left (show 0 ≤ e.symm r from zero_le)).trans_eq (hsum r)
  · intro r
    change F r - σ (F r) = r
    rw [hsub]
    exact e.symm_apply_apply r
  · intro r
    change F (r - σ r) = r
    rw [hsub]
    exact e.apply_symm_apply r


end SmallGainISS.OmegaPath

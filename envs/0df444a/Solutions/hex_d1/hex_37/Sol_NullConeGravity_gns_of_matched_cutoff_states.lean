-- Prove2me | solution 1 for NullConeGravity.gns_of_matched_cutoff_states
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-29T21:56:04.024388+00:00
-- url     : https://prove2.me/submissions/620d80dc-37ca-47cb-93c5-2c3120599e1d

import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal

open Filter
open scoped ComplexOrder InnerProductSpace Topology

theorem solution
    {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (ι : B →⋆ₐ[ℂ] A) (incoming : B →ₚ[ℂ] ℂ)
    (cutoff : ℕ → A →ₚ[ℂ] ℂ) (ω : A → ℂ)
    (normalized : ∀ n, cutoff n 1 = 1)
    (limit : ∀ a, Tendsto (fun n => cutoff n a) atTop (𝓝 (ω a)))
    (incoming_limit : ∀ b, Tendsto (fun n => cutoff n (ι b)) atTop (𝓝 (incoming b))) :
    ∃ f : A →ₚ[ℂ] ℂ, ∃ column : A →ₗ[ℂ] f.GNS, ∃ lift : incoming.GNS →ₗᵢ[ℂ] f.GNS,
      (∀ a, f a = ω a) ∧
      (∀ b, f (ι b) = incoming b) ∧
      DenseRange column ∧ ‖column 1‖ = 1 ∧
      (∀ a b, ⟪column a, column b⟫_ℂ = ω (star a * b)) ∧
      (∀ a b, f.gnsStarAlgHom a (column b) = column (a * b)) ∧
      (∀ b, lift (incoming.toPreGNS b : incoming.GNS) = column (ι b)) := by
  let f : A →ₚ[ℂ] ℂ :=
    { toFun := ω
      map_add' := fun a b => tendsto_nhds_unique (limit (a+b)) (by
        simpa only [map_add] using (limit a).add (limit b))
      map_smul' := fun c a => tendsto_nhds_unique (limit (c • a)) (by
        simpa only [smul_eq_mul, map_smul, RingHom.id_apply] using
          (tendsto_const_nhds (x := c)).mul (limit a))
      monotone' := fun a b hab => le_of_tendsto_of_tendsto' (limit a) (limit b)
        (fun n => (cutoff n).monotone hab) }
  have hf (a : A) : f a = ω a := rfl
  have restrict (b : B) : f (ι b) = incoming b :=
    tendsto_nhds_unique (limit (ι b)) (incoming_limit b)
  have hone : f 1 = 1 := by
    apply tendsto_nhds_unique (limit (1 : A))
    simpa only [normalized] using (tendsto_const_nhds (x := (1 : ℂ)) :
      Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 1))
  let column : A →ₗ[ℂ] f.GNS :=
    UniformSpace.Completion.toComplₗᵢ.toLinearMap ∘ₗ f.toPreGNS.toLinearMap
  let inc : incoming.PreGNS →ₗᵢ[ℂ] f.PreGNS :=
    { toLinearMap := f.toPreGNS.toLinearMap ∘ₗ ι.toLinearMap ∘ₗ incoming.ofPreGNS.toLinearMap
      norm_map' := fun b => by
        change ‖f.toPreGNS (ι (incoming.ofPreGNS b))‖ = ‖b‖
        rw [f.preGNS_norm_def, incoming.preGNS_norm_def, f.ofPreGNS_toPreGNS,
          ← map_star, ← map_mul, restrict] }
  let U : incoming.GNS →L[ℂ] f.GNS := inc.toContinuousLinearMap.completion
  let lift : incoming.GNS →ₗᵢ[ℂ] f.GNS :=
    { toLinearMap := U.toLinearMap
      norm_map' := fun x => by
        change ‖U x‖ = ‖x‖
        induction x using UniformSpace.Completion.induction_on with
        | hp => exact isClosed_eq U.continuous.norm continuous_norm
        | ih x => simp [U] }
  refine ⟨f, column, lift, hf, restrict, ?_, ?_, ?_, ?_, ?_⟩
  · have h : Dense (Set.range ((↑) : f.PreGNS → f.GNS)) :=
      UniformSpace.Completion.denseRange_coe
    apply h.mono
    rintro _ ⟨a, rfl⟩
    exact ⟨f.ofPreGNS a, by simp [column]⟩
  · change ‖((f.toPreGNS (1 : A) : f.PreGNS) : f.GNS)‖ = 1
    rw [UniformSpace.Completion.norm_coe, f.preGNS_norm_def]
    simp [hone]
  · intro a b
    change ⟪(f.toPreGNS a : f.GNS), (f.toPreGNS b : f.GNS)⟫_ℂ = _
    simp [f.preGNS_inner_def, hf]
  · intro a b
    change f.gnsNonUnitalStarAlgHom a (↑(f.toPreGNS b)) = (f.toPreGNS (a * b) : f.GNS)
    simp
  · intro b
    change U (incoming.toPreGNS b : incoming.GNS) = column (ι b)
    simp [U, inc, column]

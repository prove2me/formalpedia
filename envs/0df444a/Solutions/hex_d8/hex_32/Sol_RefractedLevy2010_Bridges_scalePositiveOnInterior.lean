-- Prove2me | solution 1 for RefractedLevy2010.Bridges.scalePositiveOnInterior
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:47:23.2562+00:00
-- url     : https://prove2.me/submissions/f3c7f2f6-0812-45fa-82cd-126dd8911934

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_3c.hex_3d.Thm_RefractedLevy2010_Bridges_classicalSourceModelBridge
import Theorems.hex_4a.hex_5b.Thm_Kyprianou_Ch08_StageB_source_result81_scale_exists_positive
import Theorems.hex_83.hex_29.Thm_AvramDividend_Classical_continuousOn_Ioi_eq_of_laplace_eq_signed

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010 Kyprianou.Ch08
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0))
    (q : ℝ) (hq : 0 ≤ q) (W : ℝ → ℝ) (hW : IsScaleFunction X q W) :
    ∀ x : ℝ, 0 < x → 0 < W x := by
  obtain ⟨S,mS,Q,hprob,D,ψ,_,A,_,_,_,_,_,hLap,hA,hEq⟩ :=
    Bridges.classicalSourceModelBridge X hX q hq W hW
  letI : MeasurableSpace S := mS
  letI := hprob
  obtain ⟨B,hB,hPos⟩ := Kyprianou.Ch08.StageB.source_result81_scale_exists_positive S Q D ψ hLap
  have hAs := hA q hq
  have hBs := hB q hq
  have hSame := continuousOn_Ioi_eq_of_laplace_eq_signed (A q) (B q)
    (max 1 (Phi ψ q))
    (hAs.2.2.2.1.mono Ioi_subset_Ici_self) (hBs.2.2.2.1.mono Ioi_subset_Ici_self) (by
      intro θ hθ
      have hθ0 : 0 ≤ θ := zero_le_one.trans ((le_max_left _ _).trans hθ.le)
      have hPhi : Phi ψ q < θ := (le_max_right _ _).trans_lt hθ
      obtain ⟨hi,hi'⟩ := hAs.2.2.2.2.2 θ hθ0 hPhi
      obtain ⟨hj,hj'⟩ := hBs.2.2.2.2.2 θ hθ0 hPhi
      exact ⟨hi,hj,hi'.trans hj'.symm⟩)
  intro x hx
  rw [← hEq,hSame x hx]
  exact hPos q x hq hx

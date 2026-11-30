-- Prove2me | solution 1 for Eden.finiteTimeDimension_eq_target_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T14:07:34.201872+00:00
-- url     : https://prove2.me/submissions/d3178312-6abd-4fe4-a64b-b2b09abdc91c

import Definitions.hex_e3.hex_d5.Def_Eden_SingularValueFunction
import Definitions.hex_d2.hex_97.Def_Eden_VolumeGrowth
import Definitions.hex_ec.hex_e9.Def_Eden_FiniteTimeDimension
import Theorems.hex_f9.hex_db.Thm_Eden_singularValueFunction_evolution_at_target
import Theorems.hex_29.hex_39.Thm_Eden_finiteTimeDimension_le_target
import Theorems.hex_43.hex_df.Thm_Eden_amplitudeSq_at_zero
import Theorems.hex_38.hex_66.Thm_Eden_amplitudeSq_zero_time
import Theorems.hex_04.hex_e7.Thm_Eden_blockRotation_apply
import Theorems.hex_ce.hex_a1.Thm_Eden_diagonalLinear_apply
import Theorems.hex_91.hex_f6.Thm_Eden_evolution_zero_time
import Theorems.hex_92.hex_56.Thm_Eden_finiteTimeDimension_isGreatest
import Theorems.hex_35.hex_2d.Thm_Eden_planarAmplitude_zero_time
import Theorems.hex_43.hex_fa.Thm_Eden_planarX_origin
import Theorems.hex_30.hex_89.Thm_Eden_planarX_zero_time
import Theorems.hex_67.hex_15.Thm_Eden_planarY_origin
import Theorems.hex_b6.hex_92.Thm_Eden_planarY_zero_time
import Theorems.hex_2c.hex_0d.Thm_Eden_radialAmplitude_zero_time
import Theorems.hex_7b.hex_18.Thm_Eden_radialDefect_at_one
import Theorems.hex_16.hex_48.Thm_Eden_radialDiscriminant_at_two
import Theorems.hex_d7.hex_12.Thm_Eden_radialDiscriminant_at_zero
import Theorems.hex_2c.hex_e1.Thm_Eden_radialDiscriminant_zero_time
import Theorems.hex_48.hex_b0.Thm_Eden_singularValueFunction_zero
import Theorems.hex_cd.hex_99.Thm_Eden_spectralProduct_zero
import Theorems.hex_4f.hex_a4.Thm_Eden_squaredRadiusEvolution_at_one
import Theorems.hex_3f.hex_44.Thm_Eden_squaredRadiusEvolution_at_two
import Theorems.hex_0a.hex_3b.Thm_Eden_squaredRadiusEvolution_at_zero
import Theorems.hex_d0.hex_b4.Thm_Eden_squaredRadiusEvolution_zero_time
import Theorems.hex_64.hex_b7.Thm_Eden_targetDimension_bounds
import Theorems.hex_9f.hex_54.Thm_Eden_volumeDefect_eq_zero_iff
import Theorems.hex_f0.hex_d0.Thm_Eden_volumeDefect_nonneg
attribute [local simp] Eden.amplitudeSq_at_zero
attribute [local simp] Eden.amplitudeSq_zero_time
attribute [local simp] Eden.blockRotation_apply
attribute [local simp] Eden.diagonalLinear_apply
attribute [local simp] Eden.evolution_zero_time
attribute [local simp] Eden.planarAmplitude_zero_time
attribute [local simp] Eden.planarX_origin
attribute [local simp] Eden.planarX_zero_time
attribute [local simp] Eden.planarY_origin
attribute [local simp] Eden.planarY_zero_time
attribute [local simp] Eden.radialAmplitude_zero_time
attribute [local simp] Eden.radialDefect_at_one
attribute [local simp] Eden.radialDiscriminant_at_two
attribute [local simp] Eden.radialDiscriminant_at_zero
attribute [local simp] Eden.radialDiscriminant_zero_time
attribute [local simp] Eden.singularValueFunction_zero
attribute [local simp] Eden.spectralProduct_zero
attribute [local simp] Eden.squaredRadiusEvolution_at_one
attribute [local simp] Eden.squaredRadiusEvolution_at_two
attribute [local simp] Eden.squaredRadiusEvolution_at_zero
attribute [local simp] Eden.squaredRadiusEvolution_zero_time



set_option autoImplicit true
noncomputable section
open Set
open Eden
namespace Eden
theorem _root_.solution {c t : ℝ} (hc : 4 < c) (ht : 0 < t)
    {p : PhaseSpace} (hp : p ∈ attractor) :
    finiteTimeDimension c t p = targetDimension c ↔ p ∈ torus := by
  constructor
  · intro heq
    have hmem := (finiteTimeDimension_isGreatest c ht.le p).1.2
    rw [heq, singularValueFunction_evolution_at_target hc ht.le hp] at hmem
    have hlog : 0 ≤ -6 * volumeDefect t p := Real.one_le_exp_iff.mp hmem
    exact (volumeDefect_eq_zero_iff ht hp).1 (by linarith [volumeDefect_nonneg ht.le p])
  · intro hT
    apply le_antisymm (finiteTimeDimension_le_target hc ht hp)
    apply (finiteTimeDimension_isGreatest c ht.le p).2
    refine ⟨⟨by linarith [(targetDimension_bounds hc).1], (targetDimension_bounds hc).2.le⟩, ?_⟩
    rw [singularValueFunction_evolution_at_target hc ht.le hp,
      (volumeDefect_eq_zero_iff ht hp).2 hT]
    simp
end Eden

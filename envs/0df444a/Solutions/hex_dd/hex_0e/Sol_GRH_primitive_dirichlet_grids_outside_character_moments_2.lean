-- Prove2me | solution 2 for GRH.primitive_dirichlet_grids_outside_character_moments
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T17:28:42.58018+00:00
-- url     : https://prove2.me/submissions/b98668bc-4b33-4472-8062-3729a5874819

import Definitions.hex_80.hex_fa.Def_GRH_DirichletGrid
import Definitions.hex_74.hex_d4.Def_GRH_DirichletPeriod
import Definitions.hex_af.hex_18.Def_GRH_CharacterMoment
import Theorems.hex_a7.hex_f7.Thm_GRH_primitive_nonprincipal_below_record_grid_certificates
theorem _root_.solution
    (d : ℕ) [NeZero d] (ψ : DirichletCharacter ℂ d) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (h : ℕ) (hgap : ¬ GRH.DirichletPeriod.Covers d
      (1/2 + ((0.8749570698:ℝ)-1/2)/((h:ℝ)+1)) ((h:ℝ)+1))
    (hweight : ¬ GRH.DirichletPrefix.Covers d
      (1/2 + ((0.8749570698:ℝ)-1/2)/((h:ℝ)+1)) (0.8749570698:ℝ) ((h:ℝ)+1))
    (hmoment : ¬ GRH.CharacterMoment.Covers d
      (1/2 + ((0.8749570698:ℝ)-1/2)/((h:ℝ)+1)) (0.8749570698:ℝ) ((h:ℝ)+1)) :
    ∃ m : ℕ, GRH.DirichletGrid.Passes ψ
      (1/2 + ((0.8749570698:ℝ)-1/2)/((h:ℝ)+1)) (0.8749570698:ℝ) ((h:ℝ)+1) m := by
  first
  | exact (GRH.primitive_nonprincipal_below_record_grid_certificates _ ψ hprim hψ h)
  | (intros; exact (GRH.primitive_nonprincipal_below_record_grid_certificates _ ψ hprim hψ h))
  | (apply GRH.primitive_nonprincipal_below_record_grid_certificates <;> first | assumption | infer_instance)

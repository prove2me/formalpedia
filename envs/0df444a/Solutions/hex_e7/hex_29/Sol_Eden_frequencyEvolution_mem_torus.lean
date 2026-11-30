-- Prove2me | solution 1 for Eden.frequencyEvolution_mem_torus
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T15:17:47.524923+00:00
-- url     : https://prove2.me/submissions/169f7f97-eafa-42b3-bd14-0d9bab514bd2

import Definitions.hex_f6.hex_c8.Def_Eden_FrequencyRotation
import Definitions.hex_ef.hex_60.Def_Eden_UniformAttraction
import Definitions.hex_e2.hex_99.Def_Eden_TorusAngles
import Definitions.hex_df.hex_1d.Def_Eden_FrequencyAttractor
import Theorems.hex_f8.hex_6f.Thm_Eden_frequencyCorrection_mem_torus_iff
import Theorems.hex_64.hex_41.Thm_Eden_frequencyEvolution_eq_correction
import Theorems.hex_93.hex_51.Thm_Eden_torus_invariant_all_real


set_option autoImplicit true
noncomputable section
open Set
open Eden
namespace Eden
theorem _root_.solution (c ν t : ℝ) {p : PhaseSpace} (hp : p ∈ torus) :
    frequencyEvolution c ν t p ∈ torus := by
  rw [frequencyEvolution_eq_correction, frequencyCorrection_mem_torus_iff]
  exact torus_invariant_all_real c t hp
end Eden

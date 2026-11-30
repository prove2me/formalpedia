-- Prove2me | solution 3 for SmaleNinth.smale_ninth_real_ram
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T22:14:56.583137+00:00
-- url     : https://prove2.me/submissions/dfb9a6c2-4856-492c-936a-877458f0681d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_40.hex_a1.Def_SmaleNinth_RealRAM
import Definitions.hex_d3.hex_bc.Def_Polyhedron
import Theorems.hex_bc.hex_29.Thm_SmaleNinth_real_ram_of_oai_program
import Theorems.hex_91.hex_99.Thm_SmaleNinth_real_lp_decision_of_marked_kernel
import Theorems.hex_11.hex_1f.Thm_SmaleNinth_real_marked_kernel_decider

open Matrix LinearOptimization SmaleNinth

theorem solution :
    ∃ (R : RAMProgram) (C d : ℕ),
      ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ),
        ∃ result : Bool,
          RAMDecidesInTime R (encodeLP A b) (C * (m * n + m + 2) ^ d) result ∧
          (result = true ↔ (polyhedron A b).Nonempty) := by
  obtain ⟨p, c, e, works⟩ := SmaleNinth.real_marked_kernel_decider
  obtain ⟨q, C, E, decided⟩ := SmaleNinth.real_lp_decision_of_marked_kernel p c e works
  obtain ⟨R, cap, power, compile⟩ := SmaleNinth.real_ram_of_oai_program q C E
  refine ⟨R, cap, power, ?_⟩
  intro m n A b
  exact compile m n A b (fun hm hn => decided m n hm hn (-A) (-b))

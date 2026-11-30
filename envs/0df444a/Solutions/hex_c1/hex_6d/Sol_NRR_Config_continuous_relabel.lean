-- Prove2me | solution 1 for NRR.Config.continuous_relabel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:38:00.755229+00:00
-- url     : https://prove2.me/submissions/bb7bc488-2217-48e2-8b0d-ce553013b92d

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_18.hex_53.Def_NRR_ConfigurationSpace
import Theorems.hex_ee.hex_5a.Thm_NRR_Config_continuous_pts

set_option autoImplicit true
open NRR
open NRR
open NRR.Config
namespace NRR.Config
theorem _root_.solution {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Continuous fun s : Config n => relabel σ s := by
  rw [continuous_induced_rng]
  exact continuous_pi fun i => (continuous_apply (σ.symm i)).comp continuous_pts
end NRR.Config

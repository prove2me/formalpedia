-- Prove2me | solution 1 for NRR.ZeroSum.continuous_relabel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:04:36.062222+00:00
-- url     : https://prove2.me/submissions/8281a837-beec-4df0-a856-014dfa5dd01e

import Mathlib
import Definitions.hex_c9.hex_57.Def_NRR_Representation_ZeroSum

set_option autoImplicit true
open NRR
variable {n : ℕ}
namespace NRR
namespace ZeroSum
theorem _root_.solution (σ : Equiv.Perm (Fin n)) :
    Continuous fun v : ZeroSum n => ZeroSum.relabel σ v := by
  refine continuous_induced_rng.2 ?_
  refine continuous_pi fun i => ?_
  exact (continuous_apply (σ.symm i)).comp continuous_induced_dom
end ZeroSum
end NRR

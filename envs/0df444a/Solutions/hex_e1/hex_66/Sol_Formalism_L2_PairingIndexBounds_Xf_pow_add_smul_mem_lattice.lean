-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.pow_add_smul_mem_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:16:46.915092+00:00
-- url     : https://prove2.me/submissions/fc39e3a1-08b0-4bd3-b271-cb255b684e79

import Definitions.hex_63.hex_55.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_RecursiveLatticeMembership_MemLamOfIff
import Definitions.hex_8a.hex_3c.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_NegOneZpowEqOfParity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Xf
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta
variable {D : D7} {N N' : ℕ}
namespace Formalism.L2.PairingIndexBounds.Xf
theorem _root_.solution {T : Tor D} {p : ℕ} {L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)}
    {L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)} {x : VC D N N'} {k j : ℕ}
    (hx : (p ^ k : ℕ) • x ∈ La D T L L') : (p ^ (k + j) : ℕ) • x ∈ La D T L L' := by
  rw [pow_add, mul_nsmul]
  exact AddSubgroup.nsmul_mem _ hx _
end Formalism.L2.PairingIndexBounds.Xf

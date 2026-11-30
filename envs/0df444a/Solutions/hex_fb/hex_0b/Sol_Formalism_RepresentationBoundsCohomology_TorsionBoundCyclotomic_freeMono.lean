-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.freeMono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T22:01:27.170117+00:00
-- url     : https://prove2.me/submissions/22c78555-07ac-4aae-9f38-cdd1b1b1fa0a

import Definitions.hex_e3.hex_99.Def_Formalism_WachLatticeTwists_HodgeTateChains_H2KilledByTateDuality
import Definitions.hex_0f.hex_45.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_TwistKill
import Definitions.hex_ee.hex_ac.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_H2KilledByTateDuality

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
open Polynomial
namespace Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
theorem _root_.solution {ℓ : ℕ} [Fact ℓ.Prime] {H0 H1 : Type} [AddCommGroup H0] [Module ℤ_[ℓ] H0]
    [AddCommGroup H1] [Module ℤ_[ℓ] H1] (cup : H0 →ₗ[ℤ_[ℓ]] H1) (al al' : ℕ) (h : al ≤ al')
    (hF : FreeIn ℓ cup al) : FreeIn ℓ cup al' := by
  intro y
  obtain ⟨z, t, hz⟩ := hF y
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨((ℓ : ℤ_[ℓ]) ^ j) • z, t, ?_⟩
  rw [map_smul, add_comm, pow_add, mul_smul, ← smul_sub, smul_comm, hz, smul_zero]
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic

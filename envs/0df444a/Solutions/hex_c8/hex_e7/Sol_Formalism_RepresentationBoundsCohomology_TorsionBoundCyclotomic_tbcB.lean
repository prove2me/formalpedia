-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.tbcB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T21:55:27.348116+00:00
-- url     : https://prove2.me/submissions/9d2bf528-85cc-434a-9afe-5ad46701a5bb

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
theorem _root_.solution : StatTBcB := by
  intro ℓ _ s m t e gK U A _ _ Hf y he h
  have hle : cTB ℓ s m e gK U ≤ cB ℓ s m t gK U :=
    Finset.le_sup (f := fun e => cTB ℓ s m e gK U) (Finset.mem_range.2 he)
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hle
  rw [hj, add_comm, pow_add, mul_smul]
  exact Hf.smul_mem _ h
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic

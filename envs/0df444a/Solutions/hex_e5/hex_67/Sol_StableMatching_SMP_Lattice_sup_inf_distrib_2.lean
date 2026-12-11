-- Prove2me | solution 2 for StableMatching.SMP.Lattice.sup_inf_distrib
-- status  : ACCEPTED   (prove)
-- author  : @Hikaru Wada
-- created : 2026-12-11T09:50:57.03332+00:00
-- url     : https://prove2.me/submissions/6d5575ed-3f7f-4938-9425-9648ff6d5a47

import Mathlib
import Definitions.hex_99.hex_aa.Def_StableMatching_Basic_Instance
import Definitions.hex_76.hex_d9.Def_StableMatching_Basic_Matching
import Definitions.hex_7c.hex_d2.Def_StableMatching_Basic_Preference
import Definitions.hex_89.hex_10.Def_StableMatching_Basic_Stability
import Definitions.hex_c5.hex_39.Def_StableMatching_Lattice_Distributive
import Definitions.hex_53.hex_e1.Def_StableMatching_Lattice_Lattice
import Definitions.hex_47.hex_a7.Def_StableMatching_Lattice_Operations
import Definitions.hex_17.hex_84.Def_StableMatching_Lattice_Order

variable {n : ℕ} {smp : StableMatching.SMP n}



namespace StableMatching

namespace SMP

namespace Lattice

end Lattice

end SMP

end StableMatching

variable {n : ℕ} {smp : StableMatching.SMP n}



open StableMatching

open StableMatching.SMP

open StableMatching.SMP.Lattice

theorem solution
    {smp : SMP n}
    (M₁ M₂ M₃ : StableMatching smp) :
    M₁ ⊔ (M₂ ⊓ M₃) = (M₁ ⊔ M₂) ⊓ (M₁ ⊔ M₃) := by
  let _ : DistribLattice (StableMatching smp) :=
    DistribLattice.ofInfSupLe (fun P Q R => (inf_sup_distrib P Q R).le)
  exact sup_inf_left M₁ M₂ M₃

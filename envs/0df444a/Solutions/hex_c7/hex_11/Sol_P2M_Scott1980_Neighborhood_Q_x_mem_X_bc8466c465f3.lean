-- Prove2me | solution 1 for P2M_Scott1980_Neighborhood_Q_x_mem_X_bc8466c465f3
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T00:46:23.532525+00:00
-- url     : https://prove2.me/submissions/5667b86f-27a2-4e9d-814d-dd72f1baee3b

import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_7b.hex_48.Def_Scott1980_Neighborhood_Definition610
import Definitions.hex_fa.hex_3f.Def_Scott1980_Neighborhood_Proposition611
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_90.hex_63.Def_Scott1980_Neighborhood_Exercise714
import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Definitions.hex_42.hex_41.Def_Scott1980_Neighborhood_Exercise815
import Theorems.hex_46.hex_1a.Thm_Scott1980_Neighborhood_toSubsystemSys_mem_foldl_Uinter
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α}

theorem solution (r : ℕ → ℕ) (x : (SubD UComputablePresentation).Element)
    (hspec : ∀ i, (toSubsystemSys UComputablePresentation x).mem (UX i) ↔ ∃ n, r n = i) (n : ℕ) :
    (toSubsystemSys UComputablePresentation x).mem (Q'X r n) := by
  rw [Q'X_eq]
  unfold idxchain
  apply toSubsystemSys_mem_foldl_Uinter
  · rw [show UX UComputablePresentation.masterIdx = U.master from UComputablePresentation.masterIdx_spec]
    exact (toSubsystemSys UComputablePresentation x).master_mem
  · intro i hi
    rcases List.mem_map.mp hi with ⟨m, _, rfl⟩
    exact (hspec (r m)).mpr ⟨m, rfl⟩

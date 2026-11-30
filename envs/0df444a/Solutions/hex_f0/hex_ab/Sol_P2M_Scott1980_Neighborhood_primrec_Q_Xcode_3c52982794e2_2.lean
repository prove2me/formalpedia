-- Prove2me | solution 2 for P2M_Scott1980_Neighborhood_primrec_Q_Xcode_3c52982794e2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:04:34.3769+00:00
-- url     : https://prove2.me/submissions/ba629518-ff6a-4dff-9bd9-ad9f991ec47b

import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_7b.hex_48.Def_Scott1980_Neighborhood_Definition610
import Definitions.hex_fa.hex_3f.Def_Scott1980_Neighborhood_Proposition611
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_90.hex_63.Def_Scott1980_Neighborhood_Exercise714
import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Definitions.hex_42.hex_41.Def_Scott1980_Neighborhood_Exercise815
import Theorems.hex_9d.hex_50.Thm_Scott1980_Neighborhood_primrec_QstepFn
import Theorems.hex_ed.hex_53.Thm_Domain_Recursive_primrec_foldCode


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α}
namespace Scott1980.Neighborhood
theorem _root_.solution {r : ℕ → ℕ} (hr : Nat.Primrec r) : Nat.Primrec (Q'Xcode r) :=
  primrec_foldCode (primrec_QstepFn hr) (Nat.Primrec.const 0)
    (Nat.Primrec.const UComputablePresentation.masterIdx) Nat.Primrec.id
end Scott1980.Neighborhood

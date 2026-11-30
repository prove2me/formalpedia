-- Prove2me | solution 1 for BN.mem_configRight_of_not_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:30:51.930057+00:00
-- url     : https://prove2.me/submissions/1e126925-94b2-4c4b-bf98-15495996eeb3

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Mathlib.Data.Fin.Tuple.Sort
import Definitions.hex_98.hex_5d.Def_BN_M_HalfPlane
import Theorems.hex_22.hex_8a.Thm_BN_mem_configLeft_iff
import Theorems.hex_ba.hex_6b.Thm_BN_mem_configRight_iff

set_option autoImplicit true
open Matrix Filter
open scoped Matrix Topology
open BN
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
set_option linter.unusedSectionVars false
noncomputable section
namespace BN
theorem _root_.solution {z : n → Fin 2 → ℝ} {i0 i : n}
    (hi0 : i ≠ i0) (hl : i ∉ configLeft z) : i ∈ configRight z i0 := by
  rw [mem_configRight_iff]
  exact ⟨hi0, le_of_not_gt (mt mem_configLeft_iff.mpr hl)⟩
end BN

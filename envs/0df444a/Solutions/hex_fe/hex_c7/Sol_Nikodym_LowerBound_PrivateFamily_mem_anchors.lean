-- Prove2me | solution 1 for Nikodym.LowerBound.PrivateFamily.mem_anchors
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:05:42.269594+00:00
-- url     : https://prove2.me/submissions/1271a46f-0407-4e23-9815-47baad829762

import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily
import Theorems.hex_7d.hex_e0.Thm_Nikodym_LowerBound_PrivateFamily_comap_b
import Theorems.hex_55.hex_2c.Thm_Nikodym_LowerBound_PrivateFamily_comap_v
import Theorems.hex_39.hex_f7.Thm_Nikodym_LowerBound_PrivateFamily_restrict_b
import Theorems.hex_24.hex_b7.Thm_Nikodym_LowerBound_PrivateFamily_restrict_v
import Theorems.hex_cb.hex_9d.Thm_Nikodym_LowerBound_liftPt_apply
import Theorems.hex_10.hex_9f.Thm_Nikodym_LowerBound_liftPt_zero
import Theorems.hex_ce.hex_66.Thm_Nikodym_LowerBound_lineQuotEquiv_mk
attribute [local simp] Nikodym.LowerBound.liftPt_apply
attribute [local simp] Nikodym.LowerBound.liftPt_zero
attribute [local simp] Nikodym.LowerBound.lineQuotEquiv_mk


attribute [local simp] Nikodym.LowerBound.PrivateFamily.comap_b
attribute [local simp] Nikodym.LowerBound.PrivateFamily.comap_v
attribute [local simp] Nikodym.LowerBound.PrivateFamily.restrict_b
attribute [local simp] Nikodym.LowerBound.PrivateFamily.restrict_v

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ}
open Nikodym.LowerBound.PrivateFamily
variable {F : Type*} [Field F] {E : Type*} [Fintype E] (P : PrivateFamily F d E)
namespace Nikodym.LowerBound.PrivateFamily
theorem _root_.solution {x : Fin d → F} : x ∈ P.anchors ↔ ∃ e, P.b e = x := by
  simp [anchors]
end Nikodym.LowerBound.PrivateFamily

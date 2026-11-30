-- Prove2me | solution 1 for GroundTheory.LocalField.Abstract.isAbelianExtension_maxAbelian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:15:16.54517+00:00
-- url     : https://prove2.me/submissions/eac267de-c5c3-4b63-8629-30738fc67714

import Mathlib
import Definitions.hex_ff.hex_27.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Isomorphism
import Definitions.hex_bf.hex_e8.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_NormGroups
import Theorems.hex_ac.hex_f5.Thm_GroundTheory_LocalField_Abstract_mem_maxAbelian
import Theorems.hex_41.hex_93.Thm_GroundTheory_LocalField_Abstract_maxAbelian_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField GroundTheory.LocalField.Abstract
variable {G : Type*} [Group G] [TopologicalSpace G]
variable {K L : OpenSubgroup G}
variable [IsTopologicalGroup G]
namespace GroundTheory.LocalField.Abstract
theorem _root_.solution (hLK : L ≤ K) : IsAbelianExtension K (maxAbelian hLK) :=
  ⟨maxAbelian_le hLK, fun x hx => (mem_maxAbelian hLK x).2 (Subgroup.mem_sup_right hx)⟩
end GroundTheory.LocalField.Abstract

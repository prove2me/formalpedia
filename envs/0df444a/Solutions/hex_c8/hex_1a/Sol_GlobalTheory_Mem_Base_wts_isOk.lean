-- Prove2me | solution 1 for GlobalTheory.Mem.Base.wts_isOk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T06:49:43.896422+00:00
-- url     : https://prove2.me/submissions/61716e18-bc86-492a-b830-e1c8f923b690

import Mathlib
import Definitions.hex_c4.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SpreadLe
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_eb.hex_56.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BaseDataEmbeddingConj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Mem
open Formalism.BasicNotions NumberField IsDedekindDomain
noncomputable section
open Formalism.L2.Col
open GlobalTheory.Mem.Base
variable (B : Base)
namespace GlobalTheory.Mem.Base
theorem _root_.solution : B.wts.Ok where
  row_ok τ := ⟨B.hc τ, rfl⟩
  hc_row u τ := by
    show RowPar.of (B.hcW u τ) = RowPar.of (B.hc τ)
    unfold RowPar.of
    rw [B.hcW_v, B.hcW_b, B.hcW_e]
  u_first u u' τ h := (B.hcW_first u τ h).trans (B.hcW_first u' τ h).symm
  u_last u u' τ h := (B.hcW_last u τ (by omega)).trans (B.hcW_last u' τ (by omega)).symm
end GlobalTheory.Mem.Base

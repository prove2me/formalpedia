-- Prove2me | Theorems.hex_03.hex_6d.Thm_GlobalTheory_LvT_ValEq_mem_Ow_of_pow
-- name    : GlobalTheory.LvT.ValEq.mem_Ow_of_pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:42:20.853681+00:00
-- url     : https://prove2.me/theorems/036dd081-b1ce-5f2a-93ee-53712a60e6e8
-- title:
--   Val Eq: mem Ow of pow
-- statement:
--   The Val Eq construction uses the mem Ow of pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ValueLatticeAddSubgroupSmulMoveLaws.lean#L280-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ValueLatticeAddSubgroupSmulMoveLaws.lean#L280-L290

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b1.hex_c5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Wlocal
import Definitions.hex_f2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValueLatticeAddSubgroupSmulMoveLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.ValEq
open Formalism.BasicNotions Classical NumberField GlobalTheory.LvT
open Formalism.MainNotions.product_first_zeroth_parts (Ow tops wsum ten blk nfAll CSpan IntSpan Nm_succ wSh cTw)
open Formalism.UG.P
variable {D : D7}

theorem GlobalTheory.LvT.ValEq.mem_Ow_of_pow (w : D.what₂.places.Pl) (ζ : D.what₂.LL) (k : ℕ) (hk : 0 < k) (h : ζ ^ k = 1) : ζ ∈ Ow D w := by sorry

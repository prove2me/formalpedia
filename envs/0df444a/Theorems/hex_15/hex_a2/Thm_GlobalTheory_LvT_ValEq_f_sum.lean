-- Prove2me | Theorems.hex_15.hex_a2.Thm_GlobalTheory_LvT_ValEq_f_sum
-- name    : GlobalTheory.LvT.ValEq.f_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:42:34.258226+00:00
-- url     : https://prove2.me/theorems/15a25940-2cda-53a5-89b5-ddddd411d891
-- title:
--   Val Eq: f sum
-- statement:
--   The Val Eq construction uses the f sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ValueLatticeAddSubgroupSmulMoveLaws.lean#L33-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ValueLatticeAddSubgroupSmulMoveLaws.lean#L33-L42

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
variable {q : ℕ} {F : Type} [Field F] {Lc : LocF q F} {n : ℕ}

theorem GlobalTheory.LvT.ValEq.f_sum (p : LocF.PP Lc n) (s : Finset (Fin n)) (c : Fin n → Lc.O) (e : Fin n → Fin n → Lc.K)
    (he : ∀ b, e b ∈ p.1.L) : p.1.f (∑ b ∈ s, c b • e b) = ∑ b ∈ s, Lc.res (c b) * p.1.f (e b) := by sorry

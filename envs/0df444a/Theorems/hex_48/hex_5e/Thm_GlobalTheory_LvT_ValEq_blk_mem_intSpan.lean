-- Prove2me | Theorems.hex_48.hex_5e.Thm_GlobalTheory_LvT_ValEq_blk_mem_intSpan
-- name    : GlobalTheory.LvT.ValEq.blk_mem_intSpan
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:42:33.235011+00:00
-- url     : https://prove2.me/theorems/485e484f-c4d8-5213-aef3-560e8cea833d
-- title:
--   Val Eq: blk mem int Span
-- statement:
--   The Val Eq construction uses the blk mem int Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ValueLatticeAddSubgroupSmulMoveLaws.lean#L243-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ValueLatticeAddSubgroupSmulMoveLaws.lean#L243-L264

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

theorem GlobalTheory.LvT.ValEq.blk_mem_intSpan {n : ℕ} (w : D.what₂.places.Pl) (lam : D.what₂.Tau → DomWeight n) (s : ℤ)
    (g : D.what₂.Tau → GL (Fin n) (Ow D w))
    (z : MvPolynomial (D.what₂.Tau × Fin n × Fin n) ℂ) (hz : z ∈ IntSpan D w lam) :
    blk (fun τ => roundAct ℂ n (wSh (lam τ) s) (Matrix.GeneralLinearGroup.map (embO D w) (g τ))) z ∈
      IntSpan D w lam := by sorry

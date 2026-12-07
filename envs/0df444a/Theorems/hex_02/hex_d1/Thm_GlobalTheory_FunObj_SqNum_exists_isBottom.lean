-- Prove2me | Theorems.hex_02.hex_d1.Thm_GlobalTheory_FunObj_SqNum_exists_isBottom
-- name    : GlobalTheory.FunObj.SqNum.exists_isBottom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:17:58.11126+00:00
-- url     : https://prove2.me/theorems/02d10884-55d4-590b-a2e8-f1cdac320be1
-- title:
--   Sq Num: exists is Bottom
-- statement:
--   The Sq Num construction uses the exists is Bottom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsBottomOfIsCoprime.lean#L37-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsBottomOfIsCoprime.lean#L37-L41

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_a7.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTwoTorsionCMPointAllConjugates
import Definitions.hex_fb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeUNuInv
import Definitions.hex_be.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBetaInvHeckeU
import Definitions.hex_f4.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeUAlphaH
import Definitions.hex_5e.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBottomPairBigMemberReferenceTupleStatement
import Definitions.hex_a1.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBottomPairSmallMemberReferenceTupleStatement
import Definitions.hex_dc.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CondEIsCoprimeHalfDifferent
import Definitions.hex_0e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsBottomOfIsCoprime
import Theorems.hex_2d.hex_f1.Thm_PI_BiaddZpLinW_t0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.SqNum
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {μ₀ : T}

theorem GlobalTheory.FunObj.SqNum.exists_isBottom (hL : L.Is μ₀) (G : GridData L sc) (hq : Nat.Coprime D.host.pde (D.host.QS * D.host.q) ∧ Nat.Coprime D.host.pde' (D.host.QS * D.host.q)) :
    ∃ δ t0 : ℂ, ∀ i j : Fin D.R.m, ∃ P P' : GlobalTheory.NormSum.Pair D ⊤ δ t0 (levQ G.pl),
      IsBottom G μ₀ i j (condE G.pl) P P' := by sorry

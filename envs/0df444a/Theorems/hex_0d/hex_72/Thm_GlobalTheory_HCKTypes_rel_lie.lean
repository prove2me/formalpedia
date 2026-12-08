-- Prove2me | Theorems.hex_0d.hex_72.Thm_GlobalTheory_HCKTypes_rel_lie
-- name    : GlobalTheory.HCKTypes.rel_lie
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T02:00:39.055174+00:00
-- url     : https://prove2.me/theorems/0d72c547-fb3f-57f9-bbca-5b5a0303a29d
-- title:
--   HCKTypes: rel lie
-- statement:
--   The HCKTypes construction uses the rel lie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPolyMaximalCompactCasimirKillsKType.lean#L191-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPolyMaximalCompactCasimirKillsKType.lean#L191-L205

import Mathlib
import Definitions.hex_36.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasKOp
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_47.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolyMaximalCompactCasimirKillsKType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.HCF GlobalTheory.CuspQuot GlobalTheory.HCAlpha MeasureTheory
open scoped ContDiff
noncomputable section
open Filter Topology
open scoped Matrix
open GlobalTheory GlobalTheory.HCKTypes
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
variable (W : Submodule ℂ (Kinf E a → ℂ))
variable {W}
variable {X : Lie E a} {c : ℝ → Kinf E a}
variable [FiniteDimensional ℂ (Vsp W)]

theorem GlobalTheory.HCKTypes.rel_lie (hc0 : c 0 = 1) (hc : HasDerivAt (fun t => toL (c t : Matrix (Fin a) (Fin a) (Cinf E))) X 0) :
    Rel (W := W) (lie E a X) (leftDer hc0 hc) := by sorry

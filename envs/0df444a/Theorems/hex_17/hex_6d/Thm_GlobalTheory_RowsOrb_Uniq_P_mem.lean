-- Prove2me | Theorems.hex_17.hex_6d.Thm_GlobalTheory_RowsOrb_Uniq_P_mem
-- name    : GlobalTheory.RowsOrb.Uniq.P_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:07:50.430304+00:00
-- url     : https://prove2.me/theorems/176d98d1-ba1a-599a-9717-d158d15f045f
-- title:
--   Uniq: P mem
-- statement:
--   The Uniq construction uses the P mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RowsEqOfStabilizerConjugateLattices.lean#L50-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RowsEqOfStabilizerConjugateLattices.lean#L50-L54

import Mathlib
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HbApply
import Definitions.hex_63.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowsEqOfStabilizerConjugateLattices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RowsOrb GlobalTheory.RowsOrb.Uniq
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
  (h : V →ₗ⋆[K] V →ₗ[K] K) {r : ℕ}
variable {h}

theorem GlobalTheory.RowsOrb.Uniq.P_mem {e c : Fin r → V} (hee : ∀ a b, h (e a) (e b) = 0)
    (hd : ∀ a b, h (c a) (e b) = if a = b then 1 else 0) {u : V} (hu : ∀ a, h (e a) u = 0) (b : Fin r) :
    h (e b) (P h e c u) = 0 ∧ h (c b) (P h e c u) = 0 := by sorry

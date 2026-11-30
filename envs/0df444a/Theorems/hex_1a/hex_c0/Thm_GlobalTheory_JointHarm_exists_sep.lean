-- Prove2me | Theorems.hex_1a.hex_c0.Thm_GlobalTheory_JointHarm_exists_sep
-- name    : GlobalTheory.JointHarm.exists_sep
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:45:04.584501+00:00
-- url     : https://prove2.me/theorems/1ac0feca-3d3a-47f5-b893-75a53b53cf69
-- title:
--   Joint Harm: exists sep
-- statement:
--   The Joint Harm construction uses the exists sep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AbsSubOfDisjoint.lean#L18-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AbsSubOfDisjoint.lean#L18-L42

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_bb.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PderivEqZeroOfColOp
import Definitions.hex_87.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ColumnDegrees
import Definitions.hex_72.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivationProdPow
import Definitions.hex_fd.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEqMulMinorPoly
import Definitions.hex_e5.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowColWeightsAgree
import Definitions.hex_20.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FnShapeOfJointShape
import Definitions.hex_13.hex_25.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LengthAddLeOfDisjoint
import Definitions.hex_08.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AbsSubOfDisjoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.FockAlg
open GlobalTheory GlobalTheory.JointHarm

theorem GlobalTheory.JointHarm.exists_sep {σ : Type} [Fintype σ] {k l n : ℕ} {z : Fin k × Fin n → σ}
    {y : Fin l × Fin n → σ} (hz : Function.Injective z) (hy : Function.Injective y)
    (hzy : ∀ u w, z u ≠ y w) {P : MvPolynomial σ ℂ} {ν : Fin n → ℚ} (hP : P ≠ 0)
    (hh : P ∈ harmSub z y) (hup : ∀ i j, i < j → mixedOp ℂ z y i j P = 0)
    (hwt : ∀ t, mixedOp ℂ z y t t P = (ν t : ℂ) • P) :
    ∃ A B : Fin n → ℕ, Antitone A ∧ Monotone B ∧ (∀ t, A t = 0 ∨ B t = 0) ∧
      (∀ t, ν t = (A t : ℚ) - B t) ∧ Sep z y A B P := by sorry

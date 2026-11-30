-- Prove2me | Theorems.hex_15.hex_5c.Thm_GlobalTheory_JointHarm_IsSide_of_sep
-- name    : GlobalTheory.JointHarm.IsSide.of_sep
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:16:30.288979+00:00
-- url     : https://prove2.me/theorems/155c7fd2-2a0b-5527-bdbe-a9e038c8e14b
-- title:
--   Is Side: of sep
-- statement:
--   The Is Side construction uses the of sep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AbsSubOfDisjoint.lean#L77-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AbsSubOfDisjoint.lean#L77-L88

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
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act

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
variable {σ : Type} [Fintype σ] {p q r s : ℕ} {e : Ln p q r s → σ}
  {act : Mat p q →ₗ[ℂ] Module.End ℂ (MvPolynomial σ ℂ)}
omit [Fintype σ]

theorem GlobalTheory.JointHarm.IsSide.of_sep (h : IsSide e act) {μ : Ix p q → ℚ} {P : MvPolynomial σ ℂ}
    {A B : Fin p → ℕ} {C D : Fin q → ℕ} (hAB : ∀ t, A t = 0 ∨ B t = 0)
    (hCD : ∀ t, C t = 0 ∨ D t = 0)
    (h1 : ∀ t, shiftNu (cPair r s) μ (.inl t) = (A t : ℚ) - B t)
    (h2 : ∀ t, shiftNu (cPair r s) μ (.inr t) = (C t : ℚ) - D t)
    (s1 : Sep (zA e) (zB e) A B P) (s2 : Sep (zC e) (zD e) C D P) :
    P ∈ hwSub act μ ∧ P ∈ harmSub (zA e) (zB e) ⊓ harmSub (zC e) (zD e) := by sorry

-- Prove2me | Theorems.hex_2a.hex_ab.Thm_GlobalTheory_JointHarm_IsSide_exists_hw
-- name    : GlobalTheory.JointHarm.IsSide.exists_hw
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:16:32.805857+00:00
-- url     : https://prove2.me/theorems/2aab0eef-ced7-5b28-85d2-3eae9478c8bd
-- title:
--   Is Side: exists hw
-- statement:
--   The Is Side construction uses the exists hw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AbsSubOfDisjoint.lean#L110-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AbsSubOfDisjoint.lean#L110-L123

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

theorem GlobalTheory.JointHarm.IsSide.exists_hw (he : Function.Injective e) (h : IsSide e act)
    (W : Submodule ℂ (MvPolynomial σ ℂ)) [FiniteDimensional ℂ W]
    (h1 : ∀ a b, ∀ w ∈ W, mixedOp ℂ (zA e) (zB e) a b w ∈ W)
    (h2 : ∀ a b, ∀ w ∈ W, mixedOp ℂ (zC e) (zD e) a b w ∈ W) (h0 : W ≠ ⊥) :
    ∃ ν, ∃ v ∈ W, IsHW act ν v := by sorry

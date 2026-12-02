-- Prove2me | Theorems.hex_41.hex_82.Thm_GlobalTheory_NormSum_RepInv_om_rat_right
-- name    : GlobalTheory.NormSum.RepInv.om_rat_right
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:02:06.481858+00:00
-- url     : https://prove2.me/theorems/4182a64a-daa5-5b01-94d8-06aedd8f4ffc
-- title:
--   Rep Inv: om rat right
-- statement:
--   The Rep Inv construction uses the om rat right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DefiniteThetaPairTermsNormsIndependentRepresenta.lean#L164-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DefiniteThetaPairTermsNormsIndependentRepresenta.lean#L164-L178

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_02.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ApplyAtOriginMinorProductLinearStatement
import Definitions.hex_b0.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryDoubleCosetClassesFiniteCardLeStatement
import Definitions.hex_38.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryRationalConjIntersectionCardDvdInvariantStatement
import Definitions.hex_a0.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RationalPointsIntegralPointsMembershipStatement
import Definitions.hex_2f.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPointStatement
import Definitions.hex_8f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLineStatement
import Definitions.hex_2c.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefiniteThetaPairTermsNormsIndependentRepresenta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.RepInv
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ t0 : ℂ} {Q : ℕ}

theorem GlobalTheory.NormSum.RepInv.om_rat_right (hI : Inp D) (P : Pair D cc δ t0 Q) {γA : GA D P.d} (hγ : γA ∈ ratG D P.d) :
    ∃ (c : ℂ) (u : D.what₂.Tau → Matrix (Fin P.d) (Fin P.d) ℂ), ‖c‖ = 1 ∧
      (∀ τ, u τ ∈ Matrix.unitaryGroup (Fin P.d) ℂ) ∧ ∀ G ∈ TT D (tor0 D cc δ) P.a P.d,
        P.W.Om 1 γA G = c • fun z => G (fun τ => (u τ * Matrix.of (z τ) : Matrix _ _ ℂ)) := by sorry

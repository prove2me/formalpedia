-- Prove2me | solution 2 for GlobalTheory.SphTheta.TorusFirst.val_one_add_dInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T19:44:41.077196+00:00
-- url     : https://prove2.me/submissions/c828dd7d-9234-4807-802e-18841227bddc

import Mathlib
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPairingSingleNe
import Definitions.hex_c8.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumOpTransversal
import Definitions.hex_72.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergQuotientOpSumVacuumCommensurableSelfDuStatement
import Definitions.hex_74.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHeisenbergInvariantLinearFormIsotropicVacuStatement
import Definitions.hex_5e.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedModelFormValueTorusGeneratorFirstGroup
import Theorems.hex_7c.hex_73.Thm_GlobalTheory_SphTheta_TorusFirst_lo_ne_rev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.UG GlobalTheory.Hk3 GlobalTheory.FinWeil GlobalTheory.SphTheta ValuativeRel Classical
open GlobalTheory.LFun (HasSatU IsSatVecU heckeVec)
open GlobalTheory.LGrp (bcParam extProd)
open GlobalTheory.WeilM (UG IsQuad Darboux symp sbClass SB IsWeilB IsWeilPair TestClass schr dbl diagCols)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalThetaInertPlace (str chi IsUnramAdd)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SphTheta GlobalTheory.SphTheta.TorusFirst
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
namespace GlobalTheory.SphTheta.TorusFirst
theorem _root_.solution {ϖ : L} {σ : L →+* L} {q : ℕ} (hU : IsUnramInv ϖ σ q) (h2 : Valued.v (2 : L) = 1) {n : ℕ}
    (k : Fin (n / 2)) (j : Fin n) :
    Valued.v (1 + dInv ϖ n k j) = if j = lo n k then WithZero.exp (1 : ℤ) else 1 := by
  have hϖ : Valued.v ϖ = WithZero.exp (-1 : ℤ) := hU.2.2.2.1
  have hne := lo_ne_rev n k
  unfold dInv
  by_cases h1 : j = lo n k
  · subst h1
    have hi : Valued.v ϖ⁻¹ = WithZero.exp (1 : ℤ) := by rw [map_inv₀, hϖ, ← WithZero.exp_neg, neg_neg]
    rw [if_pos rfl, if_pos rfl, Valuation.map_add_eq_of_lt_right, hi]
    rw [hi, map_one, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  by_cases h2' : j = (lo n k).rev
  · rw [if_neg h1, if_pos h2', if_neg h1, Valuation.map_add_eq_of_lt_left, map_one]
    rw [hϖ, map_one, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  · rw [if_neg h1, if_neg h2', if_neg h1, one_add_one_eq_two, h2]
end GlobalTheory.SphTheta.TorusFirst

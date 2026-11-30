-- Prove2me | solution 1 for GlobalTheory.IdemCompare.idemOf_eq_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:11:21.359544+00:00
-- url     : https://prove2.me/submissions/79cff5a7-ffe0-4187-9a50-d389c4aac71d

import Mathlib
import Definitions.hex_61.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_IdemDen
import Definitions.hex_46.hex_cc.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_IntegralPartDecomposition
import Definitions.hex_1a.hex_80.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IdemEvalAndDualDiffIff
import Theorems.hex_99.hex_e1.Thm_GlobalTheory_IdemCompare_trDual_eq
import Theorems.hex_6f.hex_13.Thm_GlobalTheory_IdemCompare_sum_dual_swap
import Theorems.hex_9f.hex_39.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IntegralPartDecomposition_ratBasis_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NumberField nonZeroDivisors
open Module UniqueFactorizationMonoid IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.TB GlobalTheory.IndefiniteRowSideFullHecke.IntegralPartDecomposition
noncomputable section
open GlobalTheory GlobalTheory.IdemCompare
variable {E : Type} [Field E] [NumberField E] {C : Type} [Field C] [CharZero C]
namespace GlobalTheory.IdemCompare
theorem _root_.solution {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (b : Basis ι ℚ E) (c : Basis κ ℤ (𝓞 E)) (τ : E →+* C) : idemOf b τ = idem c τ := by
  classical
  unfold idemOf idem dualBasis
  rw [trDual_eq]
  simp only [← ratBasis_apply]
  exact sum_dual_swap b (ratBasis c) τ
end GlobalTheory.IdemCompare

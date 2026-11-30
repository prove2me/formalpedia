-- Prove2me | solution 1 for GlobalTheory.IdemCompare.idemEvalSt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:08:45.35784+00:00
-- url     : https://prove2.me/submissions/7838f72a-7bcc-4098-a25b-397d5418a60e

import Mathlib
import Definitions.hex_61.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_IdemDen
import Definitions.hex_46.hex_cc.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_IntegralPartDecomposition
import Definitions.hex_1a.hex_80.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IdemEvalAndDualDiffIff
import Theorems.hex_1d.hex_2a.Thm_GlobalTheory_IdemCompare_eval_iff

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
theorem _root_.solution :
    IdemEvalSt ↔ ∀ (E : Type) [Field E] [NumberField E] (C : Type) [Field C] [CharZero C]
      [IsAlgClosed C] (ι : Type) [Fintype ι] (b : Basis ι ℤ (𝓞 E)) (τ : E →+* C),
      EvalClaim b τ := by
  classical
  constructor
  · intro h E _ _ C _ _ _ ι _ b τ
    exact (eval_iff (ratBasis b) b τ).1 fun σ => h E C ι (ratBasis b) τ σ
  · intro h E _ _ C _ _ _ ι _ _ b τ
    exact (eval_iff b (NumberField.RingOfIntegers.basis E) τ).2 (h E C _ _ τ)
end GlobalTheory.IdemCompare

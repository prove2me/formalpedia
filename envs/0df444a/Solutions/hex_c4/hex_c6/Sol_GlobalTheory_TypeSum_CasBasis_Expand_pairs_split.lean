-- Prove2me | solution 1 for GlobalTheory.TypeSum.CasBasis.Expand.pairs_split
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:51:42.432979+00:00
-- url     : https://prove2.me/submissions/c05782ac-9115-47c3-9d4d-63fb03c925df

import Mathlib
import Definitions.hex_b7.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_InnerDRepSq
import Definitions.hex_55.hex_38.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OrthonormalBasesMemUnitaryLieAlgebra
import Definitions.hex_d4.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SignatureLieSetExpandOrthonormalBases
import Theorems.hex_3b.hex_5b.Thm_GlobalTheory_TypeSum_CasBasis_Expand_filter_split
import Theorems.hex_6e.hex_0d.Thm_GlobalTheory_TypeSum_CasBasis_Expand_sum_product_list

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.LowTypeDetermined
noncomputable section
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.TypeSum.CasBasis.Expand
variable {n : ℕ}
variable {ε : Fin n → Bool}
theorem solution (U : Mx n) :
    ((pairs ε true).map (pairTerm U)).sum + ((pairs ε false).map (pairTerm U)).sum =
      ∑ a, ∑ b, if a < b then pairTerm U (a, b) else 0 := by
  exact (filter_split _ (fun p : Fin n × Fin n => decide (p.1 < p.2)) (fun p : Fin n × Fin n => ε p.1 == ε p.2)
    (pairTerm U)).trans (by rw [sum_product_list]; simp)

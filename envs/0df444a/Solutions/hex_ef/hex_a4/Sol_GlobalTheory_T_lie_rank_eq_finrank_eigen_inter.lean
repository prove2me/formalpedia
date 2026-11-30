-- Prove2me | solution 1 for GlobalTheory.T.lie_rank_eq_finrank_eigen_inter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:18:14.227528+00:00
-- url     : https://prove2.me/submissions/22ffda19-02ee-49fd-b950-e73a959aba38

import Mathlib
import Definitions.hex_17.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieRankEqFinrankEigenInter
import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_ad.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieRankEqFinrankEigenInterStatement
import Theorems.hex_e1.hex_2d.Thm_GlobalTheory_DetInv_lieRank_eq_finrank_range_bC_inf_eig


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O], v.Integers O → ∀ (ε : PreTilt O p) (Λ : Type) [CommRing Λ] [Algebra ℤ_[p] Λ] (h : ℕ) (D : Datum ε h Λ) (σ : Λ →+* O), D.lieRank σ = Module.finrank C ↥(LinearMap.range (bC C D) ⊓ eig C (actT D) σ) := by
  first | exact @GlobalTheory.DetInv.lieRank_eq_finrank_range_bC_inf_eig | exact GlobalTheory.DetInv.lieRank_eq_finrank_range_bC_inf_eig | (intros; apply GlobalTheory.DetInv.lieRank_eq_finrank_range_bC_inf_eig <;> assumption)
end _root_.GlobalTheory.T

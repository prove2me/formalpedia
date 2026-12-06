-- Prove2me | solution 2 for GlobalTheory.HeckeRational.hecke_opMat_mem_cmMax
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:51:11.679345+00:00
-- url     : https://prove2.me/submissions/0ddee13b-e39f-4ac8-b228-2533eb388273

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_c9.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemCmComplexOfPow
import Definitions.hex_8d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HasRatBasisOfAct
import Definitions.hex_33.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoefActionReprMemSubfield
import Definitions.hex_2e.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ReprMemOfBasisRational
import Theorems.hex_f4.hex_44.Thm_GlobalTheory_HeckeRational_toMatrix_one_mem
import Theorems.hex_dc.hex_d1.Thm_GlobalTheory_HeckeRational_rows_dcOp_mem_cmMax
import Theorems.hex_f1.hex_28.Thm_GlobalTheory_HeckeRational_lifts_dcOp_mem_cmMax

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2.DIV Formalism.IndefR.Links NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HeckeRational
open Formalism.DivisionValues Formalism.IndefR Formalism.IndefR.Bridge Formalism.L2.Theta
open scoped TensorProduct
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m} {Ks : Type} [Field Ks]
  [NumberField Ks] [Algebra Ks D.what₂.LL]
namespace GlobalTheory.HeckeRational
theorem _root_.solution : ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A), R.Char F → (∀ t i a b, (A.fam.R t).opMat i a b ∈ Formalism.DivisionValues.cmMax D.what₂.LL) ∧ ∀ j t i a b, (A.fam.L j t).opMat i a b ∈ Formalism.DivisionValues.cmMax D.what₂.LL := by
  intro D G _ _ Pl0 T A Ks _ _ _ R F hC
  refine ⟨fun t i a b => ?_, fun j t i a b => ?_⟩
  · obtain ⟨P, k⟩ := i
    show LinearMap.toMatrix (A.MtildeCSD t).basis (A.MtildeCSD t).basis (A.heckeR t (P, k)) a b ∈ _
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [(hC.fam.degR t P).1]
      exact toMatrix_one_mem _ _ _ _
    rcases le_or_gt k D.sp.X'.rank with hk' | hk'
    · exact rows_dcOp_mem_cmMax R hC.fam.tie t _ _ ((R.B.R t).hecke.op_eq (P, k) ⟨hk, hk'⟩) a b
    · rw [(hC.fam.degR t P).2 k hk', map_zero]
      exact Subfield.zero_mem _
  · obtain ⟨P, k⟩ := i
    show LinearMap.toMatrix (A.MtCSD j t).basis (A.MtCSD j t).basis (A.heckeL j t (P, k)) a b ∈ _
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [(hC.fam.degL j t P).1]
      exact toMatrix_one_mem _ _ _ _
    rcases le_or_gt k (Vc D j).rank with hk' | hk'
    · exact lifts_dcOp_mem_cmMax R hC.fam.tie j t _ _ ((R.B.L j t).hecke.op_eq (P, k) ⟨hk, hk'⟩) a b
    · rw [(hC.fam.degL j t P).2 k hk', map_zero]
      exact Subfield.zero_mem _
end GlobalTheory.HeckeRational

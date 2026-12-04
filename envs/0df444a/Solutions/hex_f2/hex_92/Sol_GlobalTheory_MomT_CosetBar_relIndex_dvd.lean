-- Prove2me | solution 1 for GlobalTheory.MomT.CosetBar.relIndex_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:42:02.937923+00:00
-- url     : https://prove2.me/submissions/7cec10d4-0db3-46f5-9f4b-5100c917232d

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_35.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeisenbergCocycleFormIntegralSelfDualStatement
import Definitions.hex_d8.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexEqOfSelfDualAlternatingStatement
import Definitions.hex_67.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeylHeisenbergOperatorCalculusRationalStatement
import Definitions.hex_3f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PeriodLatticeHalfLatticeInclusionsSplitPrimeStatement
import Definitions.hex_14.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PerLatticeFactsStatement
import Definitions.hex_d0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLiftHalfLatticeRationalStatement
import Definitions.hex_74.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraicNumbersPadicPlacesFactsStatement
import Definitions.hex_7c.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AddSubgroupRepsExistenceCardSumStatement
import Definitions.hex_63.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaMovedCosetIndicatorVacuumShapeStatement
import Definitions.hex_99.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexNeZeroOfSmul
import Theorems.hex_25.hex_96.Thm_GlobalTheory_T_addSubgroup_reps_existence_card_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
open GlobalTheory GlobalTheory.MomT GlobalTheory.MomT.CosetBar
variable {E H : Type} [Field E] [AddCommGroup H] [Module E H]
namespace GlobalTheory.MomT.CosetBar
theorem _root_.solution (M B K : AddSubgroup H) {g p : ℕ} (hp : p.Prime) (hg : Nat.Coprime g p)
    (hK : ∀ y ∈ K, (g : E) • y ∈ B) (hfin : (B ⊓ K).relIndex M ≠ 0) :
    ∃ c : ℕ, ¬ p ∣ c ∧ B.relIndex M ∣ K.relIndex M * c := by
  have h := AddSubgroup.relIndex_inf_mul_relIndex B K M
  refine ⟨B.relIndex (K ⊓ M), ?_, ?_⟩
  · refine (GlobalTheory.T.addSubgroup_reps_existence_card_sum H).2.2.2.2 B (K ⊓ M) g p hp hg (fun h0 => hfin (by rw [← h, h0, zero_mul])) fun x hx => ?_
    rw [← Nat.cast_smul_eq_nsmul E]
    exact hK x hx.1
  · rw [mul_comm, h]
    exact AddSubgroup.relIndex_dvd_of_le_left _ inf_le_left
end GlobalTheory.MomT.CosetBar

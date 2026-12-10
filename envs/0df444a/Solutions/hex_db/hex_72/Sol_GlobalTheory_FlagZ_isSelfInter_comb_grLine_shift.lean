-- Prove2me | solution 1 for GlobalTheory.FlagZ.isSelfInter_comb_grLine_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T06:08:27.453298+00:00
-- url     : https://prove2.me/submissions/24a996f3-5cd3-45f9-bf5e-9141670b3d08

import Mathlib
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_34.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedImmersionSurjectiveLine
import Definitions.hex_03.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArithVarHasHhUnique
import Definitions.hex_10.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfInterGrLineShiftCoordinate
import Theorems.hex_0e.hex_fd.Thm_GlobalTheory_FlagZ_sum_icls_grLine
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_3d.hex_9d.Thm_GlobalTheory_ArInt_Model_IsConst_isSelfInter
import Theorems.hex_60.hex_85.Thm_GlobalTheory_ArInt_icls_comb
import Theorems.hex_cb.hex_f5.Thm_GlobalTheory_FlagZ_IsHh_isSelfInter
import Theorems.hex_74.hex_da.Thm_GlobalTheory_FlagZ_isArithVar_hasHh_unique
import Theorems.hex_f9.hex_77.Thm_GlobalTheory_HermLB_Isometric_isSelfInter
import Theorems.hex_68.hex_d2.Thm_GlobalTheory_IntegralCombination_sum_eq_zero
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_ea.hex_20.Thm_GlobalTheory_KeyVia_Via_comb
import Theorems.hex_72.hex_b1.Thm_GlobalTheory_RigidGeneric_Agr_comb
import Theorems.hex_72.hex_70.Thm_GlobalTheory_RigidGeneric_Pulls_comb
import Theorems.hex_fd.hex_68.Thm_GlobalTheory_UU_TwistNonvan_sum_eq_zero
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CovTop GlobalTheory.FlagZ GlobalTheory.ArInt Formalism.DegreeFormula
noncomputable section
open GlobalTheory GlobalTheory.FlagZ
namespace GlobalTheory.FlagZ
theorem _root_.solution : Hypotheses2 → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) (τ : ι)
    (n : ι × Fin N → ℤ) (t : ℤ) (a : ℝ), (comb (grLine (ι := ι) (N := N)) n).IsSelfInter a →
    (comb (grLine (ι := ι) (N := N)) fun x => n x + if x.1 = τ then t else 0).IsSelfInter a := by
  intro _ ι _ _ N τ n t a H
  refine HermLB.Isometric.isSelfInter (isArithVar_hasHh_unique ι N).1 (HermLB.icls_eq_iff.1 ?_) H
  rw [icls_comb, icls_comb]
  rw [Finset.sum_congr rfl fun x _ => add_zsmul (grLine (ι := ι) (N := N) x).icls (n x) _, Finset.sum_add_distrib]
  have hz : ∑ x : ι × Fin N, (if x.1 = τ then t else 0) • (grLine (ι := ι) (N := N) x).icls = 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun τ' _ => ?_
    show ∑ i : Fin N, (if τ' = τ then t else 0) • (grLine (ι := ι) (N := N) (τ', i)).icls = 0
    rw [← Finset.smul_sum, sum_icls_grLine, smul_zero]
  rw [hz, add_zero]
end GlobalTheory.FlagZ

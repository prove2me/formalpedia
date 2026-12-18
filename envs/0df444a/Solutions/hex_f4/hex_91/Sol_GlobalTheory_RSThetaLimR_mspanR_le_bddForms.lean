-- Prove2me | solution 1 for GlobalTheory.RSThetaLimR.mspanR_le_bddForms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-17T22:51:32.554061+00:00
-- url     : https://prove2.me/submissions/e384795a-76c3-4b44-8762-a4b0dc4d804e

import Mathlib
import Definitions.hex_3e.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOfMemSmoothSpan
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_98.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemBddFormsOfWithSmoothings
import Definitions.hex_d1.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivariantProj
import Definitions.hex_82.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TsumRsPsiEqTsumNeZero
import Definitions.hex_10.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TendstoResidueTermRankinSelbergInnerProductStatement
import Definitions.hex_ec.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaIntegralUpperMspan
import Definitions.hex_3e.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousIntegralOfCompact
import Definitions.hex_59.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SetIntegralRsHatZero
import Definitions.hex_05.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNormRsHatLeConst
import Definitions.hex_af.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableCompInfGLProd
import Definitions.hex_ba.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MeasurableCompInfGL
import Definitions.hex_a8.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankinSelbergThetaIntegralPoleRapidKernelSpan
import Theorems.hex_6a.hex_17.Thm_GlobalTheory_CuspOrth_cuspFormsBounded
import Theorems.hex_ac.hex_4e.Thm_GlobalTheory_JSW_kerInf_mem_bddForms
import Theorems.hex_91.hex_e0.Thm_GlobalTheory_JSW_rspan_eq_mspanR
import Theorems.hex_02.hex_03.Thm_GlobalTheory_JSW_rspan_le
import Theorems.hex_5c.hex_eb.Thm_GlobalTheory_Petersson_mem_bddForms_of_cuspSub
import Theorems.hex_7f.hex_6d.Thm_GlobalTheory_Petersson_mul_right_mem_bddForms


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CuspRep GlobalTheory.UnitaryBC GroundTheory.Global.IdeleGroup Formalism.L2.Host GlobalTheory.Published GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutomorphicL2Unitary GlobalTheory.Petersson
open scoped nonZeroDivisors ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.RSThetaLimR
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.RSThetaLimR
theorem _root_.solution {π : CuspSub E a} {ω : HChar E} (hω : ω.IsUnitary) (hπ : π.HasCentChar ω) :
    GlobalTheory.JSW.mspanR π ≤ bddForms E a ω := by
  rw [← GlobalTheory.JSW.rspan_eq_mspanR]
  exact GlobalTheory.JSW.rspan_le (fun φ hφ => mem_bddForms_of_cuspSub GlobalTheory.CuspOrth.cuspFormsBounded hω hπ hφ)
    (fun F hF h => mul_right_mem_bddForms hF h) (fun F hF X _ ν _ k γ hk => GlobalTheory.JSW.kerInf_mem_bddForms hF hk)
end GlobalTheory.RSThetaLimR

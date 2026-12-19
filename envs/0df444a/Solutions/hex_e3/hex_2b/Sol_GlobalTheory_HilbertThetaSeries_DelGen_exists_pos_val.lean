-- Prove2me | solution 1 for GlobalTheory.HilbertThetaSeries.DelGen.exists_pos_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T15:03:45.291337+00:00
-- url     : https://prove2.me/submissions/646ad6fc-4df0-4fe9-b99a-328cdb1e32c1

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_b5.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTotallyPositiveApproxAtFinitePlaces
import Definitions.hex_b0.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_ExistsDifferentGeneratorTotallyPositiveTranslate
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_72.hex_e5.Thm_Formalism_L2_Col_SameAt_sup
import Theorems.hex_a8.hex_df.Thm_Formalism_L2_SG_Pf_BunEx_Unip_exp
import Theorems.hex_2b.hex_dd.Thm_Formalism_L2_Th1_D_Pair_exp_log
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_4a.hex_50.Thm_GlobalTheory_FieldModel_HasModel_sup
import Theorems.hex_7a.hex_0f.Thm_GlobalTheory_FinPlaceApproxPos_approxpos_target
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_95.hex_0f.Thm_GlobalTheory_IsAnalyticGroupChart_exp_log
import Theorems.hex_13.hex_49.Thm_GlobalTheory_LengthCommensurable_sup
import Theorems.hex_40.hex_65.Thm_GlobalTheory_SS_FrobField_Good_sup
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_63.hex_11.Thm_PI_TCS_Tr_sup
import Theorems.hex_0a.hex_27.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_exp_log
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd GlobalTheory.HilbertThetaSeries
open scoped Matrix
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.DelGen
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.HilbertThetaSeries.DelGen
theorem _root_.solution (T : Finset (HeightOneSpectrum (𝓞 F))) (γ : HeightOneSpectrum (𝓞 F) → WithZero (Multiplicative ℤ))
    (hγ : ∀ w ∈ T, γ w ≠ 0) :
    ∃ a : F, (∀ w ∈ T, w.valuation F a = γ w) ∧ ∀ φ : F →+* ℝ, 0 < φ a := by
  choose t ht using fun w : HeightOneSpectrum (𝓞 F) => w.valuation_surjective F (γ w)
  set M : ℕ := T.sup (fun w => (WithZero.log (γ w)).natAbs) + 1 with hM
  obtain ⟨a, ha, hpos⟩ := GlobalTheory.FinPlaceApproxPos.approxpos_target F T t M
  refine ⟨a, fun w hw => ?_, hpos⟩
  have hle : (WithZero.log (γ w)).natAbs ≤ T.sup (fun w => (WithZero.log (γ w)).natAbs) :=
    Finset.le_sup (f := fun w => (WithZero.log (γ w)).natAbs) hw
  have hlt : WithZero.exp (-(M : ℤ)) < γ w := by
    conv_rhs => rw [← WithZero.exp_log (hγ w hw)]
    rw [WithZero.exp_lt_exp]
    omega
  rw [← ht w]
  exact Valuation.map_eq_of_sub_lt _ (lt_of_le_of_lt (ha w hw) (by rw [ht w]; exact hlt))
end GlobalTheory.HilbertThetaSeries.DelGen

-- Prove2me | solution 1 for GlobalTheory.BoundedScalarNorm.norm_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T13:28:46.474353+00:00
-- url     : https://prove2.me/submissions/3f1fc718-67d2-4003-ac91-2593fcd0cc38

import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_5d.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormSmulLeSelf
import Theorems.hex_62.hex_62.Thm_GlobalTheory_BoundedScalarNorm_bounded
import Theorems.hex_54.hex_40.Thm_Formalism_CyclotomicNorms_CycleTypeFiniteOrder_pow_mem
import Theorems.hex_be.hex_c3.Thm_Formalism_FourierDecayAlt_P_A6x4_bounded
import Theorems.hex_5c.hex_b4.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Adic_bounded
import Theorems.hex_a6.hex_4f.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_pow_mem
import Theorems.hex_d3.hex_68.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_pow_mem
import Theorems.hex_e7.hex_5a.Thm_Formalism_FourierDecayAlt_P_HenselRootsBounded_bounded
import Theorems.hex_a3.hex_2e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_mp
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_af.hex_02.Thm_Formalism_FourierDecayAlt_P_SkewHermitianParts_pow_mem
import Theorems.hex_d9.hex_d5.Thm_Formalism_GM_DimensionMonotonicity_GlW_pow_mem
import Theorems.hex_b5.hex_35.Thm_Formalism_HermitianLattices_Ext_L3_HU_pow_mem
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_a8.hex_fd.Thm_GlobalTheory_CuspDecay_IsRapidDecay_bounded
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_59.hex_c7.Thm_GlobalTheory_FockCompare_Chart_bounded
import Theorems.hex_79.hex_d3.Thm_GlobalTheory_FrobInj_pow_mem
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_a1.hex_66.Thm_GlobalTheory_JHMult_Step_not_le
import Theorems.hex_41.hex_b8.Thm_GlobalTheory_Mem_Top_LayOfCore_fin
import Theorems.hex_1d.hex_b4.Thm_GlobalTheory_ShFam_KeySec_pow_mem
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_18.hex_d3.Thm_PI_QuotSetU_UnitaryGroupMassFormula_SW_pow_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.BoundedScalarNorm
namespace GlobalTheory.BoundedScalarNorm
theorem _root_.solution : ∀ {l : ℕ} [inst : Fact (Nat.Prime l)] (c : UpperTheory.V.HV.Coef l) {x : Formalism.ConjugateSelfDual.Qbar l},
    x ∈ UpperTheory.V.HV.Coef.O c → ‖x‖ ≤ (1 : ℝ) := by
  intro l _ c x hx
  have hfg : (Subalgebra.toSubmodule c.O).FG := Module.Finite.iff_fg.mp c.fin
  obtain ⟨C, hC⟩ := bounded _ hfg
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C hlt
  have := hC (x ^ n) (c.O.pow_mem hx n)
  rw [norm_pow] at this
  exact absurd hn (not_lt.mpr this)
end GlobalTheory.BoundedScalarNorm

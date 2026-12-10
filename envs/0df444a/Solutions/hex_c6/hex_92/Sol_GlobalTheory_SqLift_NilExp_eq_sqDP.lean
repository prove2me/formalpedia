-- Prove2me | solution 1 for GlobalTheory.SqLift.NilExp.eq_sqDP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T14:48:46.799349+00:00
-- url     : https://prove2.me/submissions/9aaa2e23-75cc-496e-9521-9414f167f77c

import Mathlib
import Definitions.hex_76.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveCrystalHodgeLiftClasses
import Definitions.hex_ca.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsNoetherianRingDualNumber_cfe0f04a08bf1696
import Definitions.hex_fa.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianUnobstructed_55743af30dda75ff
import Definitions.hex_3f.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianLifting_02f7672a419648e7
import Definitions.hex_bd.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsStepNilExp
import Definitions.hex_1f.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareZeroLiftingOfNoetherianCaseStatement
import Definitions.hex_cb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrothendieckMessingLiftAbelianSchemeOfSquareZeroStatement
import Definitions.hex_de.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrothendieckMessingLiftHomomorphismOfSquareZeroStatement
import Definitions.hex_cd.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftHomOfIsStep
import Definitions.hex_d0.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftAbelianSchemeAlongSquareZeroFactorizationStatement
import Definitions.hex_34.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianLiftingOfDeRhamUnobstructed
import Theorems.hex_69.hex_00.Thm_GlobalTheory_SqLift_NilExp_eq_zero
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_91.hex_8b.Thm_GlobalTheory_Cartier_CartierDiv_Eff_eq_zero
import Theorems.hex_7c.hex_c4.Thm_GlobalTheory_Cartier_CartierDiv_VanishesOn_eq_zero
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_19.hex_e6.Thm_GlobalTheory_HasQExpansion_eq_zero
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_0a.hex_0d.Thm_GlobalTheory_KS_Sym_Der_eq_zero
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_62.hex_af.Thm_GlobalTheory_PsiCompare_LevelOneEq_eq_zero
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.SqLift GlobalTheory.Published GlobalTheory.Published.GrothendieckMessing
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SqLift
namespace GlobalTheory.SqLift
namespace NilExp
theorem _root_.solution {R : Type} [CommRing R] {I : Ideal R} {κ : DividedPowers I} (h : NilExp κ 1) :
    ∃ hI : I ^ 2 = 0, κ = divided₂ hI := by
  have hbot : I = ⊥ := eq_bot_iff.2 fun a ha ↦ (Ideal.mem_bot).2 (h.eq_zero ha)
  have hI : I ^ 2 = 0 := by
    rw [hbot, pow_two, Ideal.mul_bot]
    rfl
  refine ⟨hI, ?_⟩

  ext n x hx
  obtain rfl := h.eq_zero hx
  rcases n with _ | _ | n
  · rw [κ.dpow_zero hx, (divided₂ hI).dpow_zero hx]
  · rw [κ.dpow_one hx, (divided₂ hI).dpow_one hx]
  · rw [squareZeroDividedPowers_dpow hI (by omega), κ.dpow_eval_zero (by omega)]
end NilExp
end GlobalTheory.SqLift

-- Prove2me | solution 1 for Formalism.L2.Indef.Tree.DepthTie.ramw_eq_below
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:24:02.935862+00:00
-- url     : https://prove2.me/submissions/d4b3661d-6990-4c4a-a539-7e5b8482d698

import Definitions.hex_d4.hex_eb.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthCond
import Definitions.hex_ea.hex_59.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepRun
import Definitions.hex_82.hex_6b.Def_Formalism_LocalToGlobal_ProjectiveLattices_CrudeVal
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
import Definitions.hex_4e.hex_f0.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_VwEqZeroOfNotMem
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_ce.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ONLeaves
import Definitions.hex_f1.hex_70.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthCondPf
import Definitions.hex_f0.hex_73.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthTie
import Theorems.hex_81.hex_ea.Thm_Formalism_L2_Indef_Tree_DepthTie_ramw_eq_ramOverZ
import Theorems.hex_e4.hex_62.Thm_Formalism_L2_Indef_Tree_DepthTie_resChar_below
import Theorems.hex_25.hex_02.Thm_Formalism_EigenvalueLevelCeiling_plc_prime
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_29.hex_76.Thm_Formalism_L2_Pj_Crude_crv_char_mem
import Theorems.hex_9e.hex_19.Thm_Formalism_L2_Pj_Crude_resCharOf_prime
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_18.hex_f5.Thm_PI_UnitaryGroupMassFormula_UnipVal_Main_plc_prime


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
open Formalism Formalism.L2 Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.Indef.Tree.DepthTie
open NumberField IsDedekindDomain
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.DIV Formalism.BasicNotions Formalism.L2.Indef.Tree.DepthCond
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {F : Type} [Field F] [NumberField F] [Algebra (𝓞 F) (𝓞 K)] [Algebra.IsIntegral (𝓞 F) (𝓞 K)]
namespace Formalism.L2.Indef.Tree.DepthTie
theorem _root_.solution (v : HeightOneSpectrum (𝓞 K)) :
    ramw v = (Formalism.L2.Pj.ramOver (K := F) v : ℤ) *
      (Formalism.L2.Pj.ramOverZ (Formalism.L2.Pj.placeBelow (K := F) v) : ℤ) := by
  rw [ramw_eq_ramOverZ]
  have hl := resChar_below (F := F) v
  have hv : Formalism.L2.Pj.resCharOf v = plc v := rfl
  have hp := plc_prime v
  set la := Formalism.L2.Pj.placeBelow (K := F) v with hla
  have hg0 : Ideal.map (algebraMap (𝓞 F) (𝓞 K)) la.asIdeal ≠ ⊥ := by
    intro h
    have hx := Ideal.mem_map_of_mem (algebraMap (𝓞 F) (𝓞 K)) (Formalism.L2.Pj.Crude.crv_char_mem la)
    rw [h, Ideal.mem_bot, map_natCast] at hx
    exact (Formalism.L2.Pj.Crude.resCharOf_prime la).ne_zero (by exact_mod_cast hx)
  have hfg : Ideal.map (algebraMap ℤ (𝓞 K)) (Ideal.span {((plc v : ℕ) : ℤ)}) ≠ ⊥ := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast, Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp.ne_zero
  have hg : Ideal.map (algebraMap (𝓞 F) (𝓞 K)) la.asIdeal ≤ v.asIdeal := Ideal.map_le_iff_le_comap.2 le_rfl
  have ht := Ideal.ramificationIdx'_algebra_tower (R := ℤ) (S := 𝓞 F) (T := 𝓞 K)
    (p := Ideal.span {((plc v : ℕ) : ℤ)}) (P := la.asIdeal) (Q := v.asIdeal) hg0 hfg hg
  unfold Formalism.L2.Pj.ramOverZ Formalism.L2.Pj.ramOver
  rw [hv, hl, ht]
  push_cast
  ring
end Formalism.L2.Indef.Tree.DepthTie

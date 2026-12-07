-- Prove2me | solution 1 for GroundTheory.Global.isTrivialOn_localAdelicChar_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:25.289603+00:00
-- url     : https://prove2.me/submissions/c2e789f8-4523-4415-9a0a-b69ce4b43b34

import Mathlib
import Definitions.hex_14.hex_31.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFourierFinite
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Definitions.hex_b4.hex_40.Def_GroundTheory_GlobalFields_KummerTheory_LocalIndexAtPlace
import Definitions.hex_ea.hex_02.Def_GroundTheory_GlobalFields_Artin_ConductorOneDim
import Definitions.hex_1c.hex_02.Def_GroundTheory_AutomorphicForms_GL2_FiniteAdeleDecomp
import Definitions.hex_1e.hex_f6.Def_GroundTheory_LocalFields_LocalZeta
import Definitions.hex_4e.hex_d7.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalPlace
import Theorems.hex_9b.hex_3e.Thm_GroundTheory_Global_valued_eq_exp_neg_ord
import Theorems.hex_ea.hex_81.Thm_GroundTheory_Global_mem_valBall_iff_valued
import Theorems.hex_a5.hex_7c.Thm_GroundTheory_Automorphic_GodementSection_coe_localChar
import Theorems.hex_c7.hex_a7.Thm_GroundTheory_Automorphic_GodementSection_continuous_localChar
import Theorems.hex_8c.hex_01.Thm_GroundTheory_Global_forall_localAdelicChar_eq_one_iff_le
import Theorems.hex_6f.hex_1a.Thm_GroundTheory_Global_mem_localInvDifferent_iff_valued
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.GodementSection.coe_localChar



set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory WithZero
  GroundTheory.LocalField IdeleGroup
open GroundTheory.Automorphic.GodementSection (localChar coe_localChar continuous_localChar)
open scoped NumberField.AdeleRing ENNReal NNReal
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
variable (v : HeightOneSpectrum (𝓞 K))
namespace GroundTheory.Global
theorem _root_.solution (n : ℤ) :
    IsTrivialOn (localAdelicChar K v) n ↔ -differentExp v ≤ n := by
  have hM : ∀ a ∈ v.adicCompletionIntegers K, ∀ x ∈ valBall (v.adicCompletion K) n,
      a * x ∈ valBall (v.adicCompletion K) n := by
    intro a ha x hx
    rw [mem_valBall_iff_valued] at hx ⊢
    rw [map_mul]
    calc Valued.v a * Valued.v x ≤ 1 * Valued.v x := by
          gcongr
          exact (mem_adicCompletionIntegers _ _ _).1 ha
      _ = Valued.v x := one_mul _
      _ ≤ exp (-n) := hx
  change (∀ x ∈ valBall (v.adicCompletion K) n, localAdelicChar K v x = 1) ↔ _
  rw [forall_localAdelicChar_eq_one_iff_le v _ hM]
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have hx : ((unifUnit (v.adicCompletion K) ^ n : (v.adicCompletion K)ˣ) : v.adicCompletion K) ∈
        valBall (v.adicCompletion K) n := by
      rw [mem_valBall_iff_le_ord (Units.ne_zero _), ord_unifUnit_zpow]
    have h2 := (mem_localInvDifferent_iff_valued v _).1 (h hx)
    rw [valued_eq_exp_neg_ord (Units.ne_zero _), ord_unifUnit_zpow, exp_le_exp] at h2
    change -n ≤ differentExp v at h2
    omega
  · intro h x hx
    rw [mem_localInvDifferent_iff_valued]
    exact ((mem_valBall_iff_valued).1 hx).trans (exp_le_exp.2 (by change -n ≤ differentExp v; omega))
end GroundTheory.Global

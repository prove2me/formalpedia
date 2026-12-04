-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.IAT.mem_S_of_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:39:59.184155+00:00
-- url     : https://prove2.me/submissions/4615a629-fd4e-4231-805b-cb93411ff7dc

import Definitions.hex_b9.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegralityOfRationalityLocal
import Definitions.hex_de.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_Joint0
import Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_CharacterFiniteLevelZeroOfForms
import Definitions.hex_63.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocInd
import Definitions.hex_21.hex_26.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiamondPreservesRationalFormZero
import Definitions.hex_03.hex_e2.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_CongruenceNoKernelOfHeckeRamified
import Definitions.hex_d1.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_Development
import Theorems.hex_9a.hex_dd.Thm_Formalism_BasicNotions_D7_mem_locW_iff
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_65.hex_c0.Thm_Formalism_L2_Col_mem_locW_iff
import Theorems.hex_3e.hex_68.Thm_Formalism_L2_DIV_lc_exists_smul_mem
import Theorems.hex_ef.hex_2f.Thm_Formalism_L2_DIV_lc_primeTo
import Theorems.hex_5c.hex_01.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwG_Ld_coe
import Theorems.hex_31.hex_59.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwG_intSpan_smul
import Theorems.hex_9a.hex_54.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwG_int_mem
import Theorems.hex_74.hex_f0.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwG_inv_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.IAT
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField Classical IsDedekindDomain
variable {D : D7} {u : D.what₂.Word}
namespace PI.UnitaryGroupMassFormula.IAT
theorem _root_.solution (T : Forms0 D u) {w : D.what₂.places.Pl} (hw : OverT D u w) (y : Vl D u 0)
    (hy : ValuesIntegralAllBases T w ((D.fm u).emb 0 y)) : y ∈ (D.fm u).S 0 w := by
  show y ∈ locW D.what₂.places w ((D.fm u).lat 0).L
  rw [D.mem_locW_iff]
  obtain ⟨-, -, hsp⟩ := (D.fm u).lat_good 0
  obtain ⟨d, hd, hdy⟩ := Formalism.L2.DIV.lc_exists_smul_mem ((D.fm u).lat 0).L (x := y) (by rw [hsp]; trivial)
  obtain ⟨t, ht, htw⟩ := Formalism.L2.DIV.lc_primeTo d hd (D.plEq w)
  refine ⟨t, ht, ?_⟩
  refine (T.val0.lat _).2 fun w' c B hB => ?_
  by_cases hw' : w' = w
  · subst hw'
    have hB' : IsLocBasis (D.mem u).A.T (Ld D u 0 (Nat.zero_le _) c : Set _) B := by
      rw [LocalLatticeBases.bwG_Ld_coe, ← hw]
      exact hB
    obtain ⟨Q, hQ, hyQ⟩ := hy c B hB'
    refine ⟨_, LocalLatticeBases.bwG_intSpan_smul D w' _ _ (LocalLatticeBases.bwG_int_mem D w' t) hQ, fun z => ?_⟩
    rw [← algebraMap_smul D.what₂.LL t y, LinearMap.map_smulₛₗ, Pi.smul_apply, Pi.smul_apply, hyQ z,
      LinearMap.map_smul]
    rfl
  · have hne : D.plEq w' ≠ D.plEq w := fun h => hw' (D.plEq.injective h)
    obtain ⟨r, hr, k, hk⟩ := htw _ hne
    obtain ⟨P, hP, hdP⟩ := (T.val0.lat _).1 hdy w' c B hB
    have hr0 : algebraMap (𝓞 D.what₂.LL) D.what₂.LL r ≠ 0 := by
      intro h
      apply hr
      have : r = 0 := FaithfulSMul.algebraMap_injective (𝓞 D.what₂.LL) D.what₂.LL (by rw [h, map_zero])
      rw [this]
      exact zero_mem _
    have e : t • y = ((algebraMap (𝓞 D.what₂.LL) D.what₂.LL r)⁻¹ * algebraMap (𝓞 D.what₂.LL) D.what₂.LL k) • (d • y) := by
      rw [← algebraMap_smul D.what₂.LL t y, ← algebraMap_smul D.what₂.LL d y, smul_smul]
      congr 1
      have hk' := congrArg (algebraMap (𝓞 D.what₂.LL) D.what₂.LL) hk
      rw [map_mul, map_mul] at hk'
      field_simp
      rw [mul_comm, hk', mul_comm]
    refine ⟨_, LocalLatticeBases.bwG_intSpan_smul D w' _ _ (mul_mem (LocalLatticeBases.bwG_inv_mem D w' hr) (LocalLatticeBases.bwG_int_mem D w' k)) hP, fun z => ?_⟩
    rw [e, LinearMap.map_smulₛₗ, Pi.smul_apply, Pi.smul_apply, hdP z, LinearMap.map_smul]
    rfl
end PI.UnitaryGroupMassFormula.IAT

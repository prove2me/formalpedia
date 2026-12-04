-- Prove2me | solution 1 for GlobalTheory.GenusSelfDual.finite_not_isUnit_eval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T20:15:03.526594+00:00
-- url     : https://prove2.me/submissions/a8250735-2ff3-4baa-98d9-52b6c0a70bdc

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_AdmissibleHarmonicLattice
import Definitions.hex_ca.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPowLeHalfPart
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_f4.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsForallAbvSubLt
import Definitions.hex_65.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteNotIsUnitOneAddSmul
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
open GlobalTheory GlobalTheory.GenusSelfDual
open NumberField IsDedekindDomain Polynomial
open scoped Matrix
variable {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.GenusSelfDual
theorem _root_.solution {K A : Type*} [Field K] [CommRing A] [IsArtinianRing A] (φ : K →+* A) (f : A[X])
    (hf : f.eval 0 = 1) : {x : K | ¬ IsUnit (f.eval (φ x))}.Finite := by
  refine ((IsArtinianRing.setOf_isMaximal_finite A).biUnion
    (t := fun m => {x : K | f.eval (φ x) ∈ m}) fun m hm => ?_).subset fun x hx => ?_
  · haveI : m.IsMaximal := hm
    have h0 : f.map (Ideal.Quotient.mk m) ≠ 0 := fun h => by
      have := congrArg (eval (Ideal.Quotient.mk m 0)) h
      rw [eval_map_apply, hf, map_one, eval_zero] at this
      exact one_ne_zero this
    refine ((finite_setOf_isRoot h0).preimage
      ((Ideal.Quotient.mk m).comp φ).injective.injOn).subset fun x hx => ?_
    change eval (Ideal.Quotient.mk m (φ x)) _ = 0
    rw [eval_map_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact hx
  · obtain ⟨m, hm, h⟩ := exists_max_ideal_of_mem_nonunits hx
    exact Set.mem_biUnion hm h
end GlobalTheory.GenusSelfDual

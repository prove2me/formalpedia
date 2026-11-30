-- Prove2me | solution 1 for UpperTheory.V.CA.cl_norm0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:56:28.614962+00:00
-- url     : https://prove2.me/submissions/21f10abf-8f68-469a-9487-cc26341f4ad3

import Definitions.hex_e3.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_IsLocalHom
import Definitions.hex_82.hex_a8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_InjOfFinite
import Definitions.hex_84.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_ClNorm0
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_e6.hex_76.Thm_UpperTheory_V_CA_cl_nn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom



set_option autoImplicit false
open IsLocalRing UpperTheory.V.Alg UpperTheory.V.CA ReciprocityTheory.CA
namespace UpperTheory.V.CA
theorem _root_.solution :
    ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] (R : Type) [CommRing R] [Algebra O R] [IsLocalRing R] [IsDomain R], IsCL O R → ringKrullDim R = 1 → Function.Injective (algebraMap O R) → Module.Finite O R := by
  intro O _ _ _ _ R _ _ _ _ hcl hdim hinj
  obtain ⟨d, φ, -, hφ, -, hd⟩ := (UpperTheory.V.CA.cl_nn O R hcl).1 hinj
  rw [hdim] at hd
  have hd1 : d + 1 = 1 := by exact_mod_cast hd.symm
  obtain rfl : d = 0 := by omega
  have hsurj : Function.Surjective (algebraMap O (MvPowerSeries (Fin 0) O)) := by
    intro g
    refine ⟨MvPowerSeries.constantCoeff g, ?_⟩
    ext n
    obtain rfl : n = 0 := Subsingleton.elim _ _
    simp [MvPowerSeries.algebraMap_apply]
  have hcomp : algebraMap O R = (φ : MvPowerSeries (Fin 0) O →+* R).comp (algebraMap O (MvPowerSeries (Fin 0) O)) := by
    ext x
    simp
  have hfin : (algebraMap O R).Finite := by
    rw [hcomp]
    exact RingHom.Finite.comp hφ (RingHom.Finite.of_surjective _ hsurj)
  exact RingHom.finite_algebraMap.mp hfin
end UpperTheory.V.CA

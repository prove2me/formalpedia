-- Prove2me | solution 1 for UpperTheory.MayerVietorisKummerChernClass.F5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T23:17:11.65946+00:00
-- url     : https://prove2.me/submissions/44dd45da-2dd1-484a-8783-db231f4bd7b1

import Definitions.hex_3c.hex_db.Def_Development_AutomorphicArithmetic_CupPullbacks_ConstCompSingle
import Definitions.hex_5c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRules
import Definitions.hex_e0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlueStatement
import Definitions.hex_21.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleToSheafifyLocallyBijectiveAndLiftStatement
import Definitions.hex_89.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafSectionsExactStatement
import Definitions.hex_12.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexBasicPropertiesStatement
import Definitions.hex_ef.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCochainEvEqOfNaturalStatement
import Definitions.hex_9d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexDifferentialValuesStatement
import Definitions.hex_93.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerClassOfUnitCocycleNaturalAdditiveStatement
import Definitions.hex_f7.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernClassTateTwistCocycleUniqueNaturalAddiStatement
import Definitions.hex_64.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerSequenceEtaleTateTwistStatement
import Definitions.hex_41.hex_e7.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_KummerCocycleMayerVietorisOfCover
import Theorems.hex_1c.hex_43.Thm_UpperTheory_MayerVietorisKummerChernClass_sep_root2
import Theorems.hex_38.hex_39.Thm_UpperTheory_MayerVietorisKummerChernClass_ev_res
import Theorems.hex_90.hex_96.Thm_UpperTheory_MayerVietorisKummerChernClass_unitsSimplexTwo_sub_initial
import Theorems.hex_39.hex_0c.Thm_UpperTheory_MayerVietorisKummerChernClass_unitsSimplex_three_face_eq_unitsSimplex_two
import Theorems.hex_56.hex_c1.Thm_UpperTheory_MayerVietorisKummerChernClass_lineUnit_unitsSimplexOne
import Theorems.hex_a9.hex_11.Thm_UpperTheory_MayerVietorisKummerChernClass_unitsSimplexTwo_restrict
import Theorems.hex_7a.hex_d8.Thm_GlobalTheory_EtC_CupSpec_ev_res
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Pbf
noncomputable section
open UpperTheory UpperTheory.MayerVietorisKummerChernClass
variable {q : ℕ} [NeZero q] {U : Scheme.{0}} (hq : IsUnit (q : Γ(U, ⊤)))
  (Z : Cocycle ((chains (ZMod q)).obj (EG q)) (res _ (tw q 1)) 2) (hZ : IsC q (fun _ x => lineUnit (pr q) x) Z.1)
  (a b c d : (Γ(U, ⊤))ˣ)
include hZ
namespace UpperTheory.MayerVietorisKummerChernClass
theorem _root_.solution {a' b' c' : (Γ(U, ⊤))ˣ} (h1 : a / b = b' / c') (h2 : b / c = a' / b') : G2 hq Z a b c = G2 hq Z a' b' c' := by
  refine sep_root2 q hq (a / b) (b / c) _ _ fun V g v w hv hw => ?_
  rw [ev_res, ev_res, unitsSimplexTwo_restrict, unitsSimplexTwo_restrict]
  have hV : IsUnit (q : Γ(V, ⊤)) := by simpa using hq.map g.appTop.hom
  have e1 := hZ.2.2 V (s3 hV (um g a) (um g b) (um g c)) v w
    (by rw [unitsSimplexTwo_sub_initial]; change _ = lineUnit (pr q) _; rw [lineUnit_unitsSimplexOne, ← map_div]; exact hv)
    (by rw [unitsSimplex_three_face_eq_unitsSimplex_two]; change _ = lineUnit (pr q) _; rw [lineUnit_unitsSimplexOne, ← map_div]; exact hw)
  have e2 := hZ.2.2 V (s3 hV (um g a') (um g b') (um g c')) w v
    (by rw [unitsSimplexTwo_sub_initial]; change _ = lineUnit (pr q) _; rw [lineUnit_unitsSimplexOne, ← map_div, ← h2]; exact hw)
    (by rw [unitsSimplex_three_face_eq_unitsSimplex_two]; change _ = lineUnit (pr q) _; rw [lineUnit_unitsSimplexOne, ← map_div, ← h1]; exact hv)
  refine e1.trans (Eq.trans ?_ e2.symm)
  rw [mul_comm, add_comm]
end UpperTheory.MayerVietorisKummerChernClass

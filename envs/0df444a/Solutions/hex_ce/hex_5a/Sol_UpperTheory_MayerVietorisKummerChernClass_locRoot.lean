-- Prove2me | solution 1 for UpperTheory.MayerVietorisKummerChernClass.locRoot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T23:12:45.935828+00:00
-- url     : https://prove2.me/submissions/8dc69f64-a4ad-446d-adea-ee89a608e4ae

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
import Theorems.hex_eb.hex_0a.Thm_UpperTheory_MayerVietorisKummerChernClass_unitSec_res
import Theorems.hex_42.hex_64.Thm_UpperTheory_MayerVietorisKummerChernClass_sec_zsmul
import Theorems.hex_17.hex_cf.Thm_UpperTheory_MayerVietorisKummerChernClass_unitSec_pow
import Theorems.hex_3b.hex_1d.Thm_GlobalTheory_EtC_ClsSpec_loc_mono
import Theorems.hex_77.hex_99.Thm_GlobalTheory_EtC_ClsSpec_loc_trans
import Theorems.hex_03.hex_b7.Thm_GlobalTheory_EtC_KummerSeq_unitSec_pow
import Theorems.hex_72.hex_ff.Thm_GlobalTheory_EtC_KummerSeq_unitSec_res
import Theorems.hex_36.hex_52.Thm_GlobalTheory_EtC_PrimLoc_loc_mono
import Theorems.hex_49.hex_c6.Thm_GlobalTheory_EtC_loc_mono
import Theorems.hex_e6.hex_db.Thm_GlobalTheory_EtC_loc_trans
import Theorems.hex_c4.hex_66.Thm_GlobalTheory_T_etaleToSheafify_locally_bijective_and_lift
import Theorems.hex_b2.hex_50.Thm_GlobalTheory_T_kummer_sequence_etale_tateTwist
import Theorems.hex_83.hex_16.Thm_GlobalTheory_TwSec_loc_mono
import Theorems.hex_f1.hex_ea.Thm_GlobalTheory_TwSec_loc_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Pbf
noncomputable section
open UpperTheory UpperTheory.MayerVietorisKummerChernClass
namespace UpperTheory.MayerVietorisKummerChernClass
theorem _root_.solution (q : ℕ) [NeZero q] {U : Scheme.{0}} (hq : IsUnit (q : Γ(U, ⊤))) (u : (Γ(U, ⊤))ˣ) :
    Loc U fun V g => ∃ v : (Γ(V, ⊤))ˣ, v ^ q = um g u := by
  obtain ⟨κ, -, -, -, -, h⟩ := GlobalTheory.T.kummer_sequence_etale_tateTwist q
  refine loc_trans U _ (loc_mono U _ _ (h U hq (unitSec u)) ?_)
  rintro V g ⟨c, hc⟩
  rw [sec_zsmul] at hc
  refine loc_trans V _ (loc_mono V _ _ ((GlobalTheory.T.etaleToSheafify_locally_bijective_and_lift ℤ (Scheme.Γ ⋙ unitsF)).1 V c) ?_)
  rintro W k ⟨x, hx⟩
  obtain ⟨x⟩ := x
  obtain ⟨v, hv⟩ : ∃ v : (Γ(W, ⊤))ˣ, x = Additive.ofMul v := ⟨Additive.toMul x, rfl⟩
  have e1 : unitSec (v ^ q) = unitSec (um k (um g u)) := by
    rw [← unitSec_pow, ← unitSec_res, ← unitSec_res, ← hc]
    have hx' : unitSec v = Sec.res k c :=
      (congrArg (fun z => ((toSheafify Scheme.etaleTopology (Scheme.Γ ⋙ unitsF)).app (op W)).hom (ULift.up z)) hv).symm.trans hx
    rw [hx']
    exact (map_zsmul (Gm.obj.map k.op).hom (q : ℤ) c).symm
  let P : Scheme.{0}ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} ℤ) := Scheme.Γ ⋙ unitsF
  let a : P.obj (op W) := ULift.up (Additive.ofMul (v ^ q))
  let b : P.obj (op W) := ULift.up (Additive.ofMul (um k (um g u)))
  have hab : ((toSheafify Scheme.etaleTopology P).app (op W)).hom (a - b) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact e1
  refine loc_mono W _ _ ((GlobalTheory.T.etaleToSheafify_locally_bijective_and_lift ℤ P).2.1 W (a - b) hab) ?_
  intro Y m hm
  refine ⟨um m v, ?_⟩
  rw [map_sub, sub_eq_zero] at hm
  have h2 : um m (v ^ q) = um m (um k (um g u)) := congrArg (fun z : P.obj (op Y) => Additive.toMul z.down) hm
  exact (map_pow (um m) v q).symm.trans (h2.trans (by rw [← um_comp, ← um_comp]))
end UpperTheory.MayerVietorisKummerChernClass

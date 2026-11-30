-- Prove2me | solution 1 for GlobalTheory.EtC.ClsSpec.resGen_zero_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:11:45.444512+00:00
-- url     : https://prove2.me/submissions/088a3479-b954-4ce7-8fe4-11c1652736e4

import Mathlib
import Definitions.hex_36.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullHlComp
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRulesStatement
import Definitions.hex_e0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlueStatement
import Definitions.hex_12.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexBasicPropertiesStatement
import Definitions.hex_ef.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCochainEvEqOfNaturalStatement
import Definitions.hex_9d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexDifferentialValuesStatement
import Definitions.hex_ed.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPrimitiveRootAndRootsOfUnityStatement
import Definitions.hex_25.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleCocycleFirstChernClassTateTwist
import Theorems.hex_3b.hex_1d.Thm_GlobalTheory_EtC_ClsSpec_loc_mono
import Theorems.hex_e3.hex_af.Thm_GlobalTheory_EtC_ClsSpec_sep
import Theorems.hex_87.hex_4d.Thm_GlobalTheory_EtC_ClsSpec_res_resGen
import Theorems.hex_ab.hex_fc.Thm_GlobalTheory_EtC_ClsSpec_resGen_zero_pow
import Theorems.hex_36.hex_52.Thm_GlobalTheory_EtC_PrimLoc_loc_mono
import Theorems.hex_49.hex_c6.Thm_GlobalTheory_EtC_loc_mono
import Theorems.hex_bb.hex_df.Thm_GlobalTheory_T_etaleLocal_primitiveRoot_and_roots_of_unity


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.EtC
open GlobalTheory.EtC.ClsSpec
variable {R : Type} [CommRing R]
namespace GlobalTheory.EtC.ClsSpec
theorem _root_.solution {q : ℕ} [NeZero q] {U : Scheme.{0}} (ζ ξ : Prim q Γ(U, ⊤)) : resGen 0 ξ = resGen 0 ζ := by
  refine sep (loc_mono ((GlobalTheory.T.etaleLocal_primitiveRoot_and_roots_of_unity q U).2.1 ζ ξ) ?_)
  rintro V g ⟨a, ha⟩
  rw [res_resGen, res_resGen]
  exact resGen_zero_pow _ _ a ha
end GlobalTheory.EtC.ClsSpec

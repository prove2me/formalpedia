-- Prove2me | solution 1 for GlobalTheory.EtC.CupGen.factor_cochain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T00:40:23.537578+00:00
-- url     : https://prove2.me/submissions/3055eb78-f58d-4a76-a3d3-8d29efd3d75f

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_25.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleCocycleFirstChernClassTateTwist
import Definitions.hex_31.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupEqClassOfIsAWStatement
import Definitions.hex_de.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistUnitClassRootClassSpecStatement
import Definitions.hex_83.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistResolutionPairingSpecAndCupUniqueStatement
import Definitions.hex_d6.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistResolutionMapExistsUniqueHomotopyStatement
import Definitions.hex_bb.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSuppSub
import Definitions.hex_89.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafSectionsExactStatement
import Definitions.hex_3c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeZeroSectionClassPropertiesStatement
import Definitions.hex_29.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyPullbackPushforwardFunctorial
import Definitions.hex_9c.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupportedSectionsTateTwistResolutionStatement
import Definitions.hex_fc.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitSectionMultiplicationChainMapStatement
import Definitions.hex_af.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCupUnitAndPrimitiveRootClasses
import Theorems.hex_9c.hex_8e.Thm_GlobalTheory_EtC_ClsSpec_res_map
import Theorems.hex_f4.hex_e7.Thm_GlobalTheory_EtC_Sec_res_map
import Theorems.hex_43.hex_6f.Thm_GlobalTheory_EtC_TensUniv_res_map
import Theorems.hex_3d.hex_61.Thm_GlobalTheory_EtC_TwMulSurj_res_map
import Theorems.hex_3d.hex_2b.Thm_GlobalTheory_T_etaleCochainEvalOnSimplex_basic_properties
import Theorems.hex_10.hex_95.Thm_P2M_GlobalTheory_T_exists_cochain_ev_eq_of_natural__79c43b75bf58


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.CupGen
open ClsSpec
namespace GlobalTheory.EtC.CupGen
theorem _root_.solution {R : Type} [CommRing R] {E : Spc} {D C : Cx R} (ι : D ⟶ C)
    (hinj : ∀ n U, Function.Injective (Sec.map (ι.f n) (U := U))) {n : ℤ} (β : Cochain ((chains R).obj E) C n)
    (hβ : ∀ p s h U x, ∃ b, Sec.map (ι.f s) b = ev β p s h U x) :
    ∃ β' : Cochain ((chains R).obj E) D n, β'.comp (Cochain.ofHom ι) (add_zero n) = β := by
  choose b hb using hβ
  obtain ⟨β', hβ'⟩ := GlobalTheory.T.exists_cochain_ev_eq_of_natural' R (E := E) (I := D) (n := n) b (fun p s h V U g x => by
    apply hinj
    rw [← res_map, hb, hb, (GlobalTheory.T.etaleCochainEvalOnSimplex_basic_properties R).2.1])
  refine ⟨β', (GlobalTheory.T.etaleCochainEvalOnSimplex_basic_properties R).2.2.1 _ _ fun p s h U x => ?_⟩
  rw [(GlobalTheory.T.etaleCochainEvalOnSimplex_basic_properties R).2.2.2.2, hβ', hb]
end GlobalTheory.EtC.CupGen

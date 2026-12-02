-- Prove2me | solution 1 for GlobalTheory.EtC.hyp_spec_coAug_of_etFF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T16:48:31.444399+00:00
-- url     : https://prove2.me/submissions/be09901e-63e5-46fc-8067-3501f785a08a

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_21.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleFaithfullyFlatRingHomBasicProperties
import Definitions.hex_df.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallySurjectiveEtaleSectionBaseChange
import Definitions.hex_98.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechConerveChainsQuasiIsoOfLocallySurjectiveStatement
import Definitions.hex_a2.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechConerveResolutionOfEtaleFaithfullyFlat
import Theorems.hex_0c.hex_86.Thm_GlobalTheory_EtC_preservesColimitsOfShape_spec_yoneda
import Theorems.hex_04.hex_da.Thm_GlobalTheory_EtC_etFF_basic
import Theorems.hex_79.hex_0c.Thm_GlobalTheory_EtC_locallySurjective_etale_section_baseChange
import Theorems.hex_57.hex_af.Thm_GlobalTheory_T_cechConerve_chains_quasiIso_of_locallySurjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC
namespace GlobalTheory.EtC
theorem _root_.solution : ∀ (R : Type) [CommRing R] (A B : CommRingCat.{0}) (g : A ⟶ B), EtFF g → Hyp R (Scheme.Spec.rightOp ⋙ sch.op) (coAug g) := by
  intro R _ A B g hg k
  obtain ⟨h1, h2⟩ := (etFF_basic.2.1 A B g).1 hg
  exact GlobalTheory.T.cechConerve_chains_quasiIso_of_locallySurjective R CommRingCat.{0} (Scheme.Spec.{0}.rightOp ⋙ (yoneda (C := Scheme.{0})).op)
    (fun n => preservesColimitsOfShape_spec_yoneda _) A B g
    (locallySurjective_etale_section_baseChange.1 _ _ (Spec.map g) h1 h2)
end GlobalTheory.EtC

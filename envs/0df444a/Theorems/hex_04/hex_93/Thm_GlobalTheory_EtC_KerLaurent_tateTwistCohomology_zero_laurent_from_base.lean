-- Prove2me | Theorems.hex_04.hex_93.Thm_GlobalTheory_EtC_KerLaurent_tateTwistCohomology_zero_laurent_from_base
-- name    : GlobalTheory.EtC.KerLaurent.tateTwistCohomology_zero_laurent_from_base
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T15:16:02.439582+00:00
-- url     : https://prove2.me/theorems/04933533-7a7e-5bd6-80ef-6619ff084f1b
-- title:
--   Ker Laurent: tate Twist Cohomology zero laurent from base
-- statement:
--   The Ker Laurent construction uses the tate Twist Cohomology zero laurent from base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModulusCharacterUnitActionProduct.lean#L236-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModulusCharacterUnitActionProduct.lean#L236-L239

import Mathlib
import Definitions.hex_e3.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullSpMapComp
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentMapIsIntegral
import Definitions.hex_8e.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSurjectionCechDescentTateTwist
import Definitions.hex_d6.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyNegativeVanishingDegreeZeroStatement
import Definitions.hex_44.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimplicialCochainClassesBasicPropertiesStatement
import Definitions.hex_7f.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyOneCechCocycleOfPullbackZeroStatement
import Definitions.hex_da.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimplicialCochainCoboundaryOfClassZeroStatement
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_f1.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecWidePushoutIsoWidePullbackYonedaStatement
import Definitions.hex_e4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCohomologyZeroLaurentSurjectiveStatement
import Definitions.hex_3f.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulusCharacterUnitActionProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC Simplicial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.KerLaurent
variable (A A' : Type) [CommRing A] [CommRing A'] [Algebra A A']

theorem GlobalTheory.EtC.KerLaurent.tateTwistCohomology_zero_laurent_from_base (q : ℕ) [NeZero q] (T : Type) [CommRing T] (hq : IsUnit (q : T)) (i : ℤ)
    (y : Ht q (sp (LaurentPolynomial T)) 0 i) :
    ∃ z : Ht q (sp T) 0 i, pull _ (spMap (LaurentPolynomial.C : T →+* LaurentPolynomial T)) _ 0 z = y := by sorry

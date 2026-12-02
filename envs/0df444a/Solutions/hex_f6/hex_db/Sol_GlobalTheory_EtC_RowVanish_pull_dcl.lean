-- Prove2me | solution 1 for GlobalTheory.EtC.RowVanish.pull_dcl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T15:02:17.59894+00:00
-- url     : https://prove2.me/submissions/fb9118bf-aa18-446e-9318-8530879e2c65

import Mathlib
import Definitions.hex_39.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentVarUnit
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentMapIsIntegral
import Definitions.hex_c4.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimplicialCochainClassesBasicProperties
import Definitions.hex_06.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiscreteSpaceCocycleVanishingPos
import Definitions.hex_7b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CohomologyComplexOfSheafCocycleClassProperties
import Definitions.hex_27.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafBasicProperti
import Definitions.hex_2b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSpaceCohomologyEqZeroOfSimplicialRowExact
import Theorems.hex_ab.hex_01.Thm_GlobalTheory_EtC_ClsBasic_chainsXIso_nat
import Theorems.hex_40.hex_35.Thm_GlobalTheory_EtC_ClsBasic_ofHom_comp_single


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial CochainComplex CochainComplex.HomComplex GlobalTheory.EtC GlobalTheory.EtC.GmStep
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.RowVanish
open GlobalTheory.EtC.ClsBasic GlobalTheory.EtC.HCElements
variable {R : Type} [CommRing R] {F : Shv R}
namespace GlobalTheory.EtC.RowVanish
theorem _root_.solution {P P' : PSh} (f : P ⟶ P') (m : ℤ) (t : (free R).obj P' ⟶ (res R F).X m) (ht) (h) :
    pull R (disc.map f) F m (dcl P' m t ht) = dcl P m ((free R).map f ≫ t) h := by
  change CohomologyClass.mk (zcomp (Cocycle.ofHom ((chains R).map (disc.map f))) (dcoc P' m t ht) (zero_add m)) = _
  congr 1
  refine Cocycle.ext ?_
  change (Cochain.ofHom ((chains R).map (disc.map f))).comp (Cochain.single _ m) (zero_add m) = Cochain.single _ m
  rw [ofHom_comp_single, ← Category.assoc, chainsXIso_nat (disc.map f) 0, Category.assoc]
  rfl
end GlobalTheory.EtC.RowVanish

-- Prove2me | Theorems.hex_41.hex_b3.Thm_GlobalTheory_EtC_ResBasic_aug_comm
-- name    : GlobalTheory.EtC.ResBasic.aug_comm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T10:24:44.064429+00:00
-- url     : https://prove2.me/theorems/41b3bc6c-8b57-568e-b6da-54d915e16c6e
-- title:
--   Res Basic: aug comm
-- statement:
--   The Res Basic construction uses the aug comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChosenInjectiveResolutionEtaleSheafBasicProperti.lean#L9-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChosenInjectiveResolutionEtaleSheafBasicProperti.lean#L9-L16

import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_27.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafBasicProperti
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.ResBasic
variable {C : Type*} [Category C] [Abelian C] {X : C} (I : InjectiveResolution X)

theorem GlobalTheory.EtC.ResBasic.aug_comm : ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X).inv ≫ I.ι'.f 0) ≫
    (I.cochainComplexXIso 0 0 rfl).hom =
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 X).inv ≫ I.ι.f 0 := by sorry

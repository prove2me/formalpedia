-- Prove2me | Theorems.hex_15.hex_86.Thm_GlobalTheory_EtC_TensFlat_tres_rTensor
-- name    : GlobalTheory.EtC.TensFlat.tres_rTensor
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:46:06.367429+00:00
-- url     : https://prove2.me/theorems/1586ae84-15ac-53ec-b391-59535b108524
-- title:
--   Tens Flat: tres r Tensor
-- statement:
--   The Tens Flat construction uses the tres r Tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorFlatEtaleSheafPreservesLocalExactness.lean#L35-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorFlatEtaleSheafPreservesLocalExactness.lean#L35-L42

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_5c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRules
import Definitions.hex_4c.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionwiseTensorPresheafLocallyBijectiveStatement
import Definitions.hex_d0.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorFlatEtaleSheafPreservesLocalExactness
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC
open GlobalTheory.EtC.TensFlat
variable {R : Type} [CommRing R]

theorem GlobalTheory.EtC.TensFlat.tres_rTensor {X Z : Scheme.{0}ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} R)} (Y : Scheme.{0}ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} R))
    (ψ : X ⟶ Z) {V U : Scheme.{0}} (k : V ⟶ U) (x : TensorProduct (ULift.{1} R) (X.obj (op U)) (Y.obj (op U))) :
    TensorProduct.map (Z.map k.op).hom (Y.map k.op).hom (LinearMap.rTensor _ (ψ.app (op U)).hom x) =
      LinearMap.rTensor _ (ψ.app (op V)).hom (TensorProduct.map (X.map k.op).hom (Y.map k.op).hom x) := by sorry

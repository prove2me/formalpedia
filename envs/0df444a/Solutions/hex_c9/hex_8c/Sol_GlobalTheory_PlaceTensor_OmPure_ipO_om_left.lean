-- Prove2me | solution 1 for GlobalTheory.PlaceTensor.OmPure.ipO_om_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:16:47.661516+00:00
-- url     : https://prove2.me/submissions/28e3471c-757d-4b3a-a2be-3ce421e0c032

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_99.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralMulConjSelf
import Definitions.hex_ee.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisThetaLaws
import Definitions.hex_ec.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicUnitaryComponentAtPlaceLawsStatement
import Definitions.hex_49.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalFactorStableUnitaryGroupsAtPlaceStatement
import Definitions.hex_3e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergOperatorPureTensorPlaceByPlaceStatement
import Definitions.hex_82.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PureTensorInnerProductEqFinprodLocalInnerProductStatement
import Definitions.hex_3f.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepresentationPlaceByPlaceOnPureTensors
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_51.hex_2b.Thm_GlobalTheory_WeilInner_om_inner


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PlaceTensor GlobalTheory.PlaceTensor.OmPure
namespace GlobalTheory.PlaceTensor.OmPure
theorem _root_.solution {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D} {χS χT : (AE D)ˣ →* Circle} {om : OmT S T}
    (hW : IsWeilDatumO ψ S T χS χT om) {μ : Measure (WO S T)} {𝓕 : Set (WO S T)} (hμ : IsCovolOne (ratL T S) μ 𝓕)
    (g : GA D S) (h : GA D T) {f f' : WO S T → ℂ} (hf : IsThetaFunO ψ S T f) (hf' : IsThetaFunO ψ S T f') :
    ipO μ 𝓕 (om (g, h) f) f' = ipO μ 𝓕 f (om (g⁻¹, h⁻¹) f') := by
  have e : om (g, h) (om (g⁻¹, h⁻¹) f') = f' := by
    rw [← Module.End.mul_apply, ← map_mul, Prod.mk_mul_mk, mul_inv_cancel, mul_inv_cancel, Prod.mk_one_one, map_one,
      Module.End.one_apply]
  have k : ipO μ 𝓕 (om (g, h) f) (om (g, h) (om (g⁻¹, h⁻¹) f')) = ipO μ 𝓕 f (om (g⁻¹, h⁻¹) f') :=
    GlobalTheory.WeilInner.om_inner D ψ S T χS χT om hW μ 𝓕 hμ (g, h) f _ hf (hW.om_pres _ _ hf')
  rwa [e] at k
end GlobalTheory.PlaceTensor.OmPure

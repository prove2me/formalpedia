-- Prove2me | solution 1 for GlobalTheory.DelEps.GaussBridge.inv_mul_mem_of_sub_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:04:35.101677+00:00
-- url     : https://prove2.me/submissions/dd6a3111-81c0-45ae-b214-6077b8aad25b

import Mathlib
import Definitions.hex_06.hex_57.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsRealisesNeOne
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Langlands
import Definitions.hex_19.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsTateEpsTateEpsAndNeZero
import Definitions.hex_11.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalFieldTwoVocabulariesDictionary
import Definitions.hex_47.hex_0e.Def_GroundTheory_LocalFields_LocalZetaGauss
import Definitions.hex_21.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EpsilonFactorsAtOneHalf
import Theorems.hex_aa.hex_9b.Thm_GlobalTheory_DelEps_GaussBridge_ord_inv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_73.hex_b1.Thm_GlobalTheory_LocLanglands_IsTateEps_ne_zero
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_62.hex_66.Thm_GroundTheory_LocalField_mul_mem_valBall


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.DelEps GlobalTheory.DelGlob
open GroundTheory.Global (HeckeCharacter localAdelicChar)
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped Pointwise
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.DelEps GlobalTheory.DelEps.GaussBridge
open GroundTheory.LocalField (valBall unitFiltrationUnits addCharConductor quasiCharConductor
  IsUnramifiedChar unifUnit unitsModRep unitsModFiltration unitsModCoset gaussSum)
local notation "ordF" => GroundTheory.LocalField.ord
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.DelEps.GaussBridge
theorem _root_.solution {a : ℕ} (ha : 1 ≤ a) {y z : Fˣ} {m : ℤ} (hy : ordF (y : F) = m)
    (h : (z : F) - y ∈ valBall F (m + a)) : y⁻¹ * z ∈ unitFiltrationUnits F a := by
  rw [GroundTheory.LocalField.mem_unitFiltrationUnits_iff_valBall ha]
  have hyi : ((y⁻¹ : Fˣ) : F) ∈ valBall F (-m) := by
    rw [GroundTheory.LocalField.mem_valBall_iff_le_ord (y⁻¹).ne_zero, ord_inv, hy]
  have := GroundTheory.LocalField.mul_mem_valBall hyi h
  rw [show -m + (m + (a : ℤ)) = a by ring] at this
  convert this using 1
  rw [Units.val_mul, mul_sub, Units.inv_mul]
end GlobalTheory.DelEps.GaussBridge

-- Prove2me | solution 1 for GlobalTheory.Mem.ReadEx.map_toIdl_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:56:39.237162+00:00
-- url     : https://prove2.me/submissions/0ab8e61b-abca-411b-856f-ce5c224db572

import Mathlib
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_f1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitOpenAndCongrOpen
import Definitions.hex_2a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleCharacterTrivialOnLocalUnits
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_da.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProdInfMulFinPart
import Definitions.hex_af.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqOfMapEq
import Definitions.hex_83.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfCongSet
import Theorems.hex_9e.hex_cc.Thm_GlobalTheory_Mem_ReadEx_mem_intU_iff
import Theorems.hex_ad.hex_71.Thm_GlobalTheory_Mem_LocTriv_eq_one_of_local


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2
open Formalism.L2.DIV (AfE RInt congN congU intU suppAt inertAt wildAt ratId idF GoodPl)
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.ReadEx
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.Mem.ReadEx
theorem _root_.solution {ξ : HChar E} (ht : ∀ P, ξ.TameAt P) {y : (AfE F E)ˣ} (hy : y ∈ intU F E)
    (h : ∀ P, ¬ ξ.UnrAt P → Valued.v (evP F P (y - 1)) ≤ WithZero.exp (-((1 : ℕ) : ℤ))) : ξ.1 (toIdl F E y) = 1 := by
  have hu := (mem_intU_iff y).1 hy
  refine LocTriv.eq_one_of_local E ξ.1 ξ.2.1 _ hu (fun _ => rfl) fun P x hx => ?_
  have hx1 : IsUnitAt P x := by
    unfold IsUnitAt
    rw [hx]
    exact hu P
  by_cases hP : ξ.UnrAt P
  · exact hP x hx1
  · refine ht P x hx1 ?_
    have h1 := h P hP
    rw [map_sub, map_one] at h1
    rw [hx]
    exact h1
end GlobalTheory.Mem.ReadEx

-- Prove2me | solution 1 for GlobalTheory.Mem.ReadEx.mem_congU_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:47:32.813389+00:00
-- url     : https://prove2.me/submissions/c537365a-8d34-41b3-a3e3-adcab5b91264

import Mathlib
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_f1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitOpenAndCongrOpen
import Definitions.hex_2a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleCharacterTrivialOnLocalUnits
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_da.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProdInfMulFinPart
import Definitions.hex_af.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqOfMapEq
import Definitions.hex_83.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfCongSet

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
theorem _root_.solution (I : Ideal (RInt F E)) (y : (AfE F E)ˣ) :
    y ∈ congU F E I ↔ y ∈ intU F E ∧ ∃ z ∈ I, (z : AfE F E) = y - 1 := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨(u : RInt F E).2, ((u⁻¹ : (RInt F E)ˣ) : RInt F E).2⟩, _, (Formalism.L2.DIV.mem_kerRed I u).1 hu, rfl⟩
  · rintro ⟨⟨h1, h2⟩, z, hz, e⟩
    refine ⟨⟨⟨_, h1⟩, ⟨_, h2⟩, Subtype.ext y.mul_inv, Subtype.ext y.inv_mul⟩,
      (Formalism.L2.DIV.mem_kerRed I _).2 ?_, Units.ext rfl⟩
    convert hz using 1
    exact Subtype.ext e.symm
end GlobalTheory.Mem.ReadEx

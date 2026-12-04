-- Prove2me | solution 1 for GlobalTheory.FinAdIdent.exists_away
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:58:40.438753+00:00
-- url     : https://prove2.me/submissions/a6f7a4ba-6a4f-4871-92a8-3ce04bccc185

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_a4.hex_79.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_IsometryCarriesCharacter
import Definitions.hex_d7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralChangeBaseFrameOrthonormal
import Definitions.hex_6c.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicUnitaryGroupIso
import Definitions.hex_7d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCompatFiniteIsometry
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExist
import Definitions.hex_dc.hex_12.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SquarePairGluing_ExistsDenLe
import Definitions.hex_d1.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryPart
import Definitions.hex_de.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIdempotentMulNatPowOfMul
import Theorems.hex_78.hex_de.Thm_GlobalTheory_FinAdIdent_inv_nat_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.IndefR.Lev Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV GlobalTheory.IndefiniteRowSideFullHecke.IsometryCarriesCharacter
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinAdIdent
variable {D : D7}
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.FinAdIdent
theorem _root_.solution (S : Finset (HeightOneSpectrum (𝓞 F))) (N : ℕ) (hS : ∀ v : HeightOneSpectrum (𝓞 F), (N : 𝓞 F) ∈ v.asIdeal → v ∈ S) :
    ∃ f u : Af F, u ∈ Formalism.MainNotions.StandardLattice.intAf F ∧ u * N = f ∧ f * f = f ∧ ∀ v ∉ S, evalV F v f = 1 := by
  classical
  have hi : ∀ v : HeightOneSpectrum (𝓞 F),
      (if v ∈ S then 0 else (N : v.adicCompletion F)⁻¹) ∈ v.adicCompletionIntegers F := by
    intro v
    split_ifs with hv
    · exact zero_mem _
    · exact (inv_nat_mem v fun h => hv (hS v h)).2
  obtain ⟨u, hu⟩ : ∃ u : Af F, ∀ v, evalV F v u = if v ∈ S then 0 else (N : v.adicCompletion F)⁻¹ :=
    ⟨⟨fun v => if v ∈ S then 0 else (N : v.adicCompletion F)⁻¹, Filter.Eventually.of_forall hi⟩, fun _ => rfl⟩
  have e : ∀ v ∉ S, evalV F v (u * N) = 1 := fun v hv => by
    rw [map_mul, hu, if_neg hv, map_natCast, inv_mul_cancel₀ (inv_nat_mem v fun h => hv (hS v h)).1]
  refine ⟨u * N, u, fun v => by rw [hu]; exact hi v, rfl, FiniteAdeleRing.ext _ fun v => ?_, e⟩
  show evalV F v (u * N * (u * N)) = evalV F v (u * N)
  rw [map_mul]
  by_cases hv : v ∈ S
  · rw [map_mul, hu, if_pos hv, zero_mul, zero_mul]
  · rw [e v hv, one_mul]
end GlobalTheory.FinAdIdent

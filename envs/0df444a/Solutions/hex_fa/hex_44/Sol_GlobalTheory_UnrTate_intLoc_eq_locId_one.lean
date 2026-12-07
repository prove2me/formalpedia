-- Prove2me | solution 1 for GlobalTheory.UnrTate.intLoc_eq_locId_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:28:36.430134+00:00
-- url     : https://prove2.me/submissions/1401b8dd-7264-48c2-a618-fdbfbc848388

import Mathlib
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_09.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MemConfTOfDetNeZero
import Definitions.hex_44.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IdeleCharacterEqOneIntegralUnitsUnramifiedAdelic
import Definitions.hex_c7.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlacesAboveAndNontrivialAbs
import Definitions.hex_0d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValAtOfUnder
import Definitions.hex_91.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalIdealCountLeOrderStatement
import Definitions.hex_03.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLocalIdealOfCountLeOrderStatement
import Definitions.hex_c9.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsEvEqProdNormZpowStatement
import Definitions.hex_6c.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOrderExistsUnitsStatement
import Definitions.hex_c0.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralIndicatorGeometricStatement
import Definitions.hex_b7.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitIndicatorIntegralValue
import Theorems.hex_5e.hex_00.Thm_Formalism_L2_DIV_LiftTest_mem_one_iff
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_93.hex_84.Thm_GlobalTheory_TauLat_mem_one_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnrEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
open scoped GlobalTheory.VacAny
open GlobalTheory GlobalTheory.UnrTate
open Formalism.L2.Host (aboveF finite_aboveF)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
omit [NumberField E]
namespace GlobalTheory.UnrTate
theorem _root_.solution (v : Pl F) :
    ((intLoc F E v : Subring (Fv F v ⊗[F] E)) : Set (Fv F v ⊗[F] E)) =
      (GlobalTheory.SnMass.locId v (1 : FractionalIdeal (𝓞 E)⁰ E) : Set (Fv F v ⊗[F] E)) := by
  have e : {z : Fv F v ⊗[F] E | ∃ a ∈ v.adicCompletionIntegers F, ∃ x : 𝓞 E, z = a ⊗ₜ[F] (x : E)} =
      {y | ∃ c ∈ v.adicCompletionIntegers F, ∃ x ∈ (1 : FractionalIdeal (𝓞 E)⁰ E), y = c ⊗ₜ[F] x} := by
    ext z
    constructor
    · rintro ⟨a, ha, x, rfl⟩
      exact ⟨a, ha, _, (FractionalIdeal.mem_one_iff _).2 ⟨x, rfl⟩, rfl⟩
    · rintro ⟨c, hc, x, hx, rfl⟩
      obtain ⟨x', rfl⟩ := (FractionalIdeal.mem_one_iff _).1 hx
      exact ⟨c, hc, x', rfl⟩
  change ((AddSubgroup.closure _ : AddSubgroup (Fv F v ⊗[F] E)) : Set (Fv F v ⊗[F] E)) = _
  rw [e]
  rfl
end GlobalTheory.UnrTate

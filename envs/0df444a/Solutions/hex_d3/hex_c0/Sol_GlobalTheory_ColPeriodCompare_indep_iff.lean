-- Prove2me | solution 1 for GlobalTheory.ColPeriodCompare.indep_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:14:44.973987+00:00
-- url     : https://prove2.me/submissions/bd810618-9520-4718-b09d-1db5cfbfc7b6

import Mathlib
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_7e.hex_71.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_BadPrimesPeriodBound
import Definitions.hex_10.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_ColumnAvoidanceConditions
import Definitions.hex_3e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsDefiniteLaws
import Definitions.hex_dd.hex_31.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChainCompatibleTwistTransport
import Definitions.hex_64.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChainWideTwistTransport

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ColPeriodCompare
open NumberField IsDedekindDomain
namespace GlobalTheory.ColPeriodCompare
theorem _root_.solution {K C M N : Type} [Field K] [Field C] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module C N] (j : M → N) :
    (∀ s : Finset M, LinearIndependent K (fun x : s => (x : M)) → LinearIndependent C (fun x : s => j x)) ↔
      ∀ (n : ℕ) (v : Fin n → M), LinearIndependent K v → LinearIndependent C (fun a => j (v a)) := by
  classical
  constructor
  · intro h n v hv
    let e : Fin n → (Finset.univ.image v : Finset M) := fun a => ⟨v a, Finset.mem_image_of_mem v (Finset.mem_univ a)⟩
    have he : Function.Bijective e := by
      refine ⟨fun a b hab => hv.injective (congrArg Subtype.val hab), fun x => ?_⟩
      obtain ⟨a, -, ha⟩ := Finset.mem_image.1 x.2
      exact ⟨a, Subtype.ext ha⟩
    have h1 := h (Finset.univ.image v) ((linearIndependent_equiv (Equiv.ofBijective e he)).1 hv)
    exact h1.comp e he.1
  · intro h s hs
    have h1 := h _ _ (hs.comp s.equivFin.symm s.equivFin.symm.injective)
    exact (linearIndependent_equiv s.equivFin.symm).1 h1
end GlobalTheory.ColPeriodCompare

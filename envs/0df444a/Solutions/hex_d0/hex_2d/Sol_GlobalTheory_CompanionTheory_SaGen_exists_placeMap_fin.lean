-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SaGen.exists_placeMap_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:52:37.06482+00:00
-- url     : https://prove2.me/submissions/ba2c53a9-6d7a-4918-9cae-bca26bdf5497

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_0b.hex_ae.Def_GroundTheory_GlobalFields_LocalAtPlace
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_36.hex_28.Thm_GlobalTheory_Published_StrongApprox_evalV_single_ne
import Theorems.hex_fe.hex_7d.Thm_GlobalTheory_Published_StrongApprox_evalV_single_same


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.SaGen
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) :
    ∃ (K : Type) (_ : NontriviallyNormedField K) (_ : ProperSpace K) (_ : Algebra F K) (P : PlaceMap F K),
      IsPlacesIdem ∅ {v} (P.inj 1) := by
  letI nn : NontriviallyNormedField (v.adicCompletion F) := Valued.toNontriviallyNormedField _ _
  haveI pr : ProperSpace (v.adicCompletion F) :=
    ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace (v.adicCompletion F)
  refine ⟨v.adicCompletion F, nn, pr, inferInstance, placeMapFin v, ?_, ?_, ?_, ?_⟩
  · intro w hw
    exact absurd hw (Finset.notMem_empty w)
  · intro w _
    rfl
  · intro u hu
    rw [Finset.mem_singleton.1 hu]
    exact StrongApprox.evalV_single_same v 1
  · intro u hu
    exact StrongApprox.evalV_single_ne (fun h => hu (Finset.mem_singleton.2 h)) 1
end GlobalTheory.CompanionTheory.SaGen

-- Prove2me | solution 1 for GlobalTheory.BasePoint.crt_places
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T18:22:22.66872+00:00
-- url     : https://prove2.me/submissions/8f2ed3a6-8bba-4a5b-a0d5-ef27a2e1d6fa

import Mathlib
import Definitions.hex_4d.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelPlaceDatumOverNumberField
import Definitions.hex_66.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIsometrySignFirst
import Definitions.hex_55.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNonvanishingFiniteDatumDefiniteLift
import Definitions.hex_fc.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeEmbeddingIdealLevel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.BasePoint
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj GlobalTheory.LevelDatum
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.BasePoint
theorem _root_.solution {E : Type} [Field E] [NumberField E] (P : Finset (Pl E)) (t : ∀ PP : Pl E, kP PP) :
    ∃ c : 𝓞 E, ∀ PP ∈ P, Ideal.Quotient.mk PP.asIdeal c = t PP := by
  obtain ⟨c, hc⟩ := Ideal.pi_quotient_surjective (I := fun PP : P => PP.1.asIdeal)
    (fun x y hxy => HeightOneSpectrum.isCoprime_of_ne _ _ fun h => hxy (Subtype.ext h)) fun PP => t PP.1
  exact ⟨c, fun PP h => hc ⟨PP, h⟩⟩
end GlobalTheory.BasePoint

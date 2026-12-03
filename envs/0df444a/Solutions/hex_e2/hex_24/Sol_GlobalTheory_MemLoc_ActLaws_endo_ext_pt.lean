-- Prove2me | solution 1 for GlobalTheory.MemLoc.ActLaws.endo_ext_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:38:24.355824+00:00
-- url     : https://prove2.me/submissions/ca8cfd01-32ba-4870-ba80-a81fddc13485

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_dc.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PadicIntHomUnique
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_b3.hex_24.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisLoc
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_a3.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodRingsGaloisActionLawsFrobeniusComm
import Theorems.hex_de.hex_75.Thm_GlobalTheory_MemLoc_ActLaws_hom_ext_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.ActLaws
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
namespace GlobalTheory.MemLoc.ActLaws
theorem _root_.solution {A : Type} [CommRing A] (I : Ideal R) (hI : I.FG) (i : R →+* A) (e : A ≃+* AdicCompletion I R)
    (he : ∀ r, e (i r) = algebraMap R (AdicCompletion I R) r) (f : R →+* R) (hf : I ≤ I.comap f)
    (φ ψ : A →+* A) (hφ : ∀ r, φ (i r) = i (f r)) (hψ : ∀ r, ψ (i r) = i (f r)) (x : A) : φ x = ψ x := by
  have hs : ∀ r, e.symm (algebraMap R (AdicCompletion I R) r) = i r := fun r => by
    rw [← he, RingEquiv.symm_apply_apply]
  have h := hom_ext_pt I hI I f hf (e.toRingHom.comp (φ.comp e.symm.toRingHom))
    (e.toRingHom.comp (ψ.comp e.symm.toRingHom))
    (fun r => by
      change e (φ (e.symm _)) = _
      rw [hs, hφ, he])
    (fun r => by
      change e (ψ (e.symm _)) = _
      rw [hs, hψ, he]) (e x)
  change e (φ (e.symm (e x))) = e (ψ (e.symm (e x))) at h
  rw [RingEquiv.symm_apply_apply] at h
  exact e.injective h
end GlobalTheory.MemLoc.ActLaws

-- Prove2me | solution 1 for GlobalTheory.MemLoc.ActLaws.hom_ext_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T08:37:04.020763+00:00
-- url     : https://prove2.me/submissions/92ab89dc-9ca6-4b2c-98f2-f4525a851579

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
import Theorems.hex_ad.hex_09.Thm_P2M_GlobalTheory_MemLoc_ActLaws_eval__hom_pt_639215f972d8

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
theorem _root_.solution (I : Ideal R) (hI : I.FG) (K : Ideal S) (f : R →+* S) (hf : I ≤ K.comap f)
    (φ ψ : AdicCompletion I R →+* AdicCompletion K S)
    (hφ : ∀ r, φ (algebraMap R (AdicCompletion I R) r) = algebraMap S (AdicCompletion K S) (f r))
    (hψ : ∀ r, ψ (algebraMap R (AdicCompletion I R) r) = algebraMap S (AdicCompletion K S) (f r))
    (x : AdicCompletion I R) : φ x = ψ x := by
  refine AdicCompletion.ext_evalₐ fun n => ?_
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)
  rw [evalₐ_hom_pt I hI K f hf φ hφ n x y hy.symm, evalₐ_hom_pt I hI K f hf ψ hψ n x y hy.symm]
end GlobalTheory.MemLoc.ActLaws

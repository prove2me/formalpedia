-- Prove2me | solution 1 for GlobalTheory.EtaleCompletionLift.existsUnique_lift_of_isEtaleCompletion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:15:16.774623+00:00
-- url     : https://prove2.me/submissions/c8742d1e-6832-4f78-8aa2-8cf1de0ae9e6

import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_4b.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExtensionEtaleCompletionToCompleteLocal
import Theorems.hex_65.hex_a5.Thm_GlobalTheory_EtaleCompletionLift_existsUnique_lift_of_surjective
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal
open GlobalTheory GlobalTheory.EtaleCompletionLift
namespace GlobalTheory.EtaleCompletionLift
theorem _root_.solution {O S : Type} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [CommRing S] [IsLocalRing S] [IsNoetherianRing S] {φ : O →+* S} (h : IsEtaleCompletion φ)
    (hun : ((residue S).comp φ).FormallyUnramified)
    (n : ℕ) {B C : Type} [CommRing B] [CommRing C] (χ : O →+* B) (hχ : ∀ x ∈ maximalIdeal O ^ (n + 1), χ x = 0)
    (w : B →+* C) (hw : Function.Surjective w) (hK : IsNilpotent (RingHom.ker w)) (g : S →+* C)
    (hg : g.comp φ = w.comp χ) :
    ∃! F : S →+* B, F.comp φ = χ ∧ w.comp F = g := by
  obtain ⟨hfl, hm, hfin⟩ := h
  letI := φ.toAlgebra
  have : Module.Flat O S := hfl
  have : Module.Finite O (S ⧸ maximalIdeal S) := RingHom.finite_algebraMap.1 hfin
  have : Algebra.FormallyUnramified O (S ⧸ maximalIdeal S) := RingHom.formallyUnramified_algebraMap.1 hun
  exact existsUnique_lift_of_surjective hm n χ hχ w hw hK g hg
end GlobalTheory.EtaleCompletionLift

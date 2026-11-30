-- Prove2me | solution 1 for GlobalTheory.KZ.H3.map_mem_pot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:54:07.305524+00:00
-- url     : https://prove2.me/submissions/5a0063ad-165d-420d-8310-da480ba873e3

import Mathlib
import Definitions.hex_9e.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LiftApplyOfMemAdmissibleSubalgebra
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_f7.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsEichlerShimuraPotentialOfMemVB
import Theorems.hex_6e.hex_84.Thm_GlobalTheory_KZ_H3_polySlash_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.H3
namespace GlobalTheory.KZ.H3
theorem _root_.solution {E : Type} [CommRing E] {l : ℕ} [Fact l.Prime] [Algebra ℤ_[l] E] {w : ℕ}
    {Γ : Subgroup SL(2, ℤ)} {F : ℂ → MvPolynomial (Fin 2) ℤ_[l]} (hF : F ∈ Pot ℤ_[l] w Γ) :
    (fun z => MvPolynomial.map (algebraMap ℤ_[l] E) (F z)) ∈ Pot E w Γ := by
  obtain ⟨h1, h2⟩ := hF
  refine ⟨fun z => (h1 z).map _, fun γ hγ => ?_⟩
  obtain ⟨p, hp⟩ := h2 γ hγ
  refine ⟨MvPolynomial.map (algebraMap ℤ_[l] E) p, fun z hz => ?_⟩
  rw [← hp z hz, map_sub, polySlash_map]
end GlobalTheory.KZ.H3

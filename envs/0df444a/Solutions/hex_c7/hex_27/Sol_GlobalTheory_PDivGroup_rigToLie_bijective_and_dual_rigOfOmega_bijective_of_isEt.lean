-- Prove2me | solution 1 for GlobalTheory.PDivGroup.rigToLie_bijective_and_dual_rigOfOmega_bijective_of_isEt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:06:43.151062+00:00
-- url     : https://prove2.me/submissions/b72905e1-ffa2-414f-827c-e139dbc80618

import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_57.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsingletonInvariantDifferentialsOfEtaleStatement
import Definitions.hex_cc.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigToLieBijectiveAndDualRigOfOmegaBijectiveOfIsE
import Theorems.hex_33.hex_31.Thm_GlobalTheory_PDivGroup_exact_rigOfOmega_rigToLie
import Theorems.hex_04.hex_0e.Thm_GlobalTheory_PDivGroup_rigOfOmega_injective_of_eq_zero
import Theorems.hex_30.hex_bc.Thm_GlobalTheory_PDivGroup_rigToLie_surjective
import Theorems.hex_39.hex_5c.Thm_GlobalTheory_T_subsingleton_invariantDifferentials_of_etale


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
set_option autoImplicit false
open GlobalTheory
open GlobalTheory.PDivGroup
namespace GlobalTheory.PDivGroup
theorem _root_.solution :
    ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p] (h : (p : k) = 0)
      (G : PDivGroup p k), G.IsEt →
      Function.Bijective (G.rigToLie h) ∧ Function.Bijective G.dual.rigOfOmega := by
  intro p _ k _ _ _ h G hG
  obtain ⟨h1, h2⟩ := GlobalTheory.T.subsingleton_invariantDifferentials_of_etale p k G hG
  refine ⟨⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, G.rigToLie_surjective h⟩,
    ⟨G.dual.rigOfOmega_injective_of_eq_zero h, fun y => ?_⟩⟩
  · obtain ⟨w, rfl⟩ := (G.exact_rigOfOmega_rigToLie h x).1 hx
    rw [Subsingleton.elim w 0, map_zero]
  · refine (G.dual.exact_rigOfOmega_rigToLie h y).1 ?_
    exact LinearMap.ext fun w => by rw [Subsingleton.elim w 0, map_zero, LinearMap.zero_apply]
end GlobalTheory.PDivGroup

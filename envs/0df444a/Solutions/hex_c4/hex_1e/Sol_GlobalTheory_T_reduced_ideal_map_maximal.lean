-- Prove2me | solution 1 for GlobalTheory.T.reduced_ideal_map_maximal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:43:03.904651+00:00
-- url     : https://prove2.me/submissions/a90300e4-4d4a-43b8-b1c6-a11c009bf2f7

import Mathlib
import Definitions.hex_0b.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReducedIdealMapMaximal
import Mathlib
import Definitions.hex_22.hex_85.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReducedIdealMapMaximalStatement
import Theorems.hex_e4.hex_7e.Thm_GlobalTheory_map_eq_maximalIdeal_of_reduced_minimal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {B R : Type} [CommRing B] [CommRing R] (ψ : B →+* R), ψ.Finite → ψ.FormallyUnramified → ∀ (Q : Ideal R) [Q.IsPrime] (J : Ideal B), J ≤ Q.comap ψ → IsReduced (B ⧸ J) → (∀ P : Ideal B, P.IsPrime → J ≤ P → P ≤ Q.comap ψ → P = Q.comap ψ) → J.map ((algebraMap R (Localization.AtPrime Q)).comp ψ) = maximalIdeal (Localization.AtPrime Q) := by
  first | exact @GlobalTheory.map_eq_maximalIdeal_of_reduced_minimal | exact GlobalTheory.map_eq_maximalIdeal_of_reduced_minimal | (intros; apply GlobalTheory.map_eq_maximalIdeal_of_reduced_minimal <;> assumption)
end _root_.GlobalTheory.T

-- Prove2me | solution 1 for UpperTheory.KStar.sum_nuL_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:57:58.334078+00:00
-- url     : https://prove2.me/submissions/4b23874d-c35b-4b7d-9c7a-563f91b0d0cb

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_ba.hex_50.Def_Development_AutomorphicArithmetic_ResidueCharacters_TwistedPlaces
import Definitions.hex_66.hex_8b.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RootsOfUnity_NuRecord
import Definitions.hex_b0.hex_23.Def_Development_AutomorphicArithmetic_CyclotomicBounds_CyclotomicOrders_NuHost
import Theorems.hex_46.hex_0e.Thm_UpperTheory_Mu_sum_nu_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions
open UpperTheory UpperTheory.KStar
namespace UpperTheory.KStar
theorem _root_.solution (D : D7) (S : Finset ℕ) (hS : ∀ l ∈ S, l.Prime) :
    ∑ l ∈ S, TwistedPlaces.nuL D l * Real.log l ≤ nuBudget D :=
  UpperTheory.Mu.sum_nu_le D.host D.nd.Om (TwistedPlaces.nuL D) (fun _ hl => dif_pos hl.out) S hS
end UpperTheory.KStar

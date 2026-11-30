-- Prove2me | solution 1 for UpperTheory.KStar.nuL_eq_zero_of_qd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:34:41.571137+00:00
-- url     : https://prove2.me/submissions/b1ead146-174a-491e-b576-35ffe024af04

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_ba.hex_50.Def_Development_AutomorphicArithmetic_ResidueCharacters_TwistedPlaces
import Definitions.hex_66.hex_8b.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RootsOfUnity_NuRecord
import Definitions.hex_b0.hex_23.Def_Development_AutomorphicArithmetic_CyclotomicBounds_CyclotomicOrders_NuHost
import Theorems.hex_3d.hex_9b.Thm_UpperTheory_Mu_nu_eq_zero_of_qd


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
theorem _root_.solution (D : D7) (l : ℕ) (h : l = D.host.q ∨ l = D.host.d) : TwistedPlaces.nuL D l = 0 := by
  unfold TwistedPlaces.nuL
  split_ifs with hl
  · haveI := Fact.mk hl
    rw [Nat.cast_eq_zero]
    exact UpperTheory.Mu.nu_eq_zero_of_qd D.host D.nd.Om l h
  · rfl
end UpperTheory.KStar

-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnrCM.nontrivial_infinitePlace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T22:48:57.847378+00:00
-- url     : https://prove2.me/submissions/09ae09cb-e427-41a1-87a1-bead9219c03c

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_16.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NontrivialInfinitePlaceOfUnramified
import Theorems.hex_34.hex_20.Thm_GlobalTheory_CompanionTheory_UnrCM_nontrivial_infinitePlace_of_forall_isUnramifiedAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnrCM
namespace GlobalTheory.CompanionTheory.UnrCM
theorem _root_.solution :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], GlobalTheory.BCT.Unr E → Nontrivial (InfinitePlace E) :=
  fun E _ _ _ hU => nontrivial_infinitePlace_of_forall_isUnramifiedAt E hU
end GlobalTheory.CompanionTheory.UnrCM

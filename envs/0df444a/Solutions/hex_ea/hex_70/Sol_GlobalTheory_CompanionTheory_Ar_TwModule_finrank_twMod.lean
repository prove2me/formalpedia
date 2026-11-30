-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TwModule.finrank_twMod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:14:40.145223+00:00
-- url     : https://prove2.me/submissions/5d14fbaf-0fd7-4cac-ac19-2ab4c4aaa533

import Mathlib
import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_2e.hex_99.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TwistedModuleFiniteProjectiveRank
import Theorems.hex_48.hex_64.Thm_GlobalTheory_CompanionTheory_Ar_TwModule_rank_twMod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TwModule
open GlobalTheory.CompanionTheory.Ar
variable {O : Type} [CommRing O] (s : O ≃+* O) (L : Type) [AddCommGroup L] [Module O L]
namespace GlobalTheory.CompanionTheory.Ar.TwModule
theorem _root_.solution : Module.finrank O (TwMod s L) = Module.finrank O L := by
  rw [Module.finrank, Module.finrank, rank_twMod]
end GlobalTheory.CompanionTheory.Ar.TwModule

-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.IdxAd.swapC_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:37:23.486494+00:00
-- url     : https://prove2.me/submissions/e202e124-1bc8-4a7f-bf0c-29fe1b27cfe8

import Mathlib
import Definitions.hex_8b.hex_68.Def_Development_AutomorphicSpectrum_Definitions_MembershipCriteria_OrderOKOneInert
import Definitions.hex_3e.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_IsLatticeOfCompactOpen
import Definitions.hex_da.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_SwapCApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.VacLoc GlobalTheory.CompanionTheory.FinHeis GlobalTheory.WeilM MeasureTheory Matrix ValuativeRel NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IdxAd
theorem solution {k : Type} [CommRing k] (z : k × k) : swapC k z = z.swap := by 
  rfl

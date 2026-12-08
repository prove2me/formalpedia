-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.IdxAd.swapC_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:31:35.014735+00:00
-- url     : https://prove2.me/submissions/7b167ec7-f17c-4fa4-9cbc-bc492f26b4d3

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold swapC; try unfold z.swap; first | rfl | simp_all | ring | omega | grind | aesop)

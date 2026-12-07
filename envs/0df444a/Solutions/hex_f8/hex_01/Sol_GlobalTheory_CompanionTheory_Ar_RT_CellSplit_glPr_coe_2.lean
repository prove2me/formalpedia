-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.RT.CellSplit.glPr_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:11:59.417165+00:00
-- url     : https://prove2.me/submissions/6988259e-3f28-4934-adc1-599085543aad

import Mathlib
import Definitions.hex_20.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FiniteNonunitMatrix
import Definitions.hex_77.hex_06.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_HermitianDarbouxSplitProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.RT GlobalTheory.CompanionTheory.Ar.RT.CellSplit
open GlobalTheory.WeilM
variable {S E₁ E₂ : Type} [CommRing S] [CommRing E₁] [CommRing E₂] (s : S ≃+* E₁ × E₂)
variable {n : Type} [DecidableEq n]
variable [Fintype n]
theorem solution (x : GL n S) : ((glPr s x : GL n E₁) : Matrix n n E₁) = (x : Matrix n n S).map (pr₁ s) := by 
  rfl

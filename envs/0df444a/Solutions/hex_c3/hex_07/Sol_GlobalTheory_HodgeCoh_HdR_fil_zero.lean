-- Prove2me | solution 1 for GlobalTheory.HodgeCoh.HdR.fil_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:11:16.893615+00:00
-- url     : https://prove2.me/submissions/eaacd2b0-b4be-44e8-bd8b-2b01b5cdad7f

import Definitions.hex_92.hex_44.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ToPtIdPtBijective
import Mathlib
import Theorems.hex_fd.hex_51.Thm_GlobalTheory_HodgeCoh_Hyp_fil_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry KaehlerDifferential Opposite
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HodgeCoh
open GlobalTheory.CatCoh GlobalTheory.CechDR
universe v u
variable {k k' k'' : Type} [CommRing k] [CommRing k'] [CommRing k''] {X X' X'' : Scheme.{0}}
variable (s : X ⟶ Sp k)
theorem solution (n : ℕ) : HdR.fil s 0 n = ⊤ := by
  exact Hyp.fil_zero _ n

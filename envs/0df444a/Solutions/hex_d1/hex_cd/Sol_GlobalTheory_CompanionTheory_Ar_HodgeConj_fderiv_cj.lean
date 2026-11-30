-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HodgeConj.fderiv_cj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:19:55.273278+00:00
-- url     : https://prove2.me/submissions/7355a0ec-93d0-4193-88d2-d4aab6ba3fae

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_1d.hex_16.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeInnerProductConjugate
import Theorems.hex_dc.hex_25.Thm_GlobalTheory_CompanionTheory_Ar_HodgeConj_fderiv_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeConj
variable {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {g : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.HodgeConj
theorem _root_.solution (u : HolUnif A L g) (U : A.left.Opens) (f : Γ(A.left, U)) (a : Fin g → ℂ) :
    fderiv ℂ (fun z => valAt' (pc (u.ex (star z))).left U f) 0 (star a) =
      starRingEnd ℂ (fderiv ℂ (fun z => valAt' (u.ex z).left U f) 0 a) := by
  have hF : (fun z => valAt' (pc (u.ex (star z))).left U f) =
      fun z => starRingEnd ℂ (valAt' (u.ex (star z)).left U f) := funext fun z => valAt'_pc _ U f
  have e := fderiv_conj (fun z => valAt' (u.ex z).left U f) 0 (star a)
  rw [star_zero, star_star] at e
  rw [hF]
  exact e
end GlobalTheory.CompanionTheory.Ar.HodgeConj

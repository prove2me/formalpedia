-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HodgeConj.isDiff_cj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:50:37.639169+00:00
-- url     : https://prove2.me/submissions/d36f8719-2e18-41b5-b85a-1b38f5a8cb01

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_1d.hex_16.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeInnerProductConjugate
import Theorems.hex_1e.hex_48.Thm_GlobalTheory_CompanionTheory_Ar_HodgeConj_snd_val_cj
import Theorems.hex_d1.hex_cd.Thm_GlobalTheory_CompanionTheory_Ar_HodgeConj_fderiv_cj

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
theorem _root_.solution (u : HolUnif A L g) {a : Fin g → ℂ} {v : epsR ℂ ⟶ A} (h : u.IsDiff a v) :
    (cjU u).IsDiff (star a) (cjV v) := by
  intro U hU f
  have hi : ∀ b : DualNumber ℂ, dualMap (starRingEnd ℂ) (dualMap (starRingEnd ℂ) b) = b := fun b => by
    ext <;> simp [dualMap]
  have h0 : ⊤ ≤ v.left ⁻¹ᵁ U := (top_le_inv _ hi).1 hU
  exact (snd_val_cj v U h0 hU f).trans ((congrArg _ (h U h0 f)).trans (fderiv_cj u U f a).symm)
end GlobalTheory.CompanionTheory.Ar.HodgeConj

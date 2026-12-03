-- Prove2me | solution 1 for GlobalTheory.T.hodge_cpt_birational_arith_var
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T07:40:38.077392+00:00
-- url     : https://prove2.me/submissions/ec822a13-7cb7-4659-9a7e-9a0e4a1a71d6

import Mathlib
import Definitions.hex_1e.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptBirationalArithVar
import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_72.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptBirationalArithVarStatement
import Theorems.hex_11.hex_75.Thm_GlobalTheory_CompanionTheory_Ar_flagged_model_dim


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (S : Finset ℕ) (Ω : Type) [Field Ω] (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω) (𝔐 : HodgeCpt Y S y) (Fl : 𝔐.Flag) [Nonempty K], Function.Injective β → Birational y ∧ IsArithVar (mCoordIdeal y) (Fintype.card (CMType H) * ((D.p + D.q) * (D.p + D.q - 1) / 2) + 1) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.flagged_model_dim | exact GlobalTheory.CompanionTheory.Ar.flagged_model_dim | (intros; apply GlobalTheory.CompanionTheory.Ar.flagged_model_dim <;> assumption)
end _root_.GlobalTheory.T

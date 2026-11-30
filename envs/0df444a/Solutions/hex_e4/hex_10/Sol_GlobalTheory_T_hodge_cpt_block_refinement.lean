-- Prove2me | solution 1 for GlobalTheory.T.hodge_cpt_block_refinement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:28:26.462691+00:00
-- url     : https://prove2.me/submissions/79c257c1-0962-4f47-a623-5514bfb113fb

import Mathlib
import Definitions.hex_85.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptBlockRefinement
import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_54.hex_61.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptBlockRefinementStatement
import Theorems.hex_be.hex_67.Thm_GlobalTheory_CompanionTheory_Ar_HodgeCpt_Flag_exists_recoord_rootLines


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
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (S : Finset ℕ) (Ω : Type) [Field Ω] (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω) (𝔐 : HodgeCpt Y S y) (Fl : 𝔐.Flag), ∃ (K' : Type) (_ : Fintype K') (J' : K' → Type) (_ : ∀ k, Fintype (J' k)) (y' : (Σ k, J' k) → Ω) (κ : K → K') (v : ∀ k, J k ≃ J' (κ k)) (tie' : CoordTie ℤ 𝔐.ξ fun c' : (k : K') → J' k => ∏ k, y' ⟨k, c' k⟩) (xdeg : CMType H × Fin (D.p + D.q) → K' → ℤ) (e : CMType H × Fin (D.p + D.q) → Ω), Function.Injective κ ∧ (∀ k i, y' ⟨κ k, v k i⟩ = y ⟨k, i⟩) ∧ ∀ r, (Fl.rootLat r).IsDegOn Set.univ y' (xdeg r) (e r) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.HodgeCpt.Flag.exists_recoord_rootLines | exact GlobalTheory.CompanionTheory.Ar.HodgeCpt.Flag.exists_recoord_rootLines | (intros; apply GlobalTheory.CompanionTheory.Ar.HodgeCpt.Flag.exists_recoord_rootLines <;> assumption)
end _root_.GlobalTheory.T

-- Prove2me | solution 1 for GlobalTheory.T.algebraic_constants_in_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:19:10.715484+00:00
-- url     : https://prove2.me/submissions/cb245fcd-6acf-4686-b01b-21c59884c8ce

import Mathlib
import Definitions.hex_0a.hex_43.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AlgebraicConstantsInRange
import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_62.hex_46.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AlgebraicConstantsInRangeStatement
import Theorems.hex_1f.hex_61.Thm_GlobalTheory_CompanionTheory_Ar_FlagConst_isAlgebraic_mem_cst_range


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
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)) (S : Finset ℕ) (Ω : Type) [Field Ω] (K : Type) [Fintype K] (J : K → Type) (y : (Σ k, J k) → Ω) (𝔐 : HodgeCpt Y S y) (Fl : 𝔐.Flag), SplitComps Y → Fl.deg = 1 → ∀ a : Ω, IsAlgebraic ℤ a → a ∈ 𝔐.cst.range := by
  first | exact @GlobalTheory.CompanionTheory.Ar.FlagConst.isAlgebraic_mem_cst_range | exact GlobalTheory.CompanionTheory.Ar.FlagConst.isAlgebraic_mem_cst_range | (intros; apply GlobalTheory.CompanionTheory.Ar.FlagConst.isAlgebraic_mem_cst_range <;> assumption)
end _root_.GlobalTheory.T

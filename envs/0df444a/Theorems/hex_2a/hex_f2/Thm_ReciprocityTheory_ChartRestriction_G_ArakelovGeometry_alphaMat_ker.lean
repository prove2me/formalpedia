-- Prove2me | Theorems.hex_2a.hex_f2.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_alphaMat_ker
-- name    : ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.alphaMat_ker
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:25:09.558901+00:00
-- url     : https://prove2.me/theorems/2af2a3b1-a8e3-43ee-828f-5c651af77e48
-- title:
--   Arakelov Geometry: alpha Mat ker
-- statement:
--   The Arakelov Geometry construction uses the alpha Mat ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovGeometry/CSandwichStF.lean#L12-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovGeometry/CSandwichStF.lean#L12-L52

import Definitions.hex_76.hex_29.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CSandwichStE
import Definitions.hex_b7.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CSandwichStF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.GeometryOfNumbersTheory MvPolynomial MeasureTheory Module Filter Asymptotics
open scoped ComplexOrder Matrix
variable {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ] {D : ℕ}

theorem ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.alphaMat_ker {x : Ix κ → Ω} {e : Fin (D + 1) → Ix κ} (hfr : IsProjFrame x e) {N r : ℕ}
    {b : Fin r → MvPolynomial (Ix κ) ℚ} (H : Fin (projDeg x e) → MvPolynomial (Ix κ) ℤ)
    (hli : LinearIndependent (fnField (x ∘ e)) fun l => aeval x (H l))
    (M : Matrix (Fin r) (Fin (projDeg x e * (Finset.Nat.antidiagonalTuple (D + 1) N).card)) ℤ)
    (hM : ∀ p, ∑ j, (M j p : Ω) * aeval x (b j) =
      aeval x (prodForm e (adtEnum D N (finProdFinEquiv.symm p).2) (H (finProdFinEquiv.symm p).1)))
    (u : Fin (projDeg x e * (Finset.Nat.antidiagonalTuple (D + 1) N).card) → ℤ) (hu : M *ᵥ u = 0) :
    u = 0 := by sorry

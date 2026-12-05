-- Prove2me | solution 1 for GlobalTheory.T.exists_orthogonal_idempotent_sections_indicating_components
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:19:36.904318+00:00
-- url     : https://prove2.me/submissions/863a8b10-c656-4182-9e02-6a1c54d7c51c

import Mathlib
import Definitions.hex_45.hex_13.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsOrthogonalIdempotentSectionsIndicatingComp
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_37.hex_2c.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFormsFiniteDimensionalOf
import Definitions.hex_2c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsOrthogonalIdempotentSectionsIndicatingCompStatement
import Theorems.hex_5e.hex_c1.Thm_GlobalTheory_CompRead_exists_idempotents_rdU
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.CompRat
set_option maxHeartbeats 1000000
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (σ : c.F →+* ℂ) (r : ℕ) (U : Unf Xo c σ r), 1 ≤ r → GoodEmb c σ → IsUnf U → FnAlgClosed Xo c → ∃ χ : U.Comp → Rul Xo c, (∀ k, χ k ∈ sec Xo c 0 0) ∧ (∀ k, χ k * χ k = χ k) ∧ (∀ k k', k ≠ k' → χ k * χ k' = 0) ∧ ∑ k, χ k = 1 ∧ ∀ k k' x, x ∈ (U.X k').dom → (k' = k → rdU U (χ k) k' x = 1) ∧ (k' ≠ k → rdU U (χ k) k' x = 0) := by
  first | exact @GlobalTheory.CompRead.exists_idempotents_rdU | exact GlobalTheory.CompRead.exists_idempotents_rdU | (intros; apply GlobalTheory.CompRead.exists_idempotents_rdU <;> assumption)

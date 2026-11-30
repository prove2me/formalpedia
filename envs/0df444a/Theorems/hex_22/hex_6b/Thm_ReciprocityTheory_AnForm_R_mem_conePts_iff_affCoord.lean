-- Prove2me | Theorems.hex_22.hex_6b.Thm_ReciprocityTheory_AnForm_R_mem_conePts_iff_affCoord
-- name    : ReciprocityTheory.AnForm.R.mem_conePts_iff_affCoord
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:28:06.873685+00:00
-- url     : https://prove2.me/theorems/226b4160-036d-51a0-9649-d80be73d90ad
-- title:
--   R: mem cone Pts iff aff Coord
-- statement:
--   The R construction uses the mem cone Pts iff aff Coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/ExistsClosedOfChartIdeal.lean#L169-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/ExistsClosedOfChartIdeal.lean#L169-L180

import Definitions.hex_6e.hex_2d.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LiftChartIdeal
import Definitions.hex_01.hex_44.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_BijOnClosedPointsOfIsIso
import Definitions.hex_e5.hex_6c.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsBasicOpenCover
import Definitions.hex_eb.hex_30.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsClosedOfChartIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R
open MvPolynomial AlgebraicGeometry CategoryTheory
noncomputable section
variable {K : Type} [Fintype K] [Nonempty K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {P D : Ideal (MvPolynomial (Σ k, ι k) ℂ)} {hP : IsMultiHomogIdeal P}

theorem ReciprocityTheory.AnForm.R.mem_conePts_iff_affCoord (hD : IsMultiHomogIdeal D) (p : (k : K) → ι k)
    (z : (Σ k, ι k) → ℂ) (hz : ∀ k, z ⟨k, p k⟩ ≠ 0) :
    z ∈ conePts D ↔ ∀ f ∈ D, eval (affCoord p z) f = 0 := by sorry

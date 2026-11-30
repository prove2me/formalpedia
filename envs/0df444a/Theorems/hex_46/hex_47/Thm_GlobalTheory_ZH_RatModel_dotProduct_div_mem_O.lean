-- Prove2me | Theorems.hex_46.hex_47.Thm_GlobalTheory_ZH_RatModel_dotProduct_div_mem_O
-- name    : GlobalTheory.ZH.RatModel.dotProduct_div_mem_O
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:27:40.086021+00:00
-- url     : https://prove2.me/theorems/464780ad-5ca1-5ecd-be45-62e020f9cedb
-- title:
--   Rat Model: dot Product div mem O
-- statement:
--   The Rat Model construction uses the dot Product div mem O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/QuadraticMapNonnegOfTendstoCofinite.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/QuadraticMapNonnegOfTendstoCofinite.lean#L27-L30

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_9c.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_QuadraticMapNonnegOfTendstoCofinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
noncomputable section
open GlobalTheory GlobalTheory.ZH
open GlobalTheory.ZH.RatModel
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {M : RatModel o Ω}

theorem GlobalTheory.ZH.RatModel.dotProduct_div_mem_O {J : Type} [Fintype J] {a₀ : M.Z} {v e : J → Ω} {t : Ω}
    (hv : ∀ j, v j ∈ M.O a₀) (he : ∀ j, e j ∈ M.O a₀) (ht : t⁻¹ ∈ M.O a₀) : (v ⬝ᵥ e) / t ∈ M.O a₀ := by sorry

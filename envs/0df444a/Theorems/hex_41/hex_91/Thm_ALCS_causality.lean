-- Prove2me | Theorems.hex_41.hex_91.Thm_ALCS_causality
-- name    : ALCS.causality
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:03:42.223773+00:00
-- url     : https://prove2.me/theorems/4191e904-24e7-57d8-ba23-73a6413f9c56
-- title:
--   ALCS: causality
-- statement:
--   **Lemma 2.1** (`lem:Phi-properties`), causality `eq:causality`:
--   `Φ τ (u ⋄_τ v) = Φ τ u`, i.e. `Φ τ u` only depends on the restriction of `u` to `[0, τ)`.
--   (Composition with `t = 0`.)
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Definitions.lean#L79-L83
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Definitions.lean#L79-L83

module
public import Definitions.hex_b8.hex_b5.Def_ALCS_Background_Semigroup
public import Definitions.hex_3f.hex_fe.Def_ALCS_Background_Lp
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter Topology
open scoped ENNReal
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace 𝕜 U]
open ALCS
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (S : ALCS 𝕜 X U p)

theorem ALCS.causality (τ : ℝ) (hτ : 0 ≤ τ) (u v w : Lp U p muPlus)
    (hw : ⇑w =ᵐ[muPlus] concat τ ⇑u ⇑v) :
    S.Φ τ w = S.Φ τ u := by sorry

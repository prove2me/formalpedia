-- Prove2me | Theorems.hex_36.hex_55.Thm_SNumbers_kolmogorovNumber_le_norm
-- name    : SNumbers.kolmogorovNumber_le_norm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T01:27:38.775588+00:00
-- url     : https://prove2.me/theorems/3655e37b-e488-4d97-a7a4-9a2326b4ddaa
-- title:
--   SNumbers: kolmogorov Number le norm
-- statement:
--   Upper bound by the operator norm: `d_n S ≤ ‖S‖`, since `d_n S ≤ d_0 S = ‖S‖`.
--
--   Source: https://github.com/mario-ullrich/Lean-SNumbers/blob/b3f7bb9524bafdfa5a8fba877fef02ea5a950ebd/SNumbers/Kolmogorov.lean#L230-L233
-- source:
--   https://github.com/mario-ullrich/Lean-SNumbers/blob/b3f7bb9524bafdfa5a8fba877fef02ea5a950ebd/SNumbers/Kolmogorov.lean#L230-L233

module
public import Definitions.hex_69.hex_54.Def_SNumbers_ContinuousLinearMapRank
public import Definitions.hex_68.hex_f7.Def_SNumbers_QuotientMapNorms
public import Mathlib.Analysis.Normed.Module.RieszLemma
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Definitions.hex_14.hex_0c.Def_SNumbers_Kolmogorov
set_option autoImplicit true
@[expose] public section
public section
universe u
open scoped Cardinal
open ContinuousLinearMap
open SNumbers
variable {𝕜 : Type u} [NontriviallyNormedField 𝕜]
variable {W X Y Z : Type u}
variable [NormedAddCommGroup W] [NormedSpace 𝕜 W]
variable [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
variable [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

theorem SNumbers.kolmogorovNumber_le_norm (S : X →L[𝕜] Y) (n : ℕ) :
    kolmogorovNumber S n ≤ ‖S‖ := by sorry

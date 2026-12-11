-- Prove2me | Theorems.hex_12.hex_2e.Thm_P2M_GlobalTheory_Poinc_Basic__trait_nonneg_d506b743c2ab
-- name    : P2M_GlobalTheory_Poinc_Basic__trait_nonneg_d506b743c2ab
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-11T05:08:25.587162+00:00
-- url     : https://prove2.me/theorems/122e4dd2-92b2-5d6e-95ea-a4db7d50ad56
-- title:
--   P2 M Global Theory Poinc Basic  trait nonneg d506b743c2ab: P2 M Global Theory Poinc Basic  trait nonneg d506b743c2ab
-- statement:
--   The P2 M Global Theory Poinc Basic  trait nonneg d506b743c2ab construction uses the P2 M Global Theory Poinc Basic  trait nonneg d506b743c2ab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IdlAlongNeTopOfValOn.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IdlAlongNeTopOfValOn.lean#L16-L17

import Mathlib
import Definitions.hex_5e.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsThetaCompact
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_1f.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IdlAlongNeTopOfValOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Basic₂
variable {o : Type} [CommRing o] {ζ : o} {g n : ℕ} {F : SFam g n ζ}

theorem P2M_GlobalTheory_Poinc_Basic__trait_nonneg_d506b743c2ab (T : Trait F) (x : T.D.toPre.X) : 0 ≤ T.β x x := by sorry

alias «GlobalTheory».«Poinc».«Basic₂».«trait_nonneg» := P2M_GlobalTheory_Poinc_Basic__trait_nonneg_d506b743c2ab

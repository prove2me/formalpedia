-- Prove2me | Theorems.hex_22.hex_22.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GenericFiniteMaps_hasFlag_biprod
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps.hasFlag_biprod
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:25:29.952963+00:00
-- url     : https://prove2.me/theorems/22227677-a172-5229-ac3e-df1981821ba2
-- title:
--   Generic Finite Maps: has Flag biprod
-- statement:
--   The Generic Finite Maps construction uses the has Flag biprod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/GenericFiniteMaps.lean#L202-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/GenericFiniteMaps.lean#L202-L210

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (toMod)
open GlobalTheory.VB
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
variable {k : Type} [Field k] {T : Scheme.{0}} [Algebra k Γ(T, ⊤)] {E F : T.Modules} {r : ℕ}
variable [IsIntegral T]
omit [IsIntegral T]
open ZeroObject

theorem GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps.hasFlag_biprod {L M : LB T} (hL : L.IsLB) (hM : M.IsLB) :
    HasFlag (toMod L ⊞ toMod M) [M, L] := by sorry

-- Prove2me | Theorems.hex_18.hex_f1.Thm_GlobalTheory_Published_DeRhamVectorExtension_Family_Filtered_mem_Fil_iff
-- name    : GlobalTheory.Published.DeRhamVectorExtension.Family.Filtered.mem_Fil_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:05:50.503042+00:00
-- url     : https://prove2.me/theorems/18f1c07d-bf4f-5367-8891-df321a068705
-- title:
--   Filtered: mem Fil iff
-- statement:
--   The Filtered construction uses the mem Fil iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/DeRhamVectorExtension.lean#L64-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/DeRhamVectorExtension.lean#L64-L73

import Mathlib
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_1d.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DeRhamVectorExtension_93df79d54dfc125a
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
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme)
open GlobalTheory.Cris (dp0)
open GlobalTheory.DeRham
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Published
open GlobalTheory.Published.DeRhamVectorExtension
variable {p : ℕ} {e : Family p} {R : Type} [CommRing R] (hR : IsNilpotent (p : R))
  {A B : Over (Sp R)} [GrpObj A] [GrpObj B] (hA : IsAbelianScheme A) (hB : IsAbelianScheme B)
  {G H : PDivGroup p R} (t : G.TorsionTower A) (u : H.TorsionTower B)

theorem GlobalTheory.Published.DeRhamVectorExtension.Family.Filtered.mem_Fil_iff (he : e.Filtered) (h : HdR A) :
    h ∈ Fil A ↔ G.lieUnivToLie (e.lie hR hA t h) = 0 := by sorry

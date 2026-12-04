-- Prove2me | Theorems.hex_47.hex_e6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GenericFiniteMaps_IsProjSurface_finiteCoh
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps.IsProjSurface.finiteCoh
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:27:44.279482+00:00
-- url     : https://prove2.me/theorems/47e67da3-8f66-5b93-96f6-897c423cd11b
-- title:
--   Is Proj Surface: finite Coh
-- statement:
--   The Is Proj Surface construction uses the finite Coh property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/GenericFiniteMaps.lean#L107-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/GenericFiniteMaps.lean#L107-L114

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
import Theorems.hex_48.hex_69.Thm_GlobalTheory_FiniteCohTwists_finiteCoh
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_5f.hex_a3.Thm_GlobalTheory_VB_IsProjCurve_finiteCoh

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

theorem GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps.IsProjSurface.finiteCoh (hT : IsProjSurface k T) (h : IsVB E r) :
    FiniteCoh k E ∧ FiniteCoh k (dual E) ∧ FiniteCoh k (structureModule T) := by sorry

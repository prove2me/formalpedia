-- Prove2me | Theorems.hex_24.hex_4e.Thm_Formalism_MainNotions_Pf14_lattice_of
-- name    : Formalism.MainNotions.Pf14.lattice_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:35:28.185149+00:00
-- url     : https://prove2.me/theorems/244ee40d-f82b-505b-82fd-4a1aa239da17
-- title:
--   Pf14: lattice of
-- statement:
--   The Pf14 construction uses the lattice of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/ColSpanMap.lean#L54-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/ColSpanMap.lean#L54-L94

import Definitions.hex_b5.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ManyEdges
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_6b.hex_cc.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ColSpanMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G
variable (W Qq : Type) [CommRing W] [IsDomain W] [Field Qq] [Algebra W Qq]
variable {W Qq}

theorem Formalism.MainNotions.Pf14.lattice_of [IsPrincipalIdealRing W] [IsFractionRing W Qq] (p k : ℕ) (hp0 : (p : W) ≠ 0)
    (N : Submodule W (Fin k → W)) (hpN : ∀ x, (p : W) • x ∈ N) : IsLattice W (N.map (incl W Qq k)) := by sorry

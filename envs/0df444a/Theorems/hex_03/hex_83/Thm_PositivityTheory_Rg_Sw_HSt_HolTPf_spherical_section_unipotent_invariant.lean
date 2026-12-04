-- Prove2me | Theorems.hex_03.hex_83.Thm_PositivityTheory_Rg_Sw_HSt_HolTPf_spherical_section_unipotent_invariant
-- name    : PositivityTheory.Rg.Sw.HSt.HolTPf.spherical_section_unipotent_invariant
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:58:44.446762+00:00
-- url     : https://prove2.me/theorems/038305af-71a7-54e2-99f3-3f9a1d0139db
-- title:
--   Hol TPf: spherical section unipotent invariant
-- statement:
--   The Hol TPf construction uses the spherical section unipotent invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/SphericalSectionUnipotentInvariant.lean#L53-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/SphericalSectionUnipotentInvariant.lean#L53-L65

import Mathlib
import Definitions.hex_38.hex_5e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_HolTBase
import Definitions.hex_b4.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_NormDetFirstBlockCompact
import Definitions.hex_a7.hex_db.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_SphericalSectionUnipotentInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.HolTPf
open PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula PositivityTheory.Rg.Sw.AbsSt
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.HSt.HolTPf.spherical_section_unipotent_invariant (p q : ℕ) (e : ℤ) (h : Matrix (Fin n) (Fin n) ℂ) (x y : GR n) (hx : mR x = nU h) :
    F0 p q e (x * y) = F0 p q e y := by sorry

-- Prove2me | Theorems.hex_12.hex_d0.Thm_GlobalTheory_T_starSubdivisionDepth_hostFixingAut_invariant
-- name    : GlobalTheory.T.starSubdivisionDepth_hostFixingAut_invariant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:36:20.666144+00:00
-- url     : https://prove2.me/theorems/12d09bfe-20d1-55fd-9ace-6e2a5ba2c342
-- title:
--   T: star Subdivision Depth host Fixing Aut invariant
-- statement:
--   The T construction uses the star Subdivision Depth host Fixing Aut invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StarSubdivisionDepthHostFixingAutInvariantStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StarSubdivisionDepthHostFixingAutInvariantStatement.lean#L7-L8

import Mathlib
import Definitions.hex_7f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarSubdivisionDepthHostFixingAutInvariant
import Mathlib
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
import Definitions.hex_f1.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarSubdivisionDepthHostFixingAutInvariantStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.starSubdivisionDepth_hostFixingAut_invariant : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (ψ w : InvFun (𝓞 E)), IsTwInv H ψ → IsTwInv H w → IsTwInv H (starDepth H.bar ψ w) := by sorry

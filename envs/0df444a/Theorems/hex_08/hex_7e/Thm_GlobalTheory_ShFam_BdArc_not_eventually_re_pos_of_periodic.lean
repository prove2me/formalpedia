-- Prove2me | Theorems.hex_08.hex_7e.Thm_GlobalTheory_ShFam_BdArc_not_eventually_re_pos_of_periodic
-- name    : GlobalTheory.ShFam.BdArc.not_eventually_re_pos_of_periodic
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T17:44:26.435166+00:00
-- url     : https://prove2.me/theorems/087e2e90-5b1a-5795-bf30-8f7318d3f88c
-- title:
--   Bd Arc: not eventually re pos of periodic
-- statement:
--   The Bd Arc construction uses the not eventually re pos of periodic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MeromorphicGermVanishesOfPeriodicExpModulus.lean#L8-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MeromorphicGermVanishesOfPeriodicExpModulus.lean#L8-L39

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_ca.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeromorphicGermVanishesOfPeriodicExpModulus
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.BdArc Filter Topology
open ReciprocityTheory.ChartRestriction.G.FD (Data Frame Bor rmul lact mat col dmin Wt)
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.BdArc

theorem GlobalTheory.ShFam.BdArc.not_eventually_re_pos_of_periodic {f : ℂ → ℂ} {M : ℝ} (hM : 0 < M) (hper : Function.Periodic f M)
    (hd : ∀ᶠ z in imTop, DifferentiableAt ℂ f z) (h0 : Tendsto f imTop (𝓝 0)) :
    ¬ ∀ᶠ z in imTop, 0 < (f z).re := by sorry

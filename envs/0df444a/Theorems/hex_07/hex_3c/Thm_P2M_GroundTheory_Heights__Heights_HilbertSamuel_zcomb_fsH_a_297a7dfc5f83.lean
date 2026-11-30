-- Prove2me | Theorems.hex_07.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_zcomb_fsH_a_297a7dfc5f83
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_zcomb_fsH_a_297a7dfc5f83
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:29:23.908128+00:00
-- url     : https://prove2.me/theorems/073c413c-88bd-5989-b466-fb17faba4370
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel zcomb fs H a 297a7dfc5f83: P2 M Ground Theory Heights  Heights Hilbert Samuel zcomb fs H a 297a7dfc5f83
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel zcomb fs H a 297a7dfc5f83 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel zcomb fs H a 297a7dfc5f83 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPerturb.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPerturb.lean#L22-L25

import Mathlib
import Definitions.hex_02.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPerturb
import Definitions.hex_e6.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPerturb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
variable {K : Type} {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_zcomb_fsH_a_297a7dfc5f83 [Fintype K] (L : HermLine ι) (q p : ℕ) :
    (HermLine.zcomb L (fsH ι) q p).a = (q : ℤ) • L.a + fun _ => (p : ℤ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«zcomb_fsH_a» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_zcomb_fsH_a_297a7dfc5f83

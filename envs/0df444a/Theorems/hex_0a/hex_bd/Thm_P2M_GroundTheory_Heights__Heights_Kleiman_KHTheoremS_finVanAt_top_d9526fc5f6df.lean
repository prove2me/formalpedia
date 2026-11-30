-- Prove2me | Theorems.hex_0a.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_finVanAt_top_d9526fc5f6df
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_finVanAt_top_d9526fc5f6df
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:33:12.052345+00:00
-- url     : https://prove2.me/theorems/0abdc3d5-d391-4f40-9d4b-b3bd76afc038
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman KHTheorem S fin Van At top d9526fc5f6df: P2 M Ground Theory Heights  Heights Kleiman KHTheorem S fin Van At top d9526fc5f6df
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman KHTheorem S fin Van At top d9526fc5f6df construction uses the P2 M Ground Theory Heights  Heights Kleiman KHTheorem S fin Van At top d9526fc5f6df property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHTheoremS.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHTheoremS.lean#L34-L37

import Mathlib
import Definitions.hex_fa.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHTheoremSAux
import Definitions.hex_39.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHTheoremS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.KHTheoremS
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_finVanAt_top_d9526fc5f6df (n : ℕ) (hn : ∑ k, (Fintype.card (ι k) - 1) < n) : FinVanAt S K ι n := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«KHTheoremS».«finVanAt_top» := P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_finVanAt_top_d9526fc5f6df

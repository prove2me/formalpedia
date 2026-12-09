-- Prove2me | Theorems.hex_0e.hex_ce.Thm_GlobalTheory_ShFam_OrbitUnip_LinGrowth_sq_eq_zero
-- name    : GlobalTheory.ShFam.OrbitUnip.LinGrowth.sq_eq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T18:19:16.138847+00:00
-- url     : https://prove2.me/theorems/0ece0527-daf9-5734-a5ab-7801e6d67830
-- title:
--   Lin Growth: sq eq zero
-- statement:
--   The Lin Growth construction uses the sq eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHolomorphicFrameOrbitUnipotentOrderTwo.lean#L45-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHolomorphicFrameOrbitUnipotentOrderTwo.lean#L45-L108

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_af.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MajorantHarnackHolomorphicHalfPlaneStatement
import Definitions.hex_59.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MajLactRmul
import Definitions.hex_ad.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHolomorphicFrameOrbitUnipotentOrderTwo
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
open scoped Matrix
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.OrbitUnip

theorem GlobalTheory.ShFam.OrbitUnip.LinGrowth.sq_eq_zero {N : ℕ} {n : Matrix (Fin N) (Fin N) ℂ} (h : LinGrowth (1 + n)) (hn : IsNilpotent n) :
    n ^ 2 = 0 := by sorry

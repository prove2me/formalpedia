-- Prove2me | Theorems.hex_07.hex_7f.Thm_P2M_GlobalTheory_CompanionTheory_GeoTorus_mk_zero__17b7903ff710
-- name    : P2M_GlobalTheory_CompanionTheory_GeoTorus_mk_zero__17b7903ff710
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T18:12:08.968162+00:00
-- url     : https://prove2.me/theorems/077f2bde-d1bc-5671-b049-1d3880976b5e
-- title:
--   P2 M Global Theory Companion Theory Geo Torus mk zero  17b7903ff710: P2 M Global Theory Companion Theory Geo Torus mk zero  17b7903ff710
-- statement:
--   The P2 M Global Theory Companion Theory Geo Torus mk zero  17b7903ff710 construction uses the P2 M Global Theory Companion Theory Geo Torus mk zero  17b7903ff710 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TorusMonomialEvalCompat.lean#L90-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TorusMonomialEvalCompat.lean#L90-L93

import Mathlib
import Definitions.hex_a3.hex_8e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_GeoDefs
import Definitions.hex_7b.hex_25.Def_GroundTheory_ArithmeticGeometry_ModularCurves_WeierstrassGenus
import Definitions.hex_90.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusMonomialEvalCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor CrystallineSemistableComparison.Pb
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GeoTorus
variable {K : Type} [Field K] {X : Scheme.{0}} {N : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_GeoTorus_mk_zero__17b7903ff710 {f : MvPolynomial (Fin (N + 1)) K} {a n : ℕ} (hf : f ∈ grK K N a) (h : 0 ∈ grK K N (n • a)) :
    HomogeneousLocalization.Away.mk (grK K N) hf n 0 h = 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«GeoTorus».«mk_zero'» := P2M_GlobalTheory_CompanionTheory_GeoTorus_mk_zero__17b7903ff710

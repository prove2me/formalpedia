-- Prove2me | Theorems.hex_04.hex_fd.Thm_GlobalTheory_CompanionTheory_GeoTorus_evV_const
-- name    : GlobalTheory.CompanionTheory.GeoTorus.evV_const
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:09:55.286642+00:00
-- url     : https://prove2.me/theorems/04fdfd05-8654-5123-8659-9891c0a3a743
-- title:
--   Geo Torus: ev V const
-- statement:
--   The Geo Torus construction uses the ev V const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TorusMonomialEvalCompat.lean#L95-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TorusMonomialEvalCompat.lean#L95-L115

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

theorem GlobalTheory.CompanionTheory.GeoTorus.evV_const (i : X ⟶ PSpace K N) (q : X ⟶ Spec (CommRingCat.of K)) (hq : i ≫ PSpace.str K N = q)
    {f : MvPolynomial (Fin (N + 1)) K} {a : ℕ} (hf : f ∈ grK K N a) (V : X.Opens)
    (hVf : V ≤ i ⁻¹ᵁ Proj.basicOpen (grK K N) f) (r : K) (hr : MvPolynomial.C r ∈ grK K N (0 • a)) :
    evV i f V hVf (HomogeneousLocalization.Away.mk (grK K N) hf 0 (MvPolynomial.C r) hr) = strV q V r := by sorry

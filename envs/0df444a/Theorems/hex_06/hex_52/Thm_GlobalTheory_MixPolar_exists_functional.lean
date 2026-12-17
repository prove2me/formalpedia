-- Prove2me | Theorems.hex_06.hex_52.Thm_GlobalTheory_MixPolar_exists_functional
-- name    : GlobalTheory.MixPolar.exists_functional
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:35:31.202293+00:00
-- url     : https://prove2.me/theorems/0652cd20-c048-5d9d-8e93-5cb363daf216
-- title:
--   Mix Polar: exists functional
-- statement:
--   The Mix Polar construction uses the exists functional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMixedDiscriminantFunctional.lean#L21-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMixedDiscriminantFunctional.lean#L21-L39

import Mathlib
import Definitions.hex_37.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseLApply
import Definitions.hex_4c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjacentPullPull
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_f3.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMixedDiscriminantFunctional
import Theorems.hex_b7.hex_2d.Thm_GlobalTheory_ArtinKernel_exists_functional
import Theorems.hex_05.hex_23.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_lin
import Theorems.hex_2e.hex_d4.Thm_ReciprocityTheory_L2DbarEstimates_F_dens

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.MixDens GlobalTheory.CovTest
open GlobalTheory.FlagFibre (Low uni dens)
open ReciprocityTheory.L2DbarEstimates (V cHess)
open scoped ContDiff ComplexOrder Classical
open GlobalTheory GlobalTheory.MixPolar
variable {κ : Type} [Fintype κ] {D : ℕ}

theorem GlobalTheory.MixPolar.exists_functional (Q : MvPolynomial κ ℂ) (hQ : Q.IsHomogeneous D) :
    ∃ Λ : MvPolynomial κ ℝ →ₗ[ℝ] ℂ, ∀ n : κ → ℝ, Λ (lin n ^ D) = MvPolynomial.eval (fun i => (n i : ℂ)) Q := by sorry

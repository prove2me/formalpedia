-- Prove2me | solution 1 for GlobalTheory.T.infinite_norm_sq_exponential_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T04:23:32.088193+00:00
-- url     : https://prove2.me/submissions/7340c862-305d-48fb-a2ee-6d5a68a589ec

import Mathlib
import Definitions.hex_e0.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfiniteNormSqExponentialBound
import Mathlib
import Definitions.hex_76.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeVolSlopeOfTendsto
import Definitions.hex_d3.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfiniteNormSqExponentialBoundStatement
import Theorems.hex_d5.hex_fa.Thm_GlobalTheory_CovHt_Link_hodge_le_exp_nrmInf
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Hypotheses2 → HypothesesH → RegSt → ∀ (D : D7) (O : Setup D) (x : ToroidalCompactificationData O.s) (P : Mean4O.PolOf x O.Φ), O.CoreWith x P → 2 < D.R.f * (O.N - 1) → ∀ u : AllWt.Weight O.S.Dw, (∀ τ, StrictAnti (u τ)) → ∀ B : ℝ, 2 ≤ B → ∀ k : O.s.Comp, ∃ C : ℝ, ∀ᶠ r : ℚ in 𝓝[>] 0, ∀ τ : ℕ, 1 ≤ τ → ∀ f ∈ (mbarOf P B (wtR O.L u) r k).secs τ, ∀ (σ : D.what₂.LL →+* ℂ), ∀ y ∈ offBd O.Φ k σ, infSq O.Φ k x (τ • u) σ f y ≤ (Real.exp (C * r * τ) * (mbarOf P B (wtR O.L u) r k).nrmInf σ τ f y) ^ 2 := by
  first | exact @GlobalTheory.CovHt.Link.hodge_le_exp_nrmInf | exact GlobalTheory.CovHt.Link.hodge_le_exp_nrmInf | (intros; apply GlobalTheory.CovHt.Link.hodge_le_exp_nrmInf <;> assumption)
end _root_.GlobalTheory.T

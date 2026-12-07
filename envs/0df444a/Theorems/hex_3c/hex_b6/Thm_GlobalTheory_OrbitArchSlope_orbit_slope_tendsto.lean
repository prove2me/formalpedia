-- Prove2me | Theorems.hex_3c.hex_b6.Thm_GlobalTheory_OrbitArchSlope_orbit_slope_tendsto
-- name    : GlobalTheory.OrbitArchSlope.orbit_slope_tendsto
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:09:46.226484+00:00
-- url     : https://prove2.me/theorems/3cb65b62-efe7-5f02-89a8-306308b8a4e6
-- title:
--   Orbit Arch Slope: orbit slope tendsto
-- statement:
--   The Orbit Arch Slope construction uses the orbit slope tendsto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLineDerivativeSchwartz.lean#L23-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLineDerivativeSchwartz.lean#L23-L65

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_15.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ImportsExtra
import Definitions.hex_6f.hex_b3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapTop
import Definitions.hex_0c.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SpanSchwartzBruhatProductEqTop
import Definitions.hex_70.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLineDerivativeSchwartz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK Filter Topology
open GlobalTheory GlobalTheory.OrbitArchSlope

theorem GlobalTheory.OrbitArchSlope.orbit_slope_tendsto : KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (R : RealMaps F a a') (Rf : FinMaps F a a'), IsMatched B G X om om' R Rf → ∀ γ ∈ Lines σ G.W, ∀ (f : SInf F (Fin a' × Fin (a + a'))) (u : ℝ → SInf F (Fin a' × Fin (a + a'))), (∀ t : ℝ, ∀ g ∈ SB (Fin a' × Fin (a + a') → Af F), om' (1, γ (Multiplicative.ofAdd t)) (pureA F f g) = pureA F (u t) g) → ∃ u₁ : SInf F (Fin a' × Fin (a + a')), Tendsto (fun t : ℝ => t⁻¹ • (u t - u 0)) (𝓝[≠] 0) (𝓝 u₁) := by sorry

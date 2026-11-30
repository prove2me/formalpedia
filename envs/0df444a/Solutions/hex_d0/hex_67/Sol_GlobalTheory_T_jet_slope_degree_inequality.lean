-- Prove2me | solution 1 for GlobalTheory.T.jet_slope_degree_inequality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:51:34.579421+00:00
-- url     : https://prove2.me/submissions/6e04d493-0d4b-4dc4-8901-5a30d87d8052

import Mathlib
import Definitions.hex_3c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetSlopeDegreeInequality
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_db.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetSlopeDegreeInequalityStatement
import Theorems.hex_0b.hex_63.Thm_GlobalTheory_SlopeFilt_slope_filt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LieHt
open scoped ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (m : ℕ) (h : HermFam K (Fin m → K)) (L : Submodule (𝓞 K) (Fin m → K)) (x : Fin m → K) (n : ℕ) (ν : ℝ) (β : ℕ → (K →+* ℂ) → ℝ), Full L → x ≠ 0 → (∀ i σ, i ≤ n → 0 < β i σ) → JetSys h L x n ν β → ((n : ℝ) + 1) * ν ≤ ∑ i ∈ Finset.range (n + 1), (-(i : ℝ) * deg h (lineLat L x) + meanLog K (β i)) := by
  first | exact @GlobalTheory.SlopeFilt.slope_filt | exact GlobalTheory.SlopeFilt.slope_filt | (intros; apply GlobalTheory.SlopeFilt.slope_filt <;> assumption)
end _root_.GlobalTheory.T

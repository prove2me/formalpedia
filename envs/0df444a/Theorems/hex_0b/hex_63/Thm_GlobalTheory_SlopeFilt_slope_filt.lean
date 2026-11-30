-- Prove2me | Theorems.hex_0b.hex_63.Thm_GlobalTheory_SlopeFilt_slope_filt
-- name    : GlobalTheory.SlopeFilt.slope_filt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:00:54.486612+00:00
-- url     : https://prove2.me/theorems/0b639546-876a-526f-9737-dacc71e7e326
-- title:
--   Slope Filt: slope filt
-- statement:
--   The Slope Filt construction uses the slope filt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetSlopeDegreeInequality.lean#L26-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetSlopeDegreeInequality.lean#L26-L158

import Mathlib
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_eb.hex_a5.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ArakelovDegreeEqDegreeOfFamily
import Definitions.hex_23.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeSpanIntersectionSubspaceStatement
import Definitions.hex_bc.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankInfKerAddOneOfNeZeroStatement
import Definitions.hex_61.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelLemmaSmallVectorStatement
import Definitions.hex_7f.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeLineLatticeEqLogIndexStatement
import Definitions.hex_52.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogIndexSubLogNormEqStatement
import Definitions.hex_53.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneLeNormMulPowIdealStatement
import Definitions.hex_3c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetSlopeDegreeInequality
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
open GlobalTheory GlobalTheory.SlopeFilt

theorem GlobalTheory.SlopeFilt.slope_filt : ∀ (K : Type) [Field K] [NumberField K] (m : ℕ) (h : HermFam K (Fin m → K))
    (L : Submodule (𝓞 K) (Fin m → K)) (x : Fin m → K) (n : ℕ) (ν : ℝ) (β : ℕ → (K →+* ℂ) → ℝ),
    Full L → x ≠ 0 → (∀ i σ, i ≤ n → 0 < β i σ) → JetSys h L x n ν β →
    ((n : ℝ) + 1) * ν ≤ ∑ i ∈ Finset.range (n + 1), (-(i : ℝ) * deg h (lineLat L x) + meanLog K (β i)) := by sorry

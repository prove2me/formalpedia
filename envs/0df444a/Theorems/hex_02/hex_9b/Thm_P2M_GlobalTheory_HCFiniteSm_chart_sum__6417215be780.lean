-- Prove2me | Theorems.hex_02.hex_9b.Thm_P2M_GlobalTheory_HCFiniteSm_chart_sum__6417215be780
-- name    : P2M_GlobalTheory_HCFiniteSm_chart_sum__6417215be780
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T07:13:17.041339+00:00
-- url     : https://prove2.me/theorems/029ba43f-c388-5216-9023-3c350cc4f2fa
-- title:
--   P2 M Global Theory HCFinite Sm chart sum  6417215be780: P2 M Global Theory HCFinite Sm chart sum  6417215be780
-- statement:
--   The P2 M Global Theory HCFinite Sm chart sum  6417215be780 construction uses the P2 M Global Theory HCFinite Sm chart sum  6417215be780 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAlphaSmoothingFinite.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAlphaSmoothingFinite.lean#L20-L24

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_66.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SetIntegralNormRmulLe
import Definitions.hex_10.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousIntegralInvMulOfLocallyIntegrable
import Definitions.hex_36.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasKOp
import Definitions.hex_30.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartLeftInvariantLaplacianOpPowEqIterate
import Definitions.hex_84.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTestFunctionReproducingLaplacianPolySolutiStatement
import Definitions.hex_7d.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLaplacianPolynomialKillsHarishChandraFinitStatement
import Definitions.hex_12.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlphaSmoothingFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.CuspQuot GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace MeasureTheory
open GlobalTheory.HCAlpha
open scoped ContDiff
open GlobalTheory GlobalTheory.HCFiniteSm

theorem P2M_GlobalTheory_HCFiniteSm_chart_sum__6417215be780 {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ} (s : Finset ℕ) (c : ℕ → ℂ)
    (ψ : ℕ → Sm E a) (g : GA E a) {y : Lie E a} (hy : y ∈ invSet E a) :
    chart (∑ k ∈ s, c k • ψ k).1 g y = ∑ k ∈ s, c k * chart (ψ k).1 g y := by sorry

alias «GlobalTheory».«HCFiniteSm».«chart_sum'» := P2M_GlobalTheory_HCFiniteSm_chart_sum__6417215be780

-- Prove2me | Theorems.hex_30.hex_99.Thm_GlobalTheory_liesOver_span_of_natCast_mem_heightOne
-- name    : GlobalTheory.liesOver_span_of_natCast_mem_heightOne
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:37:45.32974+00:00
-- url     : https://prove2.me/theorems/3099e4f2-8f62-545e-bdc7-cbdedaaa9e4b
-- title:
--   Global Theory: lies Over span of nat Cast mem height One
-- statement:
--   The Global Theory construction uses the lies Over span of nat Cast mem height One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LiesOverSpanOfNatCastMemHeightOne.lean#L7-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LiesOverSpanOfNatCastMemHeightOne.lean#L7-L15

import Mathlib
import Definitions.hex_27.hex_89.Def_Formalism_LocalToGlobal_Columns_ScaledRamifiedLattice
import Definitions.hex_94.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LiesOverSpanOfNatCastMemHeightOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Col
open GlobalTheory

theorem GlobalTheory.liesOver_span_of_natCast_mem_heightOne {E : Type} [Field E] [NumberField E] {p : ℕ} (hp : p.Prime)
    (P : HeightOneSpectrum (𝓞 E)) (h : ((p : ℕ) : 𝓞 E) ∈ P.asIdeal) :
    P.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by sorry

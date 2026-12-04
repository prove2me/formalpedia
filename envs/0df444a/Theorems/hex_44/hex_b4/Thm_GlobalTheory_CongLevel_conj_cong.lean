-- Prove2me | Theorems.hex_44.hex_b4.Thm_GlobalTheory_CongLevel_conj_cong
-- name    : GlobalTheory.CongLevel.conj_cong
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T10:14:13.10703+00:00
-- url     : https://prove2.me/theorems/44b439da-2749-532f-abe3-c683f9c6c36f
-- title:
--   Cong Level: conj cong
-- statement:
--   The Cong Level construction uses the conj cong property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemParahoricOfTrivialReduction.lean#L216-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemParahoricOfTrivialReduction.lean#L216-L221

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_0a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemParahoricOfTrivialReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.CongLevel
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ)
omit [StarRing E]

theorem GlobalTheory.CongLevel.conj_cong {N : ℕ} (L : Submodule (𝓞 E) (Sp E N)) (g h : Sp E N ≃ₗ[E] Sp E N) (hh : h ∈ stabL E N L)
    (hc : ∀ x ∈ L, (q : E)⁻¹ • (g x - x) ∈ L) : ∀ x ∈ L, (q : E)⁻¹ • ((h⁻¹ * g * h) x - x) ∈ L := by sorry

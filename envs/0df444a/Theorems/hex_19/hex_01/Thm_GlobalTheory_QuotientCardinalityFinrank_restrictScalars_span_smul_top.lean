-- Prove2me | Theorems.hex_19.hex_01.Thm_GlobalTheory_QuotientCardinalityFinrank_restrictScalars_span_smul_top
-- name    : GlobalTheory.QuotientCardinalityFinrank.restrictScalars_span_smul_top
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T03:34:09.982356+00:00
-- url     : https://prove2.me/theorems/1901bf9f-1fbf-507d-8649-3ef243db30dc
-- title:
--   Quotient Cardinality Finrank: restrict Scalars span smul top
-- statement:
--   The Quotient Cardinality Finrank construction uses the restrict Scalars span smul top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RemainderTermSummable.lean#L80-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RemainderTermSummable.lean#L80-L87

import Mathlib
import Definitions.hex_f2.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsEtLevOver
import Definitions.hex_03.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardTorsionBySetPowOfDivisibleNumberFieldStatement
import Definitions.hex_87.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowEqOfIsAlgClosedStatement
import Definitions.hex_4f.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RemainderTermSummable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.EtLev
open scoped TensorProduct
open GlobalTheory GlobalTheory.QuotientCardinalityFinrank

theorem GlobalTheory.QuotientCardinalityFinrank.restrictScalars_span_smul_top (K : Type) [Field K] [NumberField K] (L : Type) [AddCommGroup L]
    [Module (𝓞 K) L] (n : ℕ) :
    (Ideal.span {((n : ℕ) : 𝓞 K)} • ⊤ : Submodule (𝓞 K) L).restrictScalars ℤ =
      (Ideal.span {((n : ℕ) : ℤ)} • ⊤ : Submodule ℤ L) := by sorry

-- Prove2me | Theorems.hex_32.hex_09.Thm_GlobalTheory_FlatCore_MulSpan_mulAt_mem_holSub
-- name    : GlobalTheory.FlatCore.MulSpan.mulAt_mem_holSub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:16:24.902482+00:00
-- url     : https://prove2.me/theorems/3209805a-3ed4-5483-8638-fdabf93814f0
-- title:
--   Mul Span: mul At mem hol Sub
-- statement:
--   The Mul Span construction uses the mul At mem hol Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HorizontalGeneratorZpowMulCuspFormMemSpan.lean#L40-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HorizontalGeneratorZpowMulCuspFormMemSpan.lean#L40-L52

import Mathlib
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_33.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HorizGenZpowMulMemSS
import Definitions.hex_2c.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormsComponentFiniteDimensionalAndSpanned
import Definitions.hex_59.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HorizontalGeneratorZpowMulCuspFormMemSpan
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
open GlobalTheory GlobalTheory.FlatCore GlobalTheory.FlatCore.MulSpan
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt
  GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.FlatCore.MulSpan.mulAt_mem_holSub {Comp : Type} (X : Comp → Data E r) (k0 : Comp) (h : Frame (X k0).Ψ r → ℂ)
    (la la' : ∀ k, Wt (X k).Ψ r) (hh : ∀ Q ∈ (X k0).SS (la k0), (fun y => h y * Q y) ∈ (X k0).SS (la' k0))
    {P : FDSec X} (hP : P ∈ holSub X la) : mulAt X k0 h P ∈ holSub X la' := by sorry

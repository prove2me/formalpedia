-- Prove2me | Theorems.hex_1a.hex_7c.Thm_P2M_GlobalTheory_SymBridge_ComplRes_coe_mul__af11df231c8e
-- name    : P2M_GlobalTheory_SymBridge_ComplRes_coe_mul__af11df231c8e
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:55:23.163625+00:00
-- url     : https://prove2.me/theorems/1a7c88f6-720a-5012-b868-634bcd77052d
-- title:
--   P2 M Global Theory Sym Bridge Compl Res coe mul  af11df231c8e: P2 M Global Theory Sym Bridge Compl Res coe mul  af11df231c8e
-- statement:
--   The P2 M Global Theory Sym Bridge Compl Res coe mul  af11df231c8e construction uses the P2 M Global Theory Sym Bridge Compl Res coe mul  af11df231c8e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ResiduesOfCompletionAtPrimeWithUniformizer.lean#L60-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ResiduesOfCompletionAtPrimeWithUniformizer.lean#L60-L60

import Mathlib
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_0a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResiduesOfCompletionAtPrimeWithUniformizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
open GlobalTheory GlobalTheory.SymBridge GlobalTheory.SymBridge.ComplRes
variable {E k : Type} [Field E] [NumberField E] [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {P : HeightOneSpectrum (𝓞 E)} {q : ℕ} {ι : E →+* k} {ϖ : kˣ}

theorem P2M_GlobalTheory_SymBridge_ComplRes_coe_mul__af11df231c8e (a b : 𝓞 E) : ((a * b : 𝓞 E) : E) = (a : E) * (b : E) := by sorry

alias «GlobalTheory».«SymBridge».«ComplRes».«coe_mul'» := P2M_GlobalTheory_SymBridge_ComplRes_coe_mul__af11df231c8e

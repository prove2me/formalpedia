-- Prove2me | Theorems.hex_0f.hex_23.Thm_GlobalTheory_GLSlice_aeval_qdet_slice
-- name    : GlobalTheory.GLSlice.aeval_qdet_slice
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:47:50.519194+00:00
-- url     : https://prove2.me/theorems/0f23b9f9-f60b-5080-a894-1a1742edb0b2
-- title:
--   GLSlice: aeval qdet slice
-- statement:
--   The GLSlice construction uses the aeval qdet slice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransposeMulIncl.lean#L292-L299
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransposeMulIncl.lean#L292-L299

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_7c.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteModuleGradedQuantumDet
import Definitions.hex_1b.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransposeMulIncl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.GLSlice
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a b : ℕ} (f : Fin b ↪ Fin a)

theorem GlobalTheory.GLSlice.aeval_qdet_slice (g : GA E a) (ψ : Sm E a) (τ : E →+* ℂ) (u : ℂ) (P : Polynomial ℂ) :
    Polynomial.aeval (Formalism.REAL.qdet (Eop (a := b) τ) u) P (slice f g ψ) =
      slice f g (Polynomial.aeval (Formalism.REAL.qdet (fun p q : Fin b => Eop (a := a) τ (f p) (f q)) u) P ψ) := by sorry

-- Prove2me | Theorems.hex_12.hex_1e.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_tensor_sum_expand
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.tensor_sum_expand
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:21:34.030385+00:00
-- url     : https://prove2.me/theorems/121efc1f-339e-589a-b938-afb71ca7272c
-- title:
--   Local Lattice Bases: tensor sum expand
-- statement:
--   The Local Lattice Bases construction uses the tensor sum expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/IntegralTensorBasisLinIndep.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/IntegralTensorBasisLinIndep.lean#L12-L18

import Definitions.hex_db.hex_37.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LocalBasisChangeDecompCompatible
import Definitions.hex_19.hex_a6.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGlob
import Definitions.hex_c3.hex_d5.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_IntegralTensorBasisLinIndep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms NumberField MvPolynomial
variable (D : D7)

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.tensor_sum_expand {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} (κ : ι → Type) [∀ τ, Fintype (κ τ)]
    (y : ∀ τ, κ τ → MvPolynomial (Fin N × Fin N) ℂ) (c : ∀ τ, κ τ → ℂ) :
    Formalism.L2.Forms.ten (fun τ => ∑ i, c τ i • y τ i) =
      ∑ g : (∀ τ, κ τ), (∏ τ, c τ (g τ)) • Formalism.L2.Forms.ten (fun τ => y τ (g τ)) := by sorry

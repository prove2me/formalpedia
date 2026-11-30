-- Prove2me | Theorems.hex_0c.hex_ef.Thm_Formalism_L2_Col_evFr_apply
-- name    : Formalism.L2.Col.evFr_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T03:36:38.934924+00:00
-- url     : https://prove2.me/theorems/0cef2d06-50d2-4c3c-8214-82bc79a477dc
-- title:
--   Col: ev Fr apply
-- statement:
--   The Col construction uses the ev Fr apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/PolyFn.lean#L52-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/PolyFn.lean#L52-L61

import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_e6.hex_8e.Def_Formalism_LocalToGlobal_Divisibility_CoefMod
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Forms Matrix MvPolynomial
open Formalism.L2.DIV (VV)
open scoped ComplexOrder
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.Col.evFr_apply (G : ι → Matrix (Fin n) (Fin n) ℂ) (sh : ι → ℤ) (s : K →+* ℂ)
    (P : MvPolynomial (ι × Fin n × Fin n) K) (y : Frames G) :
    evFr G sh s P y = (∏ τ, (y.1 τ).det ^ sh τ) *
      MvPolynomial.eval₂ s (fun x : ι × Fin n × Fin n => y.1 x.1 x.2.1 x.2.2) P := by sorry

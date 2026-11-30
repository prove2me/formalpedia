-- Prove2me | Theorems.hex_26.hex_c4.Thm_Formalism_L2_Col_evFr_injective
-- name    : Formalism.L2.Col.evFr_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T17:28:58.023136+00:00
-- url     : https://prove2.me/theorems/26c475dc-6279-40df-9f32-1bbbc22ac514
-- title:
--   Col: ev Fr injective
-- statement:
--   The Col construction uses the ev Fr injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/PolyFn.lean#L284-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/PolyFn.lean#L284-L287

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

theorem Formalism.L2.Col.evFr_injective (G : ι → Matrix (Fin n) (Fin n) ℂ) (sh : ι → ℤ) (s : K →+* ℂ) (o : Frames G) :
    Function.Injective (evFr (K := K) G sh s) := by sorry

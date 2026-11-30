-- Prove2me | Theorems.hex_1f.hex_5c.Thm_Formalism_L2_Col_unitary_udv
-- name    : Formalism.L2.Col.unitary_udv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T18:08:47.992646+00:00
-- url     : https://prove2.me/theorems/1f5c3d82-363c-57d0-88d0-5cae1f6ef7e1
-- title:
--   Col: unitary udv
-- statement:
--   The Col construction uses the unitary udv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/PolyFn.lean#L156-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/PolyFn.lean#L156-L166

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
variable {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.Col.unitary_udv (u v : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ) (hu : uᴴ * u = 1) (hv : vᴴ * v = 1)
    (hd : ∀ c, star (d c) * d c = 1) : (u * diagonal d * v)ᴴ * (u * diagonal d * v) = 1 := by sorry

-- Prove2me | Theorems.hex_45.hex_b4.Thm_Formalism_L2_Col_til_tmv_padM_ext
-- name    : Formalism.L2.Col.til_tmv_padM_ext
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:15:58.560173+00:00
-- url     : https://prove2.me/theorems/45b4d03f-ac9b-5d25-ab06-67d69f972bf6
-- title:
--   Col: til tmv pad M ext
-- statement:
--   The Col construction uses the til tmv pad M ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedTilA.lean#L80-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedTilA.lean#L80-L91

import Definitions.hex_63.hex_5a.Def_Formalism_LocalToGlobal_Columns_RecLevelCls
import Definitions.hex_40.hex_e8.Def_Formalism_LocalToGlobal_Columns_TiedTilA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
variable {R : Type} [CommRing R] {n : ℕ}

theorem Formalism.L2.Col.til_tmv_padM_ext (ι : Matrix (Fin (n + 1)) (Fin n) R) (hι1 : ∀ a b : Fin n, ι a.castSucc b = if a = b then 1 else 0)
    (hι2 : ∀ b : Fin n, ι (Fin.last n) b = 0) (z : Fin (n + 1) → R) (hz1 : ∀ a : Fin n, z a.castSucc = 0)
    (y : Matrix (Fin n) (Fin n) R) : padM R n y * ι = ι * y ∧ padM R n y *ᵥ z = z := by sorry

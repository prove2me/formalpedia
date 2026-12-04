-- Prove2me | Theorems.hex_3e.hex_37.Thm_Formalism_L2_Col_til_tmv_pullV
-- name    : Formalism.L2.Col.til_tmv_pullV
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:21:10.57522+00:00
-- url     : https://prove2.me/theorems/3e3795fc-4e63-5b97-a403-ed03d4181c2d
-- title:
--   Col: til tmv pull V
-- statement:
--   The Col construction uses the til tmv pull V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedTilA.lean#L112-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedTilA.lean#L112-L121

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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]

theorem Formalism.L2.Col.til_tmv_pullV {n : ℕ} (y : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) (v : Fin (n + 1) → E) :
    pullV (padA F E n y) v =
      Fin.snoc (α := fun _ => E ⊗[F] Formalism.L2.Herm.Af F) (pullV y (initL E n v)) (iA F E (v (Fin.last n))) := by sorry

-- Prove2me | Theorems.hex_29.hex_64.Thm_Formalism_L2_GlobalTheoryTheory_Br_tf_ten
-- name    : Formalism.L2.GlobalTheoryTheory.Br.tf_ten
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T18:59:23.691383+00:00
-- url     : https://prove2.me/theorems/29648869-a8e0-5c05-b1d0-634fb8bb962d
-- title:
--   Br: tf ten
-- statement:
--   The Br construction uses the tf ten property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/BlkFockLe.lean#L143-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/BlkFockLe.lean#L143-L148

import Definitions.hex_da.hex_f3.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_NfAllBrTenLe
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_39.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_BlkFockLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open MvPolynomial Matrix
open scoped ComplexOrder

theorem Formalism.L2.GlobalTheoryTheory.Br.tf_ten {ι : Type} [Fintype ι] {n : ℕ} (f g : ι → MvPolynomial (Fin n × Fin n) ℂ) :
    Formalism.REAL.fockF (Formalism.MainNotions.product_first_zeroth_parts.ten f) (Formalism.MainNotions.product_first_zeroth_parts.ten g) = ∏ τ, Formalism.REAL.fockF (f τ) (g τ) := by sorry

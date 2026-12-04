-- Prove2me | Theorems.hex_37.hex_e0.Thm_Formalism_L2_GlobalTheoryTheory_Br_tf_quad
-- name    : Formalism.L2.GlobalTheoryTheory.Br.tf_quad
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T18:45:36.267932+00:00
-- url     : https://prove2.me/theorems/37e07a1b-df86-566e-a1fa-f2be42b56b04
-- title:
--   Br: tf quad
-- statement:
--   The Br construction uses the tf quad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/BlkFockLe.lean#L76-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/BlkFockLe.lean#L76-L84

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
variable {σ : Type}

theorem Formalism.L2.GlobalTheoryTheory.Br.tf_quad {k : ℕ} (w : Fin k → MvPolynomial σ ℂ) (x : Fin k → ℂ) :
    star x ⬝ᵥ (Matrix.of fun i j => Formalism.REAL.fockF (w j) (w i)) *ᵥ x =
      Formalism.REAL.fockF (∑ j, x j • w j) (∑ i, x i • w i) := by sorry

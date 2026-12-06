-- Prove2me | Theorems.hex_12.hex_a4.Thm_Formalism_L2_GlobalTheoryTheory_Br_transpose_gFull_eq_dOT_of_eq_transpose
-- name    : Formalism.L2.GlobalTheoryTheory.Br.transpose_gFull_eq_dOT_of_eq_transpose
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T23:00:37.519799+00:00
-- url     : https://prove2.me/theorems/12a46e9a-5b91-5d48-b5e5-98bfab7eeac2
-- title:
--   Br: transpose g Full eq d OT of eq transpose
-- statement:
--   The Br construction uses the transpose g Full eq d OT of eq transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/BrOneGFull.lean#L33-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/BrOneGFull.lean#L33-L47

import Definitions.hex_92.hex_19.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_BlockActEqBlkRow
import Definitions.hex_d1.hex_d0.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_BrOneGFull
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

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
open MvPolynomial Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Matrix Formalism.UG
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}

theorem Formalism.L2.GlobalTheoryTheory.Br.transpose_gFull_eq_dOT_of_eq_transpose (o' : Matrix (Fin (D.R.N D.R.m - 1)) (Fin (D.R.N D.R.m - 1)) ℂ) (g : GL (Fin (D.R.N D.R.m - 1)) ℂ)
    (hg : (g : Matrix _ _ ℂ) = o'ᵀ) : ((gFull D u g : GL (Fin (D.R.N D.R.m)) ℂ) : Matrix _ _ ℂ)ᵀ = dOT u o' := by sorry

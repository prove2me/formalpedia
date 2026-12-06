-- Prove2me | Theorems.hex_16.hex_ef.Thm_Formalism_L2_GlobalTheoryTheory_Br_norm_sqrtT_sq
-- name    : Formalism.L2.GlobalTheoryTheory.Br.norm_sqrtT_sq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T18:48:11.782686+00:00
-- url     : https://prove2.me/theorems/16efe12e-d3a4-502c-9ed9-64b53838e006
-- title:
--   Br: norm sqrt T sq
-- statement:
--   The Br construction uses the norm sqrt T sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/NormalFormAgree.lean#L49-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/NormalFormAgree.lean#L49-L54

import Definitions.hex_4e.hex_66.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_MapMemCSpanOfRat
import Definitions.hex_77.hex_b1.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_NormalFormAgree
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
open MvPolynomial Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Matrix
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}

theorem Formalism.L2.GlobalTheoryTheory.Br.norm_sqrtT_sq (d : ℤ) : ‖(((sqrtT D u) ^ d : ℂˣ) : ℂ)‖ ^ 2 = ((D.mem u).A.T : ℝ) ^ d := by sorry

-- Prove2me | Theorems.hex_23.hex_da.Thm_Formalism_L2_GlobalTheoryTheory_Br_normal_form_agree
-- name    : Formalism.L2.GlobalTheoryTheory.Br.normal_form_agree
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T18:47:16.734807+00:00
-- url     : https://prove2.me/theorems/23dad6b3-e250-5cea-a664-c195fe5b3e66
-- title:
--   Br: normal form agree
-- statement:
--   The Br construction uses the normal form agree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/NormalFormAgree.lean#L46-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/NormalFormAgree.lean#L46-L47

import Definitions.hex_4e.hex_66.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_MapMemCSpanOfRat
import Definitions.hex_77.hex_b1.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_NormalFormAgree
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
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

theorem Formalism.L2.GlobalTheoryTheory.Br.normal_form_agree {ι : Type} [Fintype ι] {n : ℕ} (lam : ι → DomWeight n) (p : MvPolynomial (ι × Fin n × Fin n) ℂ) :
    Formalism.MainNotions.product_first_zeroth_parts.nfAll lam p p = Formalism.L2.Forms.nfAll lam p p := by sorry

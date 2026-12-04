-- Prove2me | Theorems.hex_12.hex_57.Thm_Formalism_L2_GlobalTheoryTheory_Br_ext_form
-- name    : Formalism.L2.GlobalTheoryTheory.Br.ext_form
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T17:30:39.447487+00:00
-- url     : https://prove2.me/theorems/1257ee39-9c8b-56ff-9b23-2661aab3be75
-- title:
--   Br: ext form
-- statement:
--   The Br construction uses the ext form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/FormsOfLatticeExtension.lean#L647-L687
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/FormsOfLatticeExtension.lean#L647-L687

import Definitions.hex_eb.hex_ed.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ValuationClassTranslateMem
import Definitions.hex_51.hex_b2.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ClassMapEstimateOfPartial
import Definitions.hex_69.hex_52.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ExistsOnOfPosDef
import Definitions.hex_09.hex_13.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_TilEqLevel
import Definitions.hex_7f.hex_d4.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_DefNOfFact
import Definitions.hex_59.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_FormsOfLatticeExtension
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
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open Formalism.L2.GlobalTheoryTheory.LocalLatticeBases (frameTranslate)
open Formalism.MainNotions.product_first_zeroth_parts TensorProduct
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}

theorem Formalism.L2.GlobalTheoryTheory.Br.ext_form (Tf : FormsTiedSym D u Ch chOf) {R : Type} [CommRing R] (φ : D.host.E →+* R)
    (P : Matrix (Fin (D.R.N D.R.m - 1)) (Fin (D.R.N D.R.m)) D.host.E) (hP1 : P * iXm D = 1) (hPz : P *ᵥ Tf.til.z0 = 0)
    (k : Matrix (Fin (D.R.N D.R.m - 1)) (Fin (D.R.N D.R.m - 1)) R) (G : Matrix (Fin (D.R.N D.R.m)) (Fin (D.R.N D.R.m)) R)
    (hE : IsExt D Tf.til.z0 φ k G) :
    G = (iXm D).map φ * k * P.map φ + (1 - (iXm D * P).map φ) := by sorry

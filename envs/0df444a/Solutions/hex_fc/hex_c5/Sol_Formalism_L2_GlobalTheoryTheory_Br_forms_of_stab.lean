-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Br.forms_of_stab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T18:45:11.444064+00:00
-- url     : https://prove2.me/submissions/76785fde-7d52-4a17-bd63-27fffa579525

import Definitions.hex_eb.hex_ed.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ValuationClassTranslateMem
import Definitions.hex_51.hex_b2.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ClassMapEstimateOfPartial
import Definitions.hex_69.hex_52.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ExistsOnOfPosDef
import Definitions.hex_09.hex_13.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_TilEqLevel
import Definitions.hex_7f.hex_d4.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_DefNOfFact
import Definitions.hex_59.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_FormsOfLatticeExtension
import Theorems.hex_c4.hex_3a.Thm_Formalism_L2_GlobalTheoryTheory_Br_fic_of_stab
import Theorems.hex_c2.hex_ba.Thm_Formalism_L2_GlobalTheoryTheory_Br_pt_val
import Theorems.hex_b1.hex_a4.Thm_Formalism_L2_GlobalTheoryTheory_Br_embT_sig
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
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
open Formalism.MainNotions.product_first_zeroth_parts
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}
namespace Formalism.L2.GlobalTheoryTheory.Br
theorem _root_.solution (Tf : FormsTiedSym D u Ch chOf) (hL : Formalism.L2.Rows.LowerMapTieS Tf) (hS : StabCompS Tf) :
    ∀ φ ∈ (D.fm u).Fi D.R.m, Pt D u φ ∈ (D.fm u).ptC := by
  intro φ hφ
  rw [Tf.valP.ptC]
  exact fic_of_stab Tf.clsP.lev (embT D) (embT_sig (D := D)) (sgT u) Tf.clsP.y Tf.clsP.y_bij _
    (fun c γ hγ κ h y y' hy => hS φ hφ c γ hγ κ h y y' hy)
    (fun c => by obtain ⟨Q, hQ, e⟩ := pt_val Tf hL φ hφ c; exact Submodule.mem_map.2 ⟨Q, hQ, e.symm⟩)
end Formalism.L2.GlobalTheoryTheory.Br

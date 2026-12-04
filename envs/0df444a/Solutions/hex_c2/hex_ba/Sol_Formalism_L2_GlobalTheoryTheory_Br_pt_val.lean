-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Br.pt_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T18:06:41.623636+00:00
-- url     : https://prove2.me/submissions/ea81954c-43cf-4e7a-b4cc-fbc56639cb52

import Definitions.hex_eb.hex_ed.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ValuationClassTranslateMem
import Definitions.hex_51.hex_b2.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ClassMapEstimateOfPartial
import Definitions.hex_69.hex_52.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ExistsOnOfPosDef
import Definitions.hex_09.hex_13.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_TilEqLevel
import Definitions.hex_7f.hex_d4.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_DefNOfFact
import Definitions.hex_59.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_FormsOfLatticeExtension
import Theorems.hex_db.hex_a2.Thm_Formalism_L2_GlobalTheoryTheory_Br_brTen_memS
import Theorems.hex_d7.hex_d5.Thm_Formalism_L2_Forms_CSpan_shW
import Theorems.hex_52.hex_8d.Thm_Formalism_L2_Forms_LowerMapTie_pt_eq
import Theorems.hex_cd.hex_4e.Thm_Formalism_L2_GlobalTheoryTheory_Br_LowerMapTieSym_pt_eq
import Theorems.hex_8d.hex_ae.Thm_Formalism_L2_GlobalTheoryTheory_Br_bZ_isUnitS
import Theorems.hex_ed.hex_19.Thm_Formalism_L2_GlobalTheoryTheory_Br_lowerMapTieSym_of
import Theorems.hex_aa.hex_b1.Thm_Formalism_L2_GlobalTheoryTheory_Br_val_repS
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
theorem _root_.solution (Tf : FormsTiedSym D u Ch chOf) (hL : Formalism.L2.Rows.LowerMapTieS Tf) (φ : Fn D u D.R.m)
    (hφ : φ ∈ (D.fm u).Fi D.R.m) (c : (D.fm u).clsP) :
    ∃ Q ∈ Formalism.L2.Forms.CSpan (sgT u), Tf.valP.eW (Pt D u φ) c = fnOf (gramC (gramP D) (embT D)) (shiftOf (sgT u)) 1 Q := by
  obtain ⟨P, hP, hv⟩ := val_repS Tf φ hφ c
  rw [LowerMapTieSym.pt_eq (lowerMapTieSym_of Tf hL) (bZ_isUnitS Tf) φ c P hP hv]
  refine ⟨_, ?_, rfl⟩
  have h := brTen_memS Tf hP
  unfold sgT
  rw [CSpan_shW]
  exact h
end Formalism.L2.GlobalTheoryTheory.Br

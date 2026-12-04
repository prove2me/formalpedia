-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Br.extLevK_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:18:46.405066+00:00
-- url     : https://prove2.me/submissions/295b79d7-bdaa-4cda-8683-3fb324d913e3

import Definitions.hex_eb.hex_ed.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ValuationClassTranslateMem
import Definitions.hex_51.hex_b2.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ClassMapEstimateOfPartial
import Definitions.hex_69.hex_52.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ExistsOnOfPosDef
import Definitions.hex_09.hex_13.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_TilEqLevel
import Definitions.hex_7f.hex_d4.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_DefNOfFact
import Definitions.hex_59.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_FormsOfLatticeExtension
import Theorems.hex_77.hex_4b.Thm_Formalism_L2_GlobalTheoryTheory_Br_extUA
import Theorems.hex_a2.hex_61.Thm_Formalism_L2_GlobalTheoryTheory_Br_til_ext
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
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}
open TensorProduct
set_option maxHeartbeats 4000000
namespace Formalism.L2.GlobalTheoryTheory.Br
theorem _root_.solution (Tf : FormsTiedSym D u Ch chOf) (hL : ExtLevL Tf) : ExtLevK Tf := by
  intro κ
  obtain ⟨g, hg, hu⟩ := til_ext Tf (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) κ.1.1
  have hdet : IsUnit (κ.1.1).det := (Matrix.isUnit_iff_isUnit_det _).mp κ.1.isUnit
  obtain ⟨G, hGg⟩ : ∃ G : GL (Fin (D.R.N D.R.m)) (D.host.E ⊗[D.host.F] FiniteAdeleRing (𝓞 D.host.F) D.host.F), G.1 = g :=
    ⟨((Matrix.isUnit_iff_isUnit_det g).mpr (hu hdet)).unit, rfl⟩
  rw [← hGg] at hg
  have hκU := ((Tf.clsP.lev.U_eq κ.1).1 κ.2).1
  have hUP : G ∈ UPts (sigD D) (gramN D D.R.m le_rfl) (FiniteAdeleRing (𝓞 D.host.F) D.host.F) :=
    extUA Tf κ.1.1 hκU G.1 hg
  obtain ⟨hloc, hchi⟩ := hL κ G hg hUP
  have hGU : G ∈ (Tf.cls D.R.m le_rfl (Or.inr rfl)).lev.U := ((Tf.cls D.R.m le_rfl (Or.inr rfl)).lev.U_eq G).2 ⟨hUP, hloc⟩
  exact ⟨⟨G, hGU⟩, hg, hchi hGU⟩
end Formalism.L2.GlobalTheoryTheory.Br

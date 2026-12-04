-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.slice_value_off_summand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:58:08.398211+00:00
-- url     : https://prove2.me/submissions/6e8f270f-00b9-4326-b99f-24f1da83f26b

import Definitions.hex_12.hex_d6.Def_Formalism_LocalToGlobal_Columns_SliceIntegralDeltaNeBot
import Definitions.hex_45.hex_c7.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticePropsOfModel
import Definitions.hex_d6.hex_64.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticeOfRankSlopeLength
import Definitions.hex_ba.hex_c2.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_SlopeRamifiedInducedPrimeField
import Theorems.hex_78.hex_bc.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_group_rep_transport_value
import Theorems.hex_fd.hex_a0.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_t2sRep_ac
import Theorems.hex_9c.hex_d2.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_class_rep_group_elem_unique
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.HN Formalism.HermitianLatticesTheory Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.Col NumberField Module
variable {D : D7} {u : D.what₂.Word}
open Classical Formalism.L2.Forms
variable (Tf : FormsTied D u) (hE : DiamondElementsExist Tf)
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (hS : Formalism.MainNotions.product_first_zeroth_parts.admS D u) (F : (∀ v, t2sG D u v) → t2sW Tf hE) (g : ∀ v, t2sG D u v)
    (c : (D.mem u).C.cls 0) (hg : g ≠ t2sH Tf hE c) :
    (D.fm u).emb 0 (t2sRho Tf hE g (F g : ((D.fm u).lat 0).V)) c = 0 := by
  obtain ⟨e, he⟩ := group_rep_transport_value Tf hE g c
  rw [he]
  have hn : t2sRep Tf hE (t2sAc Tf hE g c) ≠ t2sAc Tf hE g c := by
    intro h
    rw [t2sRep_ac] at h
    exact hg (class_rep_group_elem_unique Tf hE hS h.symm)
  rw [(F g).2 _ hn, map_zero]
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases

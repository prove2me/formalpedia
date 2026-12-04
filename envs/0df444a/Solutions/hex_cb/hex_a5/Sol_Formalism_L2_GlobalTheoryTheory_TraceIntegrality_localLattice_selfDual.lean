-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.localLattice_selfDual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:53:14.273432+00:00
-- url     : https://prove2.me/submissions/8655df58-6871-4efe-bc4e-ce656fdaa220

import Definitions.hex_f5.hex_87.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTie
import Definitions.hex_4c.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieP
import Theorems.hex_c3.hex_88.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_dual_le_of_split
import Theorems.hex_8c.hex_a5.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_span_top_of_split
import Theorems.hex_c8.hex_55.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_clsLatP_int
import Theorems.hex_11.hex_2a.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_clsLat_index
import Theorems.hex_e1.hex_8a.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_clsLat_int
import Theorems.hex_38.hex_b3.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_dualSub_eq
import Theorems.hex_ef.hex_8a.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_finrank_E
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.L2.Herm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution {D : D7} (X : FullTied D) (u : D.what₂.Word) (c : (D.fm u).clsP) :
    Submodule.IsLattice D.host.E ((X.atT u).lattice₂ c) ∧ Formalism.MainNotions.flipTwoThree.LatT D.sp.X' 1 ((X.atT u).lattice₂ c) := by
  have hT0 : (D.mem u).A.T ≠ 0 := (D.mem u).A.T_prime.ne_zero
  have horth : ∀ x, (D.sp.X D.R.m).hT (D.sp.iX' x) (X.atT u).z0 = 0 := by
    intro x
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 (X.atT u).cocycle_zero_mem_invariants
    rw [← ht, map_smul, D.sp.z_orth, smul_zero]
  set L := D.clsLat u D.R.m ((D.fm u).til c)
  have hint : L ≤ Formalism.HermitianLatticesTheory.dual (D.sp.X D.R.m).hT L := by
    intro x hx
    have := clsLat_int X u D.R.m le_rfl _ x hx
    rw [dualSub_eq] at this
    exact this
  have hidx : L.toAddSubgroup.relIndex (Formalism.HermitianLatticesTheory.dual (D.sp.X D.R.m).hT L).toAddSubgroup =
      (D.mem u).A.T ^ Module.finrank ℚ D.host.E := by
    have := clsLat_index X u D.R.m le_rfl ((D.fm u).til c)
    rw [dualSub_eq] at this
    rw [this, finrank_E]; rfl
  have htil := ((X.atT u).til_tie c).1
  have hle := dual_le_of_split (D.sp.X D.R.m) D.sp.X' D.sp.iX' D.sp.iX'_isom (X.atT u).z0 horth
    (D.mem u).A.T hT0 (X.atT u).hermitianForm_lastCoordinateUniformizerVector_self ((X.atT u).tilG c).1 ((X.atT u).tilG c).2 L hint hidx _ htil
  have hsp := span_top_of_split (D.sp.X D.R.m) D.sp.X' D.sp.iX' D.sp.iX'_isom (X.atT u).z0 horth
    (D.mem u).A.T hT0 (X.atT u).hermitianForm_lastCoordinateUniformizerVector_self ((X.atT u).tilG c).1 L (D.clsLat_lat u D.R.m _).span_eq_top _ htil
  refine ⟨⟨?_, hsp⟩, clsLatP_int X u c, ?_⟩
  ·
    have hfgM : (Formalism.HermitianLatticesTheory.gmap ((X.atT u).tilG c).1 L).FG := (D.clsLat_lat u D.R.m _).fg.map _
    have hle' : ((X.atT u).lattice₂ c).map (D.sp.iX'.restrictScalars (𝓞 D.host.E)) ≤
        Formalism.HermitianLatticesTheory.gmap ((X.atT u).tilG c).1 L := by rw [htil]; exact le_sup_left
    have hn : IsNoetherian (𝓞 D.host.E) (Formalism.HermitianLatticesTheory.gmap ((X.atT u).tilG c).1 L) :=
      isNoetherian_of_fg_of_noetherian _ hfgM
    have hfg := isNoetherian_submodule.1 hn _ hle'
    refine Submodule.fg_of_fg_map_injective _ ?_ hfg
    intro a b hab
    have h0 : D.sp.iX' (a - b) = 0 := by rw [map_sub]; exact sub_eq_zero.2 hab
    refine sub_eq_zero.1 (D.sp.X'.nondeg.2 _ fun x => ?_)
    rw [← D.sp.iX'_isom, h0, map_zero]
  · rw [dualSub_eq]
    exact AddSubgroup.relIndex_eq_one.2 ((Submodule.toAddSubgroup_le _ _).2 hle)
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality

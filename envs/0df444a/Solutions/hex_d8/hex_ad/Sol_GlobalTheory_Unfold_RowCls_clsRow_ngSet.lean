-- Prove2me | solution 1 for GlobalTheory.Unfold.RowCls.clsRow_ngSet
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:09:10.084164+00:00
-- url     : https://prove2.me/submissions/990896e3-fa53-4a69-b45a-96533979a53c

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_a8.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CorankRelation
import Definitions.hex_77.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NonGenericTermClassesEqRowsInDoubleCoset
import Theorems.hex_77.hex_df.Thm_Formalism_L2_SG_NGCut_CorankRelation_corankOne_equivalence_holds
import Theorems.hex_d6.hex_f3.Thm_GlobalTheory_Unfold_RowCls_nonGeneric_terms_same_coset_corank_one
import Theorems.hex_fb.hex_9a.Thm_GlobalTheory_Unfold_RowCls_one_mem_NRat
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Unfold GlobalTheory.Unfold.RowCls
variable {D : D7} {X : HidaSetting D} {Y : Full X} {u u' : D.what₂.Word}
theorem solution : ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word), ConcTie X Y →
    ClsRow (Y.tO u u').ngSet (clsOf Y u u') := by
  intro D X Y u u' hT t ht t' ht' hn
  obtain ⟨hR, hS, hTr⟩ := Formalism.L2.SG.NGCut.CorankRelation.corankOne_equivalence_holds D X Y u u' hT
  have hiff : clsOf Y u u' t = clsOf Y u u' t' ↔
      ((Y.tO u u').rowOf t = (Y.tO u u').rowOf t' ∧ (Y.tO u u').s0 t t' = 1) := by
    constructor
    · intro heq
      have hm : t' ∈ clsOf Y u u' t' := ⟨ht', rfl, hR t' ht'⟩
      rw [← heq] at hm
      exact ⟨hm.2.1.symm, hm.2.2⟩
    · rintro ⟨hr, hs⟩
      ext x
      simp only [Formalism.L2.SG.RowsConc.clsOf, Set.mem_setOf_eq]
      constructor
      · rintro ⟨hx, hrx, hsx⟩
        exact ⟨hx, hrx.trans hr, hTr t' ht' t ht x hx hr.symm hrx.symm (hS t ht t' ht' hr hs) hsx⟩
      · rintro ⟨hx, hrx, hsx⟩
        exact ⟨hx, hrx.trans hr.symm, hTr t ht t' ht' x hx hr hrx.symm hs hsx⟩
  rw [hiff]
  refine ⟨fun h => h.1, fun hr => ⟨hr, ?_⟩⟩
  have hlam : t.lam = t'.lam := congrArg (fun r => (r.1 : Submodule (𝓞 D.host.E) (VS D).V)) hr
  have hlam' : t.lam' = t'.lam' := congrArg (fun r => (r.2.1 : Submodule (𝓞 D.host.E) (VS D).V)) hr
  have hmem : t'.lin ∈ nmlOf Y u u' t := by
    rw [hn]
    exact ⟨1, one_mem_NRat _, 1, one_mem_NRat _, by simp⟩
  obtain ⟨n, hnn, n', hnn', he⟩ := hmem
  exact nonGeneric_terms_same_coset_corank_one t t' ht hlam hlam' n hnn n' hnn' he

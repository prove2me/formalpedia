-- Prove2me | solution 1 for DynApproxIdx.Main.native_parse_levels_layer_contexts
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T15:19:11.407642+00:00
-- url     : https://prove2.me/submissions/c0e49cdb-82d6-4e43-a7fe-dd92574aaa24

import Definitions.hex_7d.hex_be.Def_DynApproxIdx_Main_NativeParseLevelsLayerContexts
import Theorems.hex_84.hex_16.Thm_DynApproxIdx_Main_native_parse_levels_vocabulary_faithful
import Theorems.hex_b6.hex_44.Thm_DynApproxIdx_Main_native_faithful_layer_update_contexts_extended
import Theorems.hex_5e.hex_01.Thm_DynApproxIdx_Main_native_faithful_vocabulary_extension

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeParseLevelsLayerContexts
open DynApproxIdx.Main.NativeParseLevels (Image)
open DynApproxIdx.Main.NativeFaithfulExtend (vocDec vocName)
open DynApproxIdx.Main.NativeFaithfulEntries (leafOK)
open DynApproxIdx.Main.NativeFinishEditPatch
open DynApproxIdx.Main.NativeExecuteEditLayer
open DynApproxIdx.Main.NativeExecutePatchPair
open DynApproxIdx.Main.NativePatchEmission (op)
open DynApproxIdx.Main.NativeReplacementTree (build entry namedRows)
open DynApproxIdx.Main.MeasuredSequence (Sound flatten splice)
open DynApproxIdx.Main.NumericParsePass (models)
open DynApproxIdx.Main.OrderedNameTable (orderOps)

theorem solution : DynApproxIdx.Main.NativeParseLevelsLayerContexts.Spec := by
  intro ops arenas D H top U rows xs dones decs names state j L bits p b wo wn root so sn L0 L1 s d
    image hj hmodel hdec hname horiginal hdecode hnamePlan hvocab hopImage hopPlan hb hem
    hspell hleft hright hside htarget hwidth hflag hrows hmode hSound t ht
  subst b
  have oldFacts := native_parse_levels_vocabulary_faithful ops arenas D H top U rows xs dones decs names state j L
    image hj hmodel hdec hname
  have hentryBound : ∀ e ∈ flatten p.current.original, e.2 < L.length := by
    simpa [horiginal] using oldFacts.1
  have hop : ops j = op p.edges.mode p.edges.side := hopImage.symm.trans hopPlan
  have hentryFaithL : ∀ e ∈ flatten p.current.original,
      leafOK (op p.edges.mode p.edges.side) (vocDec L) (vocName L) e := by
    simpa [horiginal, hop, hdecode, hnamePlan] using oldFacts.2
  have hem' := hem
  change Emitted p (p.relay so sn L0 L1) wo wn root s d at hem'
  rcases hem' with ⟨_,_,hprefix,hpre,hmodelOut,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩
  have hprefixL : L <+: (p.relay so sn L0 L1).L' := by
    simpa [hvocab] using hprefix
  have hnodup : (p.relay so sn L0 L1).L'.Nodup := hmodelOut.2.1
  have hentryFaithFinal : ∀ e ∈ flatten p.current.original,
      e.2 < (p.relay so sn L0 L1).L'.length ∧
        leafOK (op p.edges.mode p.edges.side) (vocDec (p.relay so sn L0 L1).L')
          (vocName (p.relay so sn L0 L1).L') e := by
    intro e he
    have hbnd := hentryBound e he
    have hfaith := hentryFaithL e he
    exact ⟨Nat.lt_of_lt_of_le hbnd hprefixL.length_le, native_faithful_vocabulary_extension (op p.edges.mode p.edges.side)
      L (p.relay so sn L0 L1).L' (flatten p.current.original) hprefixL hnodup
      hentryBound hentryFaithL e he⟩
  exact native_faithful_layer_update_contexts_extended p (p.relay so sn L0 L1)
    wo wn root so sn L0 L1 s d rfl hem hspell hleft hright hside htarget hwidth hflag
    hrows hmode hSound hentryFaithFinal t ht

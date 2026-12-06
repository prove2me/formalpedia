-- Prove2me | solution 1 for ssc_d1_root_adapter_values
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:26:15.1402+00:00
-- url     : https://prove2.me/submissions/5ad95f80-9252-44f0-9978-94c50218dfa9

import Definitions.hex_b1.hex_a5.Def_SscVisitGraph
import Definitions.hex_84.hex_eb.Def_SscBranchSelection
import Definitions.hex_7c.hex_86.Def_SscRootAdapters
import Definitions.hex_90.hex_ec.Def_SscNodeMoves
import Theorems.hex_7a.hex_87.Thm_ssc_d1_selected_block_output
import Theorems.hex_64.hex_17.Thm_ssc_d1_modulus_selection
import Theorems.hex_46.hex_c3.Thm_ssc_d1_block_tree
import Theorems.hex_b1.hex_1f.Thm_ssc_d1_modulus_search
import Theorems.hex_39.hex_74.Thm_ssc_d1_word_polynomial

open Ssc Ssc.D1 Ssc.WordCode Ssc.WordCode.WordFunction

set_option maxRecDepth 7000
set_option maxHeartbeats 600000

theorem solution (C deg switch : ℕ) (density : 0<C) (I : Input) (entry : Entry I) (h : Admissible C deg I) :
    ∃(d k : ℕ) (w : Fin (d+1)→Bool) (mon : (wordPolynomial (R:=ℤ) w).Monic),
    let f := wordPolynomial (R:=ℤ) w
    let G := VisitGraph.original I entry w mon k
    let raw := (encode I).flatMap symbolBits
    let ctx := VisitGraph.ctx k (RootControl.threshold switch I.s I.edges) (2^(d+1)) I w
    I.ell=k+1 ∧ d+1=extensionDegree C I.s ∧ f.natDegree=d+1 ∧ Irreducible (f.map (Int.castRingHom (ZMod 2))) ∧
      (∀p (j : Fin (d+1)),(RingCode.bitVector (p:=p) w).get j=(f.coeff j.val:ZMod (2^p))) ∧
      RootAdapters.context C switch raw=packed ctx.fields ∧
      RootAdapters.boot raw=NodeMoves.state (NodeFrame.initial (BranchSelection.node G 0 I.prec)) [] ∧
      RootControl.output (packed ctx.fields) (ReturnStack.state 3 (VisitGraph.answer G I.prec) [])=record I (value I entry) := by
  obtain ⟨d,k,w,mon,len,dims,chosen,out⟩ := ssc_d1_selected_block_output C deg density I entry h
  obtain ⟨z,hit,_,_,_,irr⟩ := (ssc_d1_modulus_search (d+1) (Nat.succ_pos _)).1
  have eq : z=w := Option.some.inj (hit.symm.trans chosen)
  subst z
  let ctx := VisitGraph.ctx k (RootControl.threshold switch I.s I.edges) (2^(d+1)) I w
  let G := GraphRows.root k I entry w mon
  let v := fun p=>RingCode.bitVector (p:=p) w
  have facts := ssc_d1_word_polynomial (R:=ℤ) w
  have coeff := fun p=>GraphRows.modCoeff w p facts.2.2
  have picked : RootParameters.selected C I.s=List.ofFn w := by
    unfold RootParameters.selected
    rw [←dims,ssc_d1_modulus_selection (d+1) _ _ List.length_replicate List.length_replicate,chosen]
    rfl
  refine ⟨d,k,w,mon,len,dims,facts.2.1,irr,coeff,?_,?_,?_⟩
  · unfold RootAdapters.context
    rw [RootControl.configured,picked,len,←dims]
    rfl
  · unfold RootAdapters.boot
    rw [RootControl.initialized]
    rfl
  · let block := RingCode.encodeTower d k mon I.prec (towerTransfer (residueHom I.prec) (wordPolynomial w) (k+1) G.value)
    have decode := RootControl.projected ctx block (by exact List.length_ofFn) rfl rfl
    apply decode.trans
    unfold blockOutput at out
    rw [←GraphRows.rootEq I entry w mon len] at out
    change RootOutput.bits (blockTree mon d k v (choosePlacement I.s) 0 G I.prec)=_ at out
    rw [ssc_d1_block_tree mon irr d k facts.2.1 v coeff (choosePlacement I.s) 0 G I.prec] at out
    exact out

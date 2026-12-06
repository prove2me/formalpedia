-- Prove2me | solution 1 for ssc_ham_stream_workflow
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:46:32.069088+00:00
-- url     : https://prove2.me/submissions/8ec18707-e7c7-4dec-8058-5ce00302945e

import Definitions.hex_08.hex_a5.Def_SscHamOriginal
import Theorems.hex_96.hex_3f.Thm_ssc_ham_sparse_workflow
import Theorems.hex_9b.hex_ec.Thm_ssc_ham_sparsification_workflow
import Theorems.hex_f0.hex_a4.Thm_ssc_ham_stream_capacity
import Theorems.hex_d1.hex_13.Thm_ssc_d1_residue_arithmetic

open Ssc Ssc.D1 Ssc.WordCode Ssc.WordCode.WordFunction Ssc.TapeTask Ssc.HamOriginal
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
attribute [local irreducible] HamOriginal.price HamOriginal.high HamStream.family TourNative.chosen TourFields.width

theorem solution :
    ∃P : Program,∃e c : ℕ,0<c ∧ ∀{n B : ℕ} (E : Arcs (n+1)),2≤B → (config E).length≤B → n+1≤B → (n+1)*(n+1)≤B →
      Executes P e B (totalCost E c) (threeWords (config E) (SetMask.write (∅:Finset (Fin ((n+1)*(n+1))))) [false])
        (threeWords (config E) [] [result E]) := by
  let alu : BinaryMagnitude.Sound := fun p=>ssc_d1_residue_arithmetic p (fun _=>[])
  obtain ⟨Q,d,c,pos,solver⟩ := ssc_ham_sparse_workflow
  let C := childCode (argument (0:Fin 3)) (argument 1)
  let V := TourCall.program child C Q
  obtain ⟨v,visit⟩ := TourCall.run child C Q d
  obtain ⟨e,scan⟩ := ssc_ham_sparsification_workflow V v alu
  refine ⟨SparseFold.program (HamCheckRun.program alu) V alu,e,c,pos,?_⟩
  intro n B E big cfg nFit mFit
  let N := n+1
  let m := N*N
  let l := HamStream.ell N
  let q := HamStream.limit N m
  let G := HamExternal.labels E
  let src := HamExternal.src N
  let dst := HamExternal.dst N
  let F := HamStream.family src dst G
  let R := price E c
  let cost := 2^high E*(2^TourSearch.quotaBits N*R)
  have posR : 0<R := pricePos E c
  have posC : 0<cost := Nat.mul_pos (Nat.two_pow_pos _) (Nat.mul_pos (Nat.two_pow_pos _) posR)
  have ctxFit := (configFits E).1.trans cfg
  have envFit := (configFits E).2.trans cfg
  have lFit : l≤B := (max_le (by omega : 1≤N) (Nat.div_le_self ..)).trans nFit
  have qFit : q≤B := by rw [show q=min m (l*HamStream.d N m) from HamStream.clipped N m];exact (Nat.min_le_left ..).trans mFit
  let valid (x : List Bool) := ∃a : Bool,x=[a]
  have one : valid [false] := ⟨false,rfl⟩
  have short (x : List Bool) (hx : valid x) : x.length≤B := by obtain ⟨a,rfl⟩ := hx;simp;omega
  have visitor (D : Finset (Fin m)) (inside : D∈parts E) (acc : List Bool) (good : valid acc) :
      valid (update E acc D) ∧ Executes V v B cost (threeWords (env E) (SetMask.write D) acc)
        (threeWords (env E) (SetMask.write D) (update E acc D)) := by
    obtain ⟨a,rfl⟩ := good
    let slim := restricted E D
    have new_ : update E [a] D=[a || TourSearch.result (env slim)] := rfl
    rw [new_]
    refine ⟨⟨_,rfl⟩,?_⟩
    have bank := RecursiveDriver.fit3 envFit (show (SetMask.write D).length≤B by simpa only [SetMask.write,List.length_ofFn] using mFit) (short _ ⟨a,rfl⟩)
    apply visit _ _ _ _ big posC bank
    intro H high_ fits
    rw [restrictEq] at fits ⊢
    have prices (j : ℕ) (hj : j<2^TourPlan.guessWidth (env slim)) (t : ℕ) (ht : t<2^TourSearch.quotaBits N) :=
      priceBound E c D inside hj ht
    have tr := solver slim a (big.trans high_) fits posR prices
    have exp : 2^TourPlan.guessWidth (env slim)≤2^high E := Nat.pow_le_pow_right (by decide) (highBound E D inside)
    have pay : 2^TourPlan.guessWidth (env slim)*(2^TourSearch.quotaBits N*R)≤cost := Nat.mul_le_mul_right _ exp
    exact weaken tr (by omega) le_rfl pay
  obtain ⟨tr,_⟩ := scan src dst 0 G (env E) [false] (update E) valid big ctxFit envFit mFit lFit qFit posC one short visitor
  have sub : (small F l).card≤(HamStream.d N m)^l := (ssc_ham_stream_capacity src dst 0 G).2.2.2.le
  have memo := cfgEq E
  have folded := fold E (parts E) false
  rw [Bool.false_or] at folded
  change (parts E).foldl (update E) [false]=[result E] at folded
  rw [memo,←folded]
  exact weaken tr (by omega) le_rfl (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left sub 2)) (Nat.mul_le_mul_right _ sub))

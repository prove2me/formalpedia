-- Prove2me | solution 1 for ssc_d1_machine_hermite_weight
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:15:03.289449+00:00
-- url     : https://prove2.me/submissions/586cd376-1803-4570-a41a-a519d0b06b6a

import Definitions.hex_ca.hex_2f.Def_SscHermiteWeight
import Theorems.hex_60.hex_23.Thm_ssc_tm_binary_function
import Theorems.hex_d1.hex_13.Thm_ssc_d1_residue_arithmetic
import Theorems.hex_d6.hex_6c.Thm_ssc_d1_fraction_operations
import Theorems.hex_7a.hex_03.Thm_ssc_d1_grid_fraction

open Ssc Ssc.D1 Ssc.WordCode Ssc.WordCode.WordFunction

theorem solution :
    ∃ (q : ℕ) (M : Machine q) (D : ℕ),0<D ∧ ∀ (a u h : ℕ) (c t : Grid a),
      let word := (packed (![natWord (2^(a+1)),natWord c.val,natWord u,natWord h,natWord t.val] : Store 5)).map Ssc.bit
      ∃ steps≤(word.length+2)^D,HaltsUsing M word (fun out=>out=JetTape.array (RationalJet.localWeight (centeredGridRep c) u h t))
        steps ((word.length+2)^D) := by
  let alu : BinaryMagnitude.Sound := fun p=>ssc_d1_residue_arithmetic p _
  let raw := fun (x : List Bool) (j : Fin 5)=>PackingPair.index j.val x
  let f := fun x=>HermiteWeight.weight (raw x)
  let F : Routine (fun s : Store 1=>f (s 0)) := compose (f:=HermiteWeight.weight) (g:=fun j (s : Store 1)=>raw (s 0) j)
    (HermiteWeight.build alu) (fun j=>selectWord (argument (0:Fin 1)) (constant j.val))
  obtain ⟨q,M,D,pos,run⟩ := ssc_tm_binary_function (f:=f) F
  refine ⟨q,M,D,pos,?_⟩; intro a u h c t
  let s : Store 5 := ![natWord (2^(a+1)),natWord c.val,natWord u,natWord h,natWord t.val]
  let alg : JetProduct.Sound := fun x y D E=>⟨(ssc_d1_fraction_operations x y D E).2.1,(ssc_d1_fraction_operations x y D E).2.2.2⟩
  let add : JetUnits.Sound := fun x y D=>⟨(ssc_d1_fraction_operations x y D D).1,(ssc_d1_fraction_operations x y D D).2.2.1⟩
  have inputs : raw (packed s)=s := funext (PackingScore.atIndex s)
  have ok : f (packed s)=JetTape.array (RationalJet.localWeight (centeredGridRep c) u h t) := by
    change HermiteWeight.weight (raw (packed s))=_
    rw [inputs]; unfold s
    rw [HermiteWeight.result ssc_d1_grid_fraction alg add _ _ _ _ _ (Nat.two_pow_pos _),HermiteWeight.exactGrid]
  have exec := run (packed s)
  rw [ok] at exec
  exact exec

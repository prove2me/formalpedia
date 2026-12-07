-- Prove2me | solution 1 for Family155M3.Portable.exists_rigid_transversal3_iff_box
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-07T05:24:40.332555+00:00
-- url     : https://prove2.me/submissions/da9c32c2-254b-4488-acd0-c6ee239dde94

import Mathlib
import Definitions.hex_24.hex_85.Def_Family155M3_ResidueTransversal

namespace Family155M3.Portable
open Family155M3

abbrev CubeIndex := Fin 3 → Fin 7

def decodeCube (z : CubeIndex) : Lattice 3 := fun i => (z i : ℕ) - (3 : ℤ)

/-- Every lattice point of the requested cube has an explicit finite index. -/
theorem exists_cube_index (d : Lattice 3) (hd : ∀ i, |d i| ≤ (3 : ℤ)) :
    ∃ z : CubeIndex, decodeCube z = d := by
  let z : CubeIndex := fun i => ⟨(d i + 3).toNat, by
    have H := abs_le.mp (hd i)
    omega⟩
  refine ⟨z, ?_⟩
  funext i
  have H := abs_le.mp (hd i)
  change (((d i + 3).toNat : ℕ) : ℤ) - 3 = d i
  omega

/-- A finite table of named witnesses implies the exact registered result.
No completeness claim is needed for the search used to find the table. -/
theorem exact_from_witness_table
    (t : Residue3 3 → Lattice 3) (uv : CubeIndex → Residue3 3 × Residue3 3)
    (hmod : ∀ v, residueMod 3 (t v) = v)
    (hcheck : ∀ z, Requested 3 (decodeCube z) →
      (uv z).1 ≠ 0 ∧ (uv z).2 ≠ 0 ∧ t (uv z).2 - t (uv z).1 = decodeCube z) :
    ∃ t : Residue3 3 → Lattice 3, (∀ v, residueMod 3 (t v) = v) ∧
      ∀ d : Lattice 3, Requested 3 d →
        ∃ u v : Residue3 3, u ≠ 0 ∧ v ≠ 0 ∧ t v - t u = d := by
  refine ⟨t,hmod,?_⟩
  intro d hd
  have hd' : ∀ i, |d i| ≤ (3 : ℤ) := by
    intro i
    exact_mod_cast hd.1 i
  obtain ⟨z,rfl⟩ := exists_cube_index d hd'
  exact ⟨(uv z).1,(uv z).2,hcheck z hd⟩

def residueIndex (v : Residue3 3) : Fin 27 :=
  ⟨(v 0).val*9 + (v 1).val*3 + (v 2).val, by
    have H0 : (v 0).val < 3 := ZMod.val_lt _
    have H1 : (v 1).val < 3 := ZMod.val_lt _
    have H2 : (v 2).val < 3 := ZMod.val_lt _
    omega⟩

def decodeResidue (r : Fin 27) : Residue3 3 :=
  ![(r.val / 9 : ℕ), ((r.val / 3) % 3 : ℕ), ((r.val) % 3 : ℕ)]

def cubeIndex (z : CubeIndex) : Fin 343 :=
  ⟨(z 0).val*49 + (z 1).val*7 + (z 2).val, by
    have H0 := (z 0).isLt
    have H1 := (z 1).isLt
    have H2 := (z 2).isLt
    omega⟩

#print axioms exists_cube_index
#print axioms exact_from_witness_table
end Family155M3.Portable


namespace Family155M3.Portable
open Family155M3

/-- Among finite group positions, a nonzero translation loses exactly two
edges when the zero position may not be an endpoint. -/
theorem admissibleStart_card {V : Type*} [AddGroup V] [Fintype V] [DecidableEq V]
    (e : V) (he : e ≠ 0) :
    (Finset.univ.filter (fun v : V => v ≠ 0 ∧ v+e ≠ 0)).card = Fintype.card V-2 := by
  classical
  have hn : (0 : V) ≠ -e := by simpa using he
  have H : Finset.univ.filter (fun v : V => v ≠ 0 ∧ v+e ≠ 0) =
      (Finset.univ : Finset V) \ {0,-e} := by
    ext x
    simp [add_eq_zero_iff_eq_neg,not_or]
  rw [H,Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp [hn]

theorem residue3_admissibleStart_card (e : Residue3 3) (he : e ≠ 0) :
    (Finset.univ.filter (fun v : Residue3 3 => v ≠ 0 ∧ v+e ≠ 0)).card = 25 := by
  rw [admissibleStart_card e he]
  norm_num [Fintype.card_fun,ZMod.card]

private def requestedBool (z : CubeIndex) : Bool :=
  ! (((z 0).val % 3 == 0) && ((z 1).val % 3 == 0) && ((z 2).val % 3 == 0))

private instance computeRequested (d : Lattice 3) : Decidable (Requested 3 d) := by
  unfold Requested
  infer_instance

theorem requestedBool_correct (z : CubeIndex) :
    requestedBool z = true ↔ Requested 3 (decodeCube z) := by
  have h : z = ![z 0,z 1,z 2] := by
    funext j
    fin_cases j <;> rfl
  let a := z 0
  let b := z 1
  let c := z 2
  have H (a b c : Fin 7) :
      requestedBool ![a,b,c] = true ↔ Requested 3 (decodeCube ![a,b,c]) := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  exact h.symm ▸ H a b c

/-- Finite base-seven cube indexing used by the verifier. -/
def decodeNumericIndex (i : Fin 343) : CubeIndex :=
  ![⟨i.val/49,by have H := i.isLt; omega⟩,
    ⟨(i.val/7)%7,by omega⟩,⟨i.val%7,by omega⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem requestedNumericCount :
    (Finset.univ.filter (fun i : Fin 343 => requestedBool (decodeNumericIndex i) = true)).card = 316 := by
  decide

#print axioms residue3_admissibleStart_card
#print axioms requestedBool_correct
#print axioms requestedNumericCount
end Family155M3.Portable


namespace Family155M3.Portable
open Family155M3

/-- Bounded differences along graph edges give a length-dependent bound
along any walk. -/
theorem coord_difference_walk {V : Type*} (G : SimpleGraph V) (f : V → ℤ)
    (b : ℤ) (h : ∀ u v, G.Adj u v → |f v-f u| ≤ b)
    {u v : V} (p : G.Walk u v) : |f v-f u| ≤ b*(p.length : ℤ) := by
  induction p with
  | nil => simp
  | @cons u w v e p ih =>
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    rw [show f v-f u = (f v-f w)+(f w-f u) by ring]
    exact (abs_add_le _ _).trans (add_le_add ih (h _ _ e))

theorem coord_difference_connected {V : Type*} [Fintype V] (G : SimpleGraph V)
    (f : V → ℤ) (b : ℤ) (hb : 0 ≤ b) (h : ∀ u v, G.Adj u v → |f v-f u| ≤ b)
    {u v : V} (reach : G.Reachable u v) :
    |f v-f u| ≤ b*((Fintype.card V : ℤ)-1) := by
  apply reach.elim_path
  intro p
  have H := p.property.length_lt
  have H' : ((p.val.length : ℕ) : ℤ) ≤ (Fintype.card V : ℤ)-1 := by omega
  exact (coord_difference_walk G f b h p.val).trans (mul_le_mul_of_nonneg_left H' hb)

abbrev NonzeroResidue := {v : Residue3 3 // v ≠ 0}

noncomputable def liftAdj (t : Residue3 3 → Lattice 3) : SimpleGraph NonzeroResidue where
  Adj u v := u ≠ v ∧ ∀ i, |t v.val i-t u.val i| ≤ (3 : ℤ)
  symm := ⟨by
    intro u v huv
    exact ⟨Ne.symm huv.1,fun i => by rw [abs_sub_comm]; exact huv.2 i⟩⟩
  loopless := ⟨by intro u hu; exact hu.1 rfl⟩

theorem nonzero_residue_card_le : Fintype.card NonzeroResidue ≤ 27 := by
  have H := Fintype.card_le_of_injective (fun v : NonzeroResidue => v.val) Subtype.val_injective
  simpa [Fintype.card_fun, ZMod.card] using H

/-- The unrestricted integer-lift problem has a finite search box.
Normalize each connected component by its own shift in 3ℤ³. All short
differences are preserved, and all coordinates are between -78 and 80. -/
theorem finite_box_of_rigid_transversal
    (t : Residue3 3 → Lattice 3) (hmod : ∀ v, residueMod 3 (t v) = v)
    (hcover : ∀ d : Lattice 3, Requested 3 d →
      ∃ u v : Residue3 3, u ≠ 0 ∧ v ≠ 0 ∧ t v - t u = d) :
    ∃ T : Residue3 3 → Lattice 3,
      (∀ v i, (-78 : ℤ) ≤ T v i ∧ T v i ≤ 80) ∧
      (∀ v, residueMod 3 (T v) = v) ∧
      ∀ d : Lattice 3, Requested 3 d →
        ∃ u v : Residue3 3, u ≠ 0 ∧ v ≠ 0 ∧ T v - T u = d := by
  classical
  let G := liftAdj t
  let anchor (c : G.ConnectedComponent) : NonzeroResidue :=
    Classical.choose (c.exists_rep)
  have anchor_comp (c : G.ConnectedComponent) : G.connectedComponentMk (anchor c) = c :=
    Classical.choose_spec (c.exists_rep)
  let a (v : NonzeroResidue) := anchor (G.connectedComponentMk v)
  let normalized (v : NonzeroResidue) (i : Fin 3) : ℤ :=
    t v.val i - 3 * (t (a v).val i / 3)
  let T (v : Residue3 3) : Lattice 3 := if hv : v ≠ 0 then normalized ⟨v,hv⟩ else 0
  have hnorm (v : NonzeroResidue) (i : Fin 3) : (-78 : ℤ) ≤ normalized v i ∧ normalized v i ≤ 80 := by
    have Hreach : G.Reachable (a v) v :=
      SimpleGraph.ConnectedComponent.exact (anchor_comp _)
    have H := coord_difference_connected G (fun u => t u.val i) 3 (by decide)
      (fun _ _ h => h.2 i) Hreach
    have HC : (Fintype.card NonzeroResidue : ℤ) ≤ 27 := by exact_mod_cast nonzero_residue_card_le
    have Habs := abs_le.mp H
    have Hrem0 := Int.emod_nonneg (t (a v).val i) (by decide : (3 : ℤ) ≠ 0)
    have Hrem3 := Int.emod_lt_of_pos (t (a v).val i) (by decide : (0 : ℤ) < 3)
    have He : t (a v).val i % 3 + 3*(t (a v).val i / 3) = t (a v).val i := by omega
    dsimp [normalized]
    omega
  refine ⟨T,?_,?_,?_⟩
  · intro v i
    by_cases hv : v ≠ 0
    · simpa only [T,dif_pos hv] using hnorm ⟨v,hv⟩ i
    · have hT : T v = 0 := dif_neg hv
      rw [hT]
      norm_num
  · intro v
    by_cases hv : v ≠ 0
    · have h := congrFun (hmod v)
      funext i
      change ((T v i : ℤ) : ZMod 3) = v i
      rw [show T v = normalized ⟨v,hv⟩ by simp [T,hv]]
      change ((t v i - 3 * (t (a ⟨v,hv⟩).val i / 3) : ℤ) : ZMod 3) = v i
      have hz3 : ((3 : ℤ) : ZMod 3) = 0 := by decide
      rw [Int.cast_sub,Int.cast_mul,hz3,zero_mul,sub_zero]
      exact h i
    · have hz : v = 0 := not_not.mp hv
      have hT : T v = 0 := dif_neg hv
      rw [hT,hz]
      funext i
      simp [residueMod]
  · intro d hd
    obtain ⟨u,v,hu,hv,hdiff⟩ := hcover d hd
    have hne : u ≠ v := by
      intro he
      subst v
      have hz : d = 0 := by simpa using hdiff.symm
      exact hd.2 (fun i => by simp [hz])
    let U : NonzeroResidue := ⟨u,hu⟩
    let V : NonzeroResidue := ⟨v,hv⟩
    have E : G.Adj U V := by
      refine ⟨fun h => hne (congrArg Subtype.val h),fun i => ?_⟩
      change |(t v - t u) i| ≤ (3 : ℤ)
      rw [hdiff]
      exact_mod_cast hd.1 i
    have Ha : a V = a U := congrArg anchor (SimpleGraph.ConnectedComponent.sound E.reachable).symm
    refine ⟨u,v,hu,hv,?_⟩
    rw [← hdiff]
    funext i
    change T v i - T u i = t v i - t u i
    simp only [T,dif_pos hu,dif_pos hv]
    change (t v i - 3*(t (a V).val i/3)) - (t u i - 3*(t (a U).val i/3)) =
      t v i - t u i
    rw [Ha]
    ring

#print axioms coord_difference_connected
#print axioms finite_box_of_rigid_transversal
end Family155M3.Portable

open scoped BigOperators

namespace ResidueDenseSearch

/-- At most one step difference, excluding equal levels, on a 12-vertex geodesic. -/
abbrev PathPairs := {p : Fin 12 × Fin 12 //
  p.1 ≠ p.2 ∧ p.1.val ≤ p.2.val+1 ∧ p.2.val ≤ p.1.val+1}

theorem pathPairs_card : Fintype.card PathPairs = 22 := by decide

/-- On 26 vertices, a distance of at least 11 permits at most 288 directed edges. -/
theorem graph_small_diameter {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V=26)
    (hEdges : 289 ≤ Fintype.card {p : V × V // G.Adj p.1 p.2})
    {u v : V} (hr : G.Reachable u v) : G.dist u v ≤ 10 := by
  classical
  by_contra! hlong
  obtain ⟨p,hp⟩ := hr.exists_walk_length_eq_dist
  let level (w : V) := G.dist u w
  have H (i : Fin 12) : level (p.getVert i.val)=i.val := by
    have H' := G.length_eq_dist_of_subwalk hp (p.isSubwalk_take i.val)
    rw [p.take_length, min_eq_left (show i.val ≤ p.length by rw [hp]; omega)] at H'
    exact H'.symm
  let e : Fin 12 ↪ V := ⟨fun i => p.getVert i.val,fun i j h =>
    Fin.ext ((H i).symm.trans ((congrArg level h).trans (H j)))⟩
  let O := {w : V // w ∉ Set.range e}
  have hO : Fintype.card O = 14 := by
    dsimp only [O]
    rw [Fintype.card_subtype_compl, Fintype.card_range e, hV]
    decide
  let AdjP := {p : V × V // G.Adj p.1 p.2}
  let Off := {p : O × O // p.1 ≠ p.2}
  have hOff : Fintype.card Off = 182 := by
    let eqv : {p : O × O // p.1 = p.2} ≃ O :=
      ⟨fun p => p.1.1,fun x => ⟨(x,x),rfl⟩,
        by rintro ⟨⟨x,y⟩,h⟩; change x=y at h; subst y; rfl,fun _ => rfl⟩
    change Fintype.card {p : O × O // ¬ p.1 = p.2} = 182
    rw [Fintype.card_subtype_compl,Fintype.card_prod,Fintype.card_congr eqv,hO]
  let i (x : V) (hx : x∈Set.range e) : Fin 12 := Classical.choose hx
  have he (x : V) (hx : x∈Set.range e) : e (i x hx)=x := Classical.choose_spec hx
  have hl (x : V) (hx : x∈Set.range e) : level x=(i x hx).val := by
    exact (congrArg level (he x hx)).symm.trans (H _)
  have near {x y : V} (h : G.Adj x y) :
      level x ≤ level y+1 ∧ level y ≤ level x+1 := by
    have E := h.diff_dist_adj (u := u)
    change level y=level x ∨ level y=level x+1 ∨ level y=level x-1 at E
    omega
  let inside (x y : V) (h : G.Adj x y) (hx : x∈Set.range e) (hy : y∈Set.range e) :
      PathPairs := ⟨(i x hx,i y hy),by
        have hn : i x hx ≠ i y hy := fun H => h.ne ((he x hx).symm.trans ((congrArg e H).trans (he y hy)))
        exact ⟨hn,by simpa only [hl x hx,hl y hy] using near h⟩⟩
  let cross (x y : V) (h : G.Adj x y) (hx : x∈Set.range e) (hy : y∉Set.range e) :
      O × Fin 3 := (⟨y,hy⟩,⟨level x+1-level y,by obtain ⟨h1,h2⟩ := near h; omega⟩)
  let outside (x y : V) (h : G.Adj x y) (hx : x∉Set.range e) (hy : y∉Set.range e) :
      Off := ⟨(⟨x,hx⟩,⟨y,hy⟩),fun hxy => h.ne (congrArg Subtype.val hxy)⟩
  let encode (a : AdjP) : PathPairs ⊕ (O × Fin 3) ⊕ (O × Fin 3) ⊕ Off :=
    if hx : a.1.1∈Set.range e then
      if hy : a.1.2∈Set.range e then .inl (inside _ _ a.2 hx hy)
      else .inr (.inl (cross _ _ a.2 hx hy))
    else if hy : a.1.2∈Set.range e then .inr (.inr (.inl (cross _ _ a.2.symm hy hx)))
    else .inr (.inr (.inr (outside _ _ a.2 hx hy)))
  have Hinj : Function.Injective encode := by
    intro a b hh
    rcases a with ⟨⟨x,y⟩,hxy⟩
    rcases b with ⟨⟨z,w⟩,hzw⟩
    dsimp only [encode] at hh
    by_cases hx : x∈Set.range e <;> by_cases hy : y∈Set.range e <;>
      by_cases hz : z∈Set.range e <;> by_cases hw : w∈Set.range e <;>
      simp [hx,hy,hz,hw] at hh
    · have hxi := congrArg (fun q : PathPairs => q.1.1) hh
      have hyi := congrArg (fun q : PathPairs => q.1.2) hh
      have Ex : x=z := (he x hx).symm.trans ((congrArg e hxi).trans (he z hz))
      have Ey : y=w := (he y hy).symm.trans ((congrArg e hyi).trans (he w hw))
      subst z; subst w; rfl
    · have Ey : y=w := congrArg (fun q : O×Fin 3 => q.1.val) hh
      subst w
      have E : level x+1-level y=level z+1-level y := congrArg (fun q : O×Fin 3 => q.2.val) hh
      have h1 : level y ≤ level x+1 := (near hxy).2
      have h2 : level y ≤ level z+1 := (near hzw).2
      have Hlev : level x=level z := by omega
      rw [hl x hx,hl z hz] at Hlev
      have Ex : x=z := (he x hx).symm.trans ((congrArg e (Fin.ext Hlev)).trans (he z hz))
      subst z; rfl
    · have Ex : x=z := congrArg (fun q : O×Fin 3 => q.1.val) hh
      subst z
      have E : level y+1-level x=level w+1-level x := congrArg (fun q : O×Fin 3 => q.2.val) hh
      have h1 : level x ≤ level y+1 := (near hxy).1
      have h2 : level x ≤ level w+1 := (near hzw).1
      have Hlev : level y=level w := by omega
      rw [hl y hy,hl w hw] at Hlev
      have Ey : y=w := (he y hy).symm.trans ((congrArg e (Fin.ext Hlev)).trans (he w hw))
      subst w; rfl
    · have Ex : x=z := congrArg (fun q : Off => q.1.1.val) hh
      have Ey : y=w := congrArg (fun q : Off => q.1.2.val) hh
      subst z; subst w; rfl
  have E := Fintype.card_le_of_injective encode Hinj
  simp only [Fintype.card_sum,Fintype.card_prod,pathPairs_card,hO,Fintype.card_fin,hOff] at E
  change 289 ≤ Fintype.card AdjP at hEdges
  omega

#print axioms graph_small_diameter
end ResidueDenseSearch

namespace Family155M3.Portable

theorem decodeNumericIndex_injective : Function.Injective decodeNumericIndex := by
  intro i j h
  have H (k : Fin 3) := congrArg (fun z : CubeIndex => (z k).val) h
  have H0 := H 0
  have H1 := H 1
  have H2 := H 2
  change i.val/49=j.val/49 at H0
  change (i.val/7)%7=(j.val/7)%7 at H1
  change i.val%7=j.val%7 at H2
  apply Fin.ext
  omega

theorem decodeCube_injective_for_counts : Function.Injective decodeCube := by
  intro x y h
  funext k
  apply Fin.ext
  have E := congrFun h k
  change ((x k).val : ℤ)-3=((y k).val : ℤ)-3 at E
  omega

theorem nonzero_residue_card_exact : Fintype.card NonzeroResidue = 26 := by
  classical
  have H : Fintype.card {v : Residue3 3 // v=0}=1 := by
    let eqv : {v : Residue3 3 // v=0} ≃ Unit :=
      ⟨fun _ => Unit.unit,fun _ => ⟨0,rfl⟩,
        by rintro ⟨v,hv⟩; subst v; rfl,fun _ => rfl⟩
    exact Fintype.card_congr eqv
  change Fintype.card {v : Residue3 3 // ¬ v=0}=26
  rw [Fintype.card_subtype_compl,H]
  norm_num [Fintype.card_fun,ZMod.card]

theorem lift_dense_short_paths (t : Residue3 3 → Lattice 3)
    (hcover : ∀ d : Lattice 3, Requested 3 d →
      ∃ u v : Residue3 3, u ≠ 0 ∧ v ≠ 0 ∧ t v - t u = d)
    {u v : NonzeroResidue} (hreach : (liftAdj t).Reachable u v) :
    (liftAdj t).dist u v ≤ 10 := by
  classical
  let G := liftAdj t
  let S := Finset.univ.filter (fun i : Fin 343 => requestedBool (decodeNumericIndex i) = true)
  have hc : S.card=316 := requestedNumericCount
  let d (i : S) := decodeCube (decodeNumericIndex i.val)
  have hd (i : S) : Requested 3 (d i) :=
    (requestedBool_correct _).mp (Finset.mem_filter.mp i.prop).2
  have he (i : S) := hcover _ (hd i)
  choose a b ha hb hp using he
  let A (i : S) : NonzeroResidue := ⟨a i,ha i⟩
  let B (i : S) : NonzeroResidue := ⟨b i,hb i⟩
  have hm (i : S) : G.Adj (A i) (B i) := by
    have H := hd i
    refine ⟨?_,?_⟩
    · intro E
      have E' : a i=b i := congrArg Subtype.val E
      have Hz : d i=0 := by rw [←hp i, E', sub_self]
      exact H.2 (fun k => by simp [Hz])
    · intro k
      change |(t (b i)-t (a i)) k|≤3
      rw [hp i]
      exact_mod_cast H.1 k
  let witness (i : S) : {p : NonzeroResidue × NonzeroResidue // G.Adj p.1 p.2} := ⟨(A i,B i),hm i⟩
  have hinj : Function.Injective witness := by
    intro i j h
    apply Subtype.ext
    apply decodeNumericIndex_injective
    apply decodeCube_injective_for_counts
    change d i=d j
    have h1 : a i=a j := congrArg (fun w => w.1.1.val) h
    have h2 : b i=b j := congrArg (fun w => w.1.2.val) h
    rw [←hp i,←hp j,h1,h2]
  have hcard := Fintype.card_le_of_injective witness hinj
  rw [Fintype.card_coe,hc] at hcard
  exact ResidueDenseSearch.graph_small_diameter G nonzero_residue_card_exact (by omega) hreach

#print axioms lift_dense_short_paths
end Family155M3.Portable

namespace Family155M3.Portable
open Family155M3

/-- The unrestricted integer-lift problem has a finite search box.
Normalize each connected component by its own shift in 3ℤ³. All short
differences are preserved, and all coordinates are between -30 and 32. -/
theorem dense_finite_box_of_rigid_transversal
    (t : Residue3 3 → Lattice 3) (hmod : ∀ v, residueMod 3 (t v) = v)
    (hcover : ∀ d : Lattice 3, Requested 3 d →
      ∃ u v : Residue3 3, u ≠ 0 ∧ v ≠ 0 ∧ t v - t u = d) :
    ∃ T : Residue3 3 → Lattice 3,
      (∀ v i, (-30 : ℤ) ≤ T v i ∧ T v i ≤ 32) ∧
      (∀ v, residueMod 3 (T v) = v) ∧
      ∀ d : Lattice 3, Requested 3 d →
        ∃ u v : Residue3 3, u ≠ 0 ∧ v ≠ 0 ∧ T v - T u = d := by
  classical
  let G := liftAdj t
  let anchor (c : G.ConnectedComponent) : NonzeroResidue :=
    Classical.choose (c.exists_rep)
  have anchor_comp (c : G.ConnectedComponent) : G.connectedComponentMk (anchor c) = c :=
    Classical.choose_spec (c.exists_rep)
  let a (v : NonzeroResidue) := anchor (G.connectedComponentMk v)
  let normalized (v : NonzeroResidue) (i : Fin 3) : ℤ :=
    t v.val i - 3 * (t (a v).val i / 3)
  let T (v : Residue3 3) : Lattice 3 := if hv : v ≠ 0 then normalized ⟨v,hv⟩ else 0
  have hnorm (v : NonzeroResidue) (i : Fin 3) : (-30 : ℤ) ≤ normalized v i ∧ normalized v i ≤ 32 := by
    have Hreach : G.Reachable (a v) v :=
      SimpleGraph.ConnectedComponent.exact (anchor_comp _)
    obtain ⟨p,hp⟩ := Hreach.exists_walk_length_eq_dist
    have D := lift_dense_short_paths t hcover Hreach
    have H := coord_difference_walk G (fun u => t u.val i) 3 (fun _ _ h => h.2 i) p
    have Habs := abs_le.mp H
    have Hlen : p.length ≤ 10 := hp.trans_le D
    have Hrem0 := Int.emod_nonneg (t (a v).val i) (by decide : (3 : ℤ) ≠ 0)
    have Hrem3 := Int.emod_lt_of_pos (t (a v).val i) (by decide : (0 : ℤ) < 3)
    have He : t (a v).val i % 3 + 3*(t (a v).val i / 3) = t (a v).val i := by omega
    dsimp [normalized]
    omega
  refine ⟨T,?_,?_,?_⟩
  · intro v i
    by_cases hv : v ≠ 0
    · simpa only [T,dif_pos hv] using hnorm ⟨v,hv⟩ i
    · have hT : T v = 0 := dif_neg hv
      rw [hT]
      norm_num
  · intro v
    by_cases hv : v ≠ 0
    · have h := congrFun (hmod v)
      funext i
      change ((T v i : ℤ) : ZMod 3) = v i
      rw [show T v = normalized ⟨v,hv⟩ by simp [T,hv]]
      change ((t v i - 3 * (t (a ⟨v,hv⟩).val i / 3) : ℤ) : ZMod 3) = v i
      have hz3 : ((3 : ℤ) : ZMod 3) = 0 := by decide
      rw [Int.cast_sub,Int.cast_mul,hz3,zero_mul,sub_zero]
      exact h i
    · have hz : v = 0 := not_not.mp hv
      have hT : T v = 0 := dif_neg hv
      rw [hT,hz]
      funext i
      simp [residueMod]
  · intro d hd
    obtain ⟨u,v,hu,hv,hdiff⟩ := hcover d hd
    have hne : u ≠ v := by
      intro he
      subst v
      have hz : d = 0 := by simpa using hdiff.symm
      exact hd.2 (fun i => by simp [hz])
    let U : NonzeroResidue := ⟨u,hu⟩
    let V : NonzeroResidue := ⟨v,hv⟩
    have E : G.Adj U V := by
      refine ⟨fun h => hne (congrArg Subtype.val h),fun i => ?_⟩
      change |(t v - t u) i| ≤ (3 : ℤ)
      rw [hdiff]
      exact_mod_cast hd.1 i
    have Ha : a V = a U := congrArg anchor (SimpleGraph.ConnectedComponent.sound E.reachable).symm
    refine ⟨u,v,hu,hv,?_⟩
    rw [← hdiff]
    funext i
    change T v i - T u i = t v i - t u i
    simp only [T,dif_pos hu,dif_pos hv]
    change (t v i - 3*(t (a V).val i/3)) - (t u i - 3*(t (a U).val i/3)) =
      t v i - t u i
    rw [Ha]
    ring

#print axioms dense_finite_box_of_rigid_transversal
end Family155M3.Portable

open Family155M3 Family155M3.Portable

theorem solution :
    (∃ t : Residue3 3 → Lattice 3, (∀ v, residueMod 3 (t v) = v) ∧
      ∀ d : Lattice 3, Requested 3 d →
        ∃ u v : Residue3 3, u ≠ 0 ∧ v ≠ 0 ∧ t v - t u = d) ↔
    ∃ h : Residue3 3 → Lattice 3, (∀ v i, 0 ≤ h v i ∧ h v i ≤ 25) ∧
      ∀ d : Lattice 3, Requested 3 d →
        ∃ u v : Residue3 3, u ≠ 0 ∧ v ≠ 0 ∧
          (fun i => can v i + 3 * h v i) - (fun i => can u i + 3 * h u i) = d := by
  constructor
  · rintro ⟨t,ht,htc⟩
    obtain ⟨T,HT,Hmod,Hcover⟩ :=
      dense_finite_box_of_rigid_transversal t ht htc
    let h (v : Residue3 3) (i : Fin 3) : ℤ := T v i / 3 + 10
    refine ⟨h,?_,?_⟩
    · intro v i
      have hh := HT v i
      dsimp [h]
      omega
    · intro d hd
      obtain ⟨u,v,hu,hv,hdiff⟩ := Hcover d hd
      refine ⟨u,v,hu,hv,?_⟩
      have He (w : Residue3 3) (i : Fin 3) : can w i+3*h w i=T w i+30 := by
        have E := congrFun (Hmod w) i
        change ((T w i : ℤ) : ZMod 3) = w i at E
        have V := congrArg (fun z : ZMod 3 => (z.val : ℤ)) E
        rw [ZMod.val_intCast] at V
        change T w i % 3 = can w i at V
        dsimp [h]
        omega
      rw [← hdiff]
      funext i
      change (can v i+3*h v i)-(can u i+3*h u i)=T v i-T u i
      rw [He,He]
      ring
  · rintro ⟨h,_,H⟩
    let t (v : Residue3 3) (i : Fin 3) : ℤ := can v i+3*h v i
    refine ⟨t,?_,H⟩
    intro v
    funext i
    change ((can v i+3*h v i : ℤ) : ZMod 3)=v i
    rw [Int.cast_add,Int.cast_mul,show ((3:ℤ):ZMod 3)=0 by decide,zero_mul,add_zero]
    unfold can
    rw [Int.cast_natCast,ZMod.natCast_zmod_val]

#print axioms solution

-- Prove2me | solution 1 for ssc_d1_input_graph_budget
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:01:13.237675+00:00
-- url     : https://prove2.me/submissions/76b8b34b-9154-4d56-a54b-aa495e4aaf89

import Definitions.hex_b9.hex_2b.Def_SscVertexRecords
private theorem addDegrees {N u v i j : ℕ} (base : 2≤N) (h : u≤N^i) (k : v≤N^j) :
    u+v≤N^(i+j+1) := by
  have one : 1≤N := by omega
  have first := h.trans (Nat.pow_le_pow_right one (Nat.le_add_right i j))
  have second := k.trans (Nat.pow_le_pow_right one (Nat.le_add_left j i))
  rw [pow_succ]
  calc
    _ ≤ N^(i+j)+N^(i+j) := Nat.add_le_add first second
    _ = N^(i+j)*2 := by omega
    _ ≤ _ := Nat.mul_le_mul_left _ base

private theorem mulDegrees {N u v i j : ℕ} (h : u≤N^i) (k : v≤N^j) : u*v≤N^(i+j) :=
  (Nat.mul_le_mul h k).trans_eq (pow_add N i j).symm

theorem solution (C : ℕ) (I : Ssc.D1.Input) (d k : ℕ)
    (degree : d+1=Ssc.D1.extensionDegree C I.s) (len : I.ell=k+1) :
    (I.edges+1)*Ssc.D1.VertexRecord.frameBudget I.s C I.edges I.prec d k (I.left+I.right) ≤
      (I.s+(Ssc.D1.encode I).length+2)^(100*C+500) := by
  let N := I.s+(Ssc.D1.encode I).length+2
  have base : 2≤N := by dsimp [N]; omega
  have header : I.s+I.prec+I.ell+I.left+I.right+I.edges≤(Ssc.D1.encode I).length := by
    simp only [Ssc.D1.encode,Ssc.encodePortNetwork,List.length_append,Ssc.unary,List.length_replicate,List.length_cons,List.length_nil]
    omega
  have one : 1≤N^0 := by simp
  have two : 2≤N^1 := by simpa using base
  have three : 3≤N^2 := (by decide : 3≤2^2).trans (Nat.pow_le_pow_left base _)
  have sixtyFour : 64≤N^6 := (by decide : 64≤2^6).trans (Nat.pow_le_pow_left base _)
  have density : C≤N^C := (Nat.lt_two_pow_self (n:=C)).le.trans (Nat.pow_le_pow_left base _)
  have scale : I.s≤N^1 := by simp only [N,pow_one]; omega
  have edges : I.edges≤N^1 := by simp only [N,pow_one]; omega
  have prec : I.prec≤N^1 := by simp only [N,pow_one]; omega
  have vertices : I.left+I.right≤N^1 := by simp only [N,pow_one]; omega
  have coeffs : k+1≤N^1 := by simp only [N,pow_one]; omega
  have target := addDegrees base (mulDegrees (mulDegrees two (mulDegrees density scale)) (addDegrees base scale one)) one
  have field : d+1≤N^(1+(C+1)+(1+0+1)+0+1) := by
    rw [degree]
    change Nat.clog 2 _≤_
    exact (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le).trans target
  have bits := addDegrees base prec (mulDegrees (mulDegrees sixtyFour edges) scale)
  have modes := mulDegrees scale bits
  have width := mulDegrees (mulDegrees coeffs field) bits
  have ports := addDegrees base (mulDegrees two scale) one
  have form := addDegrees base (addDegrees base edges one) (mulDegrees edges (addDegrees base ports width))
  have rows := mulDegrees scale (addDegrees base (addDegrees base ports form) (mulDegrees modes width))
  have sources := mulDegrees modes (addDegrees base (addDegrees base bits one) form)
  have coeffPart := mulDegrees modes (addDegrees base bits one)
  have body := addDegrees base (addDegrees base (addDegrees base (addDegrees base coeffPart (addDegrees base scale one)) rows)
    (addDegrees base modes one)) sources
  have pre := addDegrees base (addDegrees base (addDegrees base (addDegrees base vertices three) one) (addDegrees base bits one))
    (addDegrees base modes one)
  have record := addDegrees base pre body
  have count := addDegrees base vertices (mulDegrees (mulDegrees three (mulDegrees density scale)) edges)
  have frame := addDegrees base (addDegrees base (addDegrees base (addDegrees base edges count) three)
    (mulDegrees count (addDegrees base record one))) (mulDegrees (mulDegrees two edges) (addDegrees base edges one))
  have total := mulDegrees (addDegrees base edges one) frame
  apply total.trans
  exact Nat.pow_le_pow_right (by omega : 1≤N) (by omega)

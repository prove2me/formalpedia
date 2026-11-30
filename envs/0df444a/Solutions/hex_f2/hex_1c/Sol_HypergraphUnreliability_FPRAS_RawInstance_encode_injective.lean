-- Prove2me | solution 1 for HypergraphUnreliability.FPRAS.RawInstance.encode_injective
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:13:01.388609+00:00
-- url     : https://prove2.me/submissions/3347669e-c59e-4e19-b6e8-ea9efd8b7703

import Mathlib
import Definitions.hex_83.hex_10.Def_HypergraphUnreliability_FPRAS_EncodingParser

open HypergraphUnreliability.FPRAS HypergraphUnreliability.FPRAS.Parse

namespace HypergraphUnreliability.FPRAS.Parse.D1C

lemma ofBits_bits' (a : ℕ) : Turing.MultiTapeTM.ofBits a.bits = a := Nat.foldr_bit_bits a

lemma natCode_eq (a : ℕ) : natCode a = List.replicate a.bits.length true ++ false :: a.bits := by
  simp [natCode]

lemma leadTrue_natCode (a : ℕ) (rest : List Bool) : leadTrue (natCode a ++ rest) = a.bits.length := by
  rw [natCode_eq]
  unfold leadTrue
  generalize a.bits.length = k
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih]

lemma readTok_natCode (a : ℕ) (rest : List Bool) (acc : List ℕ) :
    readTok (natCode a ++ rest, acc) = (rest, acc ++ [a]) := by
  unfold readTok
  rw [if_neg (by simp [natCode])]
  simp only [leadTrue_natCode]
  rw [natCode_eq]
  have h1 : (List.replicate a.bits.length true ++ false :: a.bits ++ rest).drop
      (2 * a.bits.length + 1) = rest := by
    apply List.drop_left'
    simp; omega
  have h2 : ((List.replicate a.bits.length true ++ false :: a.bits ++ rest).drop
      (a.bits.length + 1)).take a.bits.length = a.bits := by
    rw [show List.replicate a.bits.length true ++ false :: a.bits ++ rest =
      (List.replicate a.bits.length true ++ [false]) ++ (a.bits ++ rest) by simp]
    rw [List.drop_left' (by simp)]
    simp
  rw [h1, h2, ofBits_bits']

lemma readTok_nil (acc : List ℕ) : readTok ([], acc) = ([], acc) := by simp [readTok]

lemma iterate_readTok (l : List ℕ) (rest : List Bool) (acc : List ℕ) :
    readTok^[l.length] (l.flatMap natCode ++ rest, acc) = (rest, acc ++ l) := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Function.iterate_succ_apply, List.flatMap_cons, List.append_assoc,
      readTok_natCode, ih]
    simp

lemma natCode_length_pos (a : ℕ) : 1 ≤ (natCode a).length := by simp [natCode]; omega

lemma length_le_flatMap (l : List ℕ) : l.length ≤ (l.flatMap natCode).length := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.flatMap_cons, List.length_append, List.length_cons]; have := natCode_length_pos a; omega

theorem tokens_flatMap (l : List ℕ) : tokens (l.flatMap natCode) = l := by
  unfold tokens
  have hle := length_le_flatMap l
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hle
  rw [hj, Nat.add_comm, Function.iterate_add_apply]
  have := iterate_readTok l [] []
  simp only [List.append_nil, List.nil_append] at this
  rw [this]
  have hfix : ∀ j : ℕ, readTok^[j] (([] : List Bool), l) = ([], l) := by
    intro j; induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply, readTok_nil, ih]
  rw [hfix]

def edgeTok (e : List ℕ × (ℕ × ℕ)) : List ℕ := e.1.length :: e.1 ++ [e.2.1, e.2.2]

def dataTokens (c : ℕ) (d : RawData) : List ℕ :=
  d.1 :: List.range (min c d.1) ++ (d.2.1.length :: d.2.1.flatMap edgeTok) ++
    [d.2.2.1.1, d.2.2.1.2, d.2.2.2.1, d.2.2.2.2]

lemma edgeCode_eq (e : List ℕ × (ℕ × ℕ)) : edgeCode e = (edgeTok e).flatMap natCode := by
  simp [edgeCode, edgeTok]

lemma encodeCapped_eq (c : ℕ) (d : RawData) :
    encodeCapped c d = (dataTokens c d).flatMap natCode := by
  have hfe : ∀ l : List (List ℕ × (ℕ × ℕ)), l.flatMap edgeCode = (l.flatMap edgeTok).flatMap natCode := by
    intro l; induction l with
    | nil => rfl
    | cons e l ih => simp only [List.flatMap_cons, List.flatMap_append, ih, edgeCode_eq]
  simp [encodeCapped, dataTokens, hfe]

lemma readEdge_edgeTok (e : List ℕ × (ℕ × ℕ)) (rest : List ℕ) (acc : List (List ℕ × (ℕ × ℕ))) :
    readEdge (edgeTok e ++ rest, acc) = (rest, acc ++ [e]) := by
  obtain ⟨vs, a, b⟩ := e
  have hk : min (edgeTok (vs, a, b) ++ rest).length ((edgeTok (vs, a, b) ++ rest).headD 0) = vs.length := by
    simp [edgeTok]; omega
  unfold readEdge
  simp only [hk]
  simp [edgeTok, List.drop_append]

lemma iterate_readEdge (l : List (List ℕ × (ℕ × ℕ))) (rest : List ℕ) (acc : List (List ℕ × (ℕ × ℕ))) :
    readEdge^[l.length] (l.flatMap edgeTok ++ rest, acc) = (rest, acc ++ l) := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Function.iterate_succ_apply, List.flatMap_cons, List.append_assoc,
      readEdge_edgeTok, ih]
    simp

lemma length_le_flatMap_edgeTok (l : List (List ℕ × (ℕ × ℕ))) : l.length ≤ (l.flatMap edgeTok).length := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, edgeTok]; omega

theorem parseTokens_dataTokens (c : ℕ) (d : RawData) (hc : d.1 ≤ c) :
    parseTokens (dataTokens c d) = d := by
  obtain ⟨n, edges, ⟨e1, e2⟩, ⟨d1, d2⟩⟩ := d
  simp only at hc
  have hmin : min c n = n := Nat.min_eq_right hc
  have hav : afterVertices (dataTokens c (n, edges, (e1, e2), (d1, d2))) =
      edges.length :: edges.flatMap edgeTok ++ [e1, e2, d1, d2] := by
    unfold afterVertices dataTokens
    simp only [List.cons_append, List.headD_cons, List.length_cons, List.length_append, List.length_range, hmin]
    rw [Nat.min_eq_right (by omega)]
    simp [List.drop_append]
  have hed : edgesOf (edges.length :: edges.flatMap edgeTok ++ [e1, e2, d1, d2]) =
      ([e1, e2, d1, d2], edges) := by
    unfold edgesOf
    have hl := length_le_flatMap_edgeTok edges
    have : min (edges.length :: edges.flatMap edgeTok ++ [e1, e2, d1, d2]).length
        ((edges.length :: edges.flatMap edgeTok ++ [e1, e2, d1, d2]).headD 0) = edges.length := by
      simp only [List.cons_append, List.length_cons, List.length_append, List.headD_cons]; omega
    rw [this]
    simp only [List.cons_append, List.drop_succ_cons, List.drop_zero]
    rw [iterate_readEdge]
    simp
  unfold parseTokens
  rw [hav, hed]
  simp [dataTokens]

theorem parseData_encodeCapped (c : ℕ) (d : RawData) (hc : d.1 ≤ c) :
    parseData (encodeCapped c d) = d := by
  unfold parseData
  rw [encodeCapped_eq, tokens_flatMap, parseTokens_dataTokens c d hc]

theorem encode_eq_encodeCapped (x : RawInstance) (c : ℕ) (hc : x.n ≤ c) :
    x.encode = encodeCapped c (toData x) := by
  have hmin : min c x.n = x.n := Nat.min_eq_right hc
  simp only [RawInstance.encode, encodeCapped, toData, listCode, List.length_range, hmin,
    List.length_map, fracCode, List.flatMap_map, List.append_assoc]
  congr 3
  · congr 1
    apply List.flatMap_congr
    intro e _
    simp [edgeCode, listCode, fracCode, List.flatMap_map]

lemma n_le_encode_length (x : RawInstance) : x.n ≤ x.encode.length := by
  have h1 : (List.range x.n).length ≤ ((List.range x.n).flatMap natCode).length := length_le_flatMap _
  simp only [List.length_range] at h1
  simp only [RawInstance.encode, listCode, List.length_append]
  omega

theorem parseData_encode (x : RawInstance) : parseData x.encode = toData x := by
  rw [encode_eq_encodeCapped x x.encode.length (n_le_encode_length x)]
  exact parseData_encodeCapped _ _ (by simpa [toData] using n_le_encode_length x)

theorem toData_injective (x y : RawInstance) (h : toData x = toData y) : x = y := by
  obtain ⟨n, ex, εx, δx⟩ := x
  obtain ⟨n', ey, εy, δy⟩ := y
  simp only [toData, Prod.mk.injEq] at h
  obtain ⟨rfl, he, ⟨h1, h2⟩, ⟨h3, h4⟩⟩ := h
  have hε : εx = εy := by cases εx; cases εy; simp_all
  have hδ : δx = δy := by cases δx; cases δy; simp_all
  have hinj : Function.Injective (fun e : RawEdge n => (e.verts.map Fin.val, (e.fail.num, e.fail.den))) := by
    intro a b hab
    obtain ⟨va, ⟨na, da⟩⟩ := a
    obtain ⟨vb, ⟨nb, db⟩⟩ := b
    simp only [Prod.mk.injEq] at hab
    obtain ⟨hv, rfl, rfl⟩ := hab
    have : va = vb := List.map_injective_iff.mpr Fin.val_injective hv
    subst this; rfl
  have : ex = ey := (List.map_injective_iff.mpr hinj) he
  subst this; subst hε; subst hδ; rfl

theorem encode_injective' (x y : RawInstance) (h : x.encode = y.encode) : x = y := by
  apply toData_injective
  rw [← parseData_encode, ← parseData_encode, h]

end HypergraphUnreliability.FPRAS.Parse.D1C

open HypergraphUnreliability.FPRAS HypergraphUnreliability.FPRAS.Parse.D1C in
theorem solution (x y : RawInstance) (h : x.encode = y.encode) : x = y :=
  encode_injective' x y h

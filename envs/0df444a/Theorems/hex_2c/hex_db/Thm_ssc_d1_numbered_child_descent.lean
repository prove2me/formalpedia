-- Prove2me | Theorems.hex_2c.hex_db.Thm_ssc_d1_numbered_child_descent
-- name    : ssc_d1_numbered_child_descent
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:22:33.274468+00:00
-- url     : https://prove2.me/theorems/2cdb6753-67d7-527e-80a2-aa3c466a9db1
-- title:
--   A child produced by the physical generator
-- statement:
--   The generated numbered graph has the contraction used by the recurrence, remains admissible, and has at most one eighth of its parent's edges.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), computational ingredients of the contraction theorem and its Boolean specialization. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_c4.hex_f8.Def_SscCheckedChild

open Ssc Ssc.D1

theorem ssc_d1_numbered_child_descent {s u a Δ l r d k p : ℕ} {f : Polynomial ℤ} (mon : f.Monic) (dim : f.natDegree=d+1)
    (w z : Fin (d+1)→Bool) (G : PortNetwork (integralTower f (k+1))) (valid : G.Valid Δ)
    (pass : (greedyPlan G a Δ valid).Pass s u Δ)
    (old : Fin G.left ⊕ Fin G.right → VertexRecord l r d k)
    (sound : TowerFunction.Sound) (odd : PacketWeights.Integral a)
    (t : Grid a) (active : activeShift u t) (g : Fin 64) (xs : List ℕ) :
    let B := CheckedChild.forShift G valid pass t active g
    let S := NumberedChild.reference (k:=k) (p:=p) B w z t xs
    let lr := (CheckedChild.rows G valid pass t active g).1
    let rr := (CheckedChild.rows G valid pass t active g).2
    let H := BirthDirectory.graph mon G S lr rr
    let refs := BirthDirectory.childRecord mon G S lr rr old
    let dir := BirthDirectory.directory G old
    let read := RingCode.decodeTower (d:=d) (t:=k) f (p+1)
    let lifted := S.L.liftedChild G (freezeEntry mon (k+1) (p+1)) (fun e j=>read (S.W e j)) (fun e q j=>read (S.Q e q j))
      B.leftColors B.rightColors lr rr g S.β
    xs.length=(GlobalModeTape.labels (p':=p+1) B.layout).size → (∀j∈xs,j<p+2) →
      NumberedChild.build dir (List.ofFn w) (DirectoryPlan.layout dir a) (ModeCursorTape.nums xs) G.edges a t.val g.val
        (p+1) (k+1) (WordOrder.rank z)=BirthDirectory.directory H refs ∧
      H.value=lifted.value ∧ H.Valid Δ ∧ 8*H.edges≤G.edges ∧ H.left+H.right≤G.left+G.right+Fintype.card (ChildGeometry.Group.Key (e:=G.edges) (a:=a)) := by sorry

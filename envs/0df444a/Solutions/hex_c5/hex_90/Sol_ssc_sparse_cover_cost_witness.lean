-- Prove2me | solution 1 for ssc_sparse_cover_cost_witness
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:38:02.548138+00:00
-- url     : https://prove2.me/submissions/d35ecfcb-f35c-4414-91a1-4a48b7c86728

import Definitions.hex_c7.hex_35.Def_SscCoverScore
import Theorems.hex_84.hex_dc.Thm_ssc_cover_blocks
import Theorems.hex_94.hex_8e.Thm_ssc_cover_grid_assignment

open Ssc Ssc.CoverGrid Ssc.CoverProjection

theorem solution {n m z : ℕ} (sets : Fin m→Finset (Fin n)) (hz : 0<z) (r : ℕ) :
    (∃S : Finset (Fin m),covered sets S=Finset.univ ∧ S.card≤r) ↔
      ∃j<2^CoverGuess.width n z,let w := AssignmentTask.cursor (CoverGuess.width n z) j
        CoverScore.accepted sets hz w ∧ CoverScore.amount (CoverScore.key sets z w)≤r := by
  classical
  let row : Fin m→Fin z := CoverPool.group hz
  let col : Fin n→Fin z := CoverPool.group hz
  rw [ssc_cover_blocks sets r row col]
  constructor
  · rintro ⟨B,allowed,each,budget⟩
    let D0 := CoverPool.graph sets hz (fun _ _=>0) (fun _=>0)
    let T := pull D0 B
    have ok0 := CoverPool.correct sets hz (fun _ _=>0) (fun _=>0)
    have restore0 := restore D0 ok0 B allowed
    have cols : ∀q,colOK D0 T q := (colCover D0 ok0 T).2 (restore0 ▸ each)
    let a (p : Fin z) := (usedRow B p).card
    let b (p q : Fin z) := (T p q).card
    have ca (p : Fin z) : a p≤n := by
      have bound := (CoverCapacity.quotaBounds D0 T cols p p).2
      rwa [restore0] at bound
    have cb (p q : Fin z) : b p q≤n := (CoverCapacity.quotaBounds D0 T cols p q).1
    obtain ⟨j,range,aa,bb⟩ := CoverGuess.tuple hz a b ca cb
    let w := AssignmentTask.cursor (CoverGuess.width n z) j
    let g := CoverGuess.table n z w
    let D := CoverBuild.data sets hz g
    let key := CoverScore.key sets z w
    have cap (p : Fin z) : D.rowQuota p=a p := (CoverGuess.decodeRow sets w p).trans (aa p)
    have quota (p q : Fin z) : D.quota p.val q.val=b p q := (CoverGuess.decodeQuota sets w p q).trans (bb p q)
    have valid := CoverValidity.validKey sets hz g
    have least (p q : Fin z) : D.quota p.val q.val≤D.sizes p.val q.val := by
      rw [quota]; exact (Finset.card_le_univ (T p q)).trans_eq (Fintype.card_fin _)
    have good : CoverValidity.valid key=true := valid.2 ⟨least,fun q=>
      (Finset.sum_congr (s₁:=Finset.univ) rfl (fun p _=>quota p q)).trans (CoverCapacity.quotaColumn D0 T q (cols q))⟩
    have ok := CoverPool.correct sets hz (CoverFields.quota key) (fun p=>CoverFields.cap key p.val)
    have proj : project D T=B := restore0
    have row_ (p : Fin z) : rowOK D T p := (rowCard D T p).2 (by rw [proj]; exact (cap p).symm)
    have col_ : ∀q,colOK D T q := (colCover D ok T).2 (proj ▸ each)
    have sat := (ssc_cover_grid_assignment D (CoverValidity.networkScale key) least).2 ⟨T,fun p q=>(quota p q).symm,row_,col_⟩
    refine ⟨j,range,⟨good,sat⟩,?_⟩
    rw [CoverScore.amountEq]
    change Finset.univ.sum D.rowQuota≤r
    exact (Finset.sum_congr rfl (fun p _=>cap p)).le.trans budget
  · rintro ⟨j,_,⟨good,sat⟩,budget⟩
    let w := AssignmentTask.cursor (CoverGuess.width n z) j
    let g := CoverGuess.table n z w
    let D := CoverBuild.data sets hz g
    let key := CoverScore.key sets z w
    have least := ((CoverValidity.validKey sets hz g).1 good).1
    obtain ⟨T,_,rows,cols⟩ := (ssc_cover_grid_assignment D (CoverValidity.networkScale key) least).1 sat
    have ok := CoverPool.correct sets hz (CoverFields.quota key) (fun p=>CoverFields.cap key p.val)
    refine ⟨project D T,legal D ok T,(colCover D ok T).1 cols,?_⟩
    have realCost := Finset.sum_congr (s₁:=Finset.univ) rfl (fun p _=>(rowCard D T p).1 (rows p))
    rw [realCost]
    exact (CoverScore.amountEq sets hz w).symm.le.trans budget

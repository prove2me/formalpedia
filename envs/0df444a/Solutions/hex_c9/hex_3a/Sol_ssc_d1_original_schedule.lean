-- Prove2me | solution 1 for ssc_d1_original_schedule
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:04:55.657871+00:00
-- url     : https://prove2.me/submissions/b828000b-2da4-4ba8-a577-6995851e333f

import Theorems.hex_7f.hex_9f.Thm_ssc_d1_run_contraction
import Theorems.hex_46.hex_e3.Thm_ssc_d1_finite_calls
import Theorems.hex_3e.hex_6d.Thm_ssc_d1_greedy_schedule
import Theorems.hex_7a.hex_87.Thm_ssc_d1_selected_block_output
import Theorems.hex_39.hex_74.Thm_ssc_d1_word_polynomial


private theorem transportedRoot (C b : ℕ) (I : Ssc.D1.Input) (entry : Ssc.D1.Entry I) {f : Polynomial ℤ}
    (mon : f.Monic) (k : ℕ) (len : I.ell=k+1) (admiss : Ssc.D1.Admissible C b I) :
    let G : Ssc.D1.PortNetwork (Ssc.D1.integralTower f (k+1)) := len ▸ Ssc.D1.rootNetwork I entry mon
    G.Valid (Ssc.D1.degreeLimit I.s) ∧ G.edges≤C*I.s ∧ G.left=I.left ∧ G.right=I.right := by
  cases I with
  | mk s p ell l r edges lp rp ld rd =>
    change ell=k+1 at len
    subst ell
    obtain ⟨_,_,_,_,_,cap,_,left,right,deg⟩ := admiss
    exact ⟨⟨left,right,fun i => deg (.inl i),fun i => deg (.inr i)⟩,cap,rfl,rfl⟩

theorem solution (C b : ℕ) (hC : 0<C) : ∃ s₀ : ℕ, ∀ (I : Ssc.D1.Input) (entry : Ssc.D1.Entry I),
    s₀≤I.s → Ssc.D1.Admissible C b I →
    Ssc.D1.runContraction C I entry=Ssc.D1.record I (Ssc.D1.value I entry) ∧
      ∃ (d k : ℕ) (w : Fin (d+1) → Bool) (mon : (Ssc.D1.wordPolynomial (R:=ℤ) w).Monic) (len : I.ell=k+1),
      Ssc.D1.selectModulus (d+1)=some w ∧ d+1=Ssc.D1.extensionDegree C I.s ∧
      let root : Ssc.D1.PortNetwork (Ssc.D1.integralTower (Ssc.D1.wordPolynomial (R:=ℤ) w) (k+1)) := len ▸ Ssc.D1.rootNetwork I entry mon
      ∀ depth G p, Ssc.D1.FiniteCall mon d k I.s (fun v => Ssc.D1.RingCode.bitVector (p:=v) w) root I.prec depth G p →
        G.Valid (Ssc.D1.degreeLimit I.s) ∧ G.edges*8^depth≤C*I.s ∧ 0<p ∧
        G.left+G.right≤I.left+I.right+3*(C*I.s)*depth ∧
        (G.edges≤Ssc.D1.leafThreshold I.s (Nat.clog 2 I.s) → Ssc.D1.greedySchedule I.s depth G=none) ∧
        (Ssc.D1.leafThreshold I.s (Nat.clog 2 I.s)<G.edges → ∃ P : Ssc.D1.CallPlacement G,
          Ssc.D1.greedySchedule I.s depth G=some P ∧ P.Quantitative I.s depth ∧ G.edges*(2*2^P.a-1)<2^(d+1)) := by
  obtain ⟨s₀,schedule⟩ := ssc_d1_greedy_schedule C hC
  refine ⟨s₀,?_⟩
  intro I entry large admissible
  refine ⟨ssc_d1_run_contraction C b hC I entry admissible,?_⟩
  obtain ⟨d,k,w,mon,len,degree,found,_⟩ := ssc_d1_selected_block_output C b hC I entry admissible
  refine ⟨d,k,w,mon,len,found,degree,?_⟩
  let f := Ssc.D1.wordPolynomial (R:=ℤ) w
  let G₀ : Ssc.D1.PortNetwork (Ssc.D1.integralTower f (k+1)) := len ▸ Ssc.D1.rootNetwork I entry mon
  let low := fun v => Ssc.D1.RingCode.bitVector (p:=v) w
  have base := transportedRoot C b I entry mon k len admissible
  have fd := (ssc_d1_word_polynomial (R:=ℤ) w).2.1
  dsimp only
  intro depth G p ran
  have inv := ssc_d1_finite_calls mon d k I.s C I.prec fd low G₀ base.1 base.2.1 admissible.2.1 ran
  have vert : G.left+G.right≤I.left+I.right+3*(C*I.s)*depth := by
    have h := inv.2.2.2
    change G.left+G.right≤G₀.left+G₀.right+3*(C*I.s)*depth at h
    have vl : G₀.left=I.left := base.2.2.1
    have vr : G₀.right=I.right := base.2.2.2
    rwa [vl,vr] at h
  obtain ⟨leaf,active⟩ := schedule I.s depth G large inv.1 inv.2.1
  refine ⟨inv.1,inv.2.1,inv.2.2.1,vert,leaf,?_⟩
  intro above
  obtain ⟨P,selected,quant,enough⟩ := active above
  refine ⟨P,selected,quant,?_⟩
  exact enough.trans_eq (congrArg (fun v : ℕ => 2^v) degree.symm)

-- Prove2me | solution 1 for OptCorrEqEFG.lemma_17
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:28:40.901106+00:00
-- url     : https://prove2.me/submissions/f742c44b-8e0d-4719-933f-ad55494868ea

import Definitions.hex_a8.hex_ea.Def_OptCorrEqEFG_SATGame
import Definitions.hex_28.hex_45.Def_OptCorrEqEFG_CorrEq

open OptCorrEqEFG OptCorrEqEFG.EFG Classical
noncomputable section
namespace SATProfiles
variable (φ : CNF)

private abbrev root : φ.Node := Sum.inl ()
private abbrev stop : φ.Node := Sum.inr (.inl ())
private abbrev cl (k : Fin φ.m) : φ.Node := .inr (.inr (.inl k))
private abbrev li (k : Fin φ.m) (l : {l // l ∈ φ.clause k}) : φ.Node := .inr (.inr (.inr (.inl ⟨k,l⟩)))
private abbrev term (k : Fin φ.m) (l : {l // l ∈ φ.clause k}) (b : Bool) : φ.Node :=
  .inr (.inr (.inr (.inr ⟨k,l,b⟩)))

private lemma nroot : φ.game.numInfo (0 : Fin 2) = φ.m+1 := by simp [numInfo,CNF.game]
private lemma nvar : φ.game.numInfo (1 : Fin 2) = φ.n := by simp [numInfo,CNF.game]
private lemma aroot : φ.game.numAct (0 : Fin 2) 0 = φ.m+1 := by simp [numAct,CNF.game]
private lemma acl (k : Fin φ.m) : φ.game.numAct (0 : Fin 2) (k.val+1) = (φ.clause k).card := by
  simp [numAct,CNF.game,List.getD_eq_getElem?_getD]
private lemma avar (j : Fin φ.n) : φ.game.numAct (1 : Fin 2) j.val = 2 := by
  simp [numAct,CNF.game,List.getD_eq_getElem?_getD,j.isLt]
private def R : Fin (φ.game.numInfo (0 : Fin 2)) := ⟨0,by rw [nroot];omega⟩
private def C (k : Fin φ.m) : Fin (φ.game.numInfo (0 : Fin 2)) := ⟨k.val+1,by rw [nroot];omega⟩
private def X (j : Fin φ.n) : Fin (φ.game.numInfo (1 : Fin 2)) := ⟨j.val,by rw [nvar];exact j.isLt⟩
private def rootAct (s : φ.game.Prof) : Fin (φ.m+1) := (s (0 : Fin 2) (R φ)).cast (aroot φ)
private noncomputable def chosen (s : φ.game.Prof) (k : Fin φ.m) : {l // l ∈ φ.clause k} :=
  (φ.clause k).equivFin.symm ((s (0 : Fin 2) (C φ k)).cast (acl φ k))
private def assign (s : φ.game.Prof) (j : Fin φ.n) : Bool := (s (1 : Fin 2) (X φ j)).val = 1
private noncomputable def outcome (s : φ.game.Prof) : φ.Node :=
  (rootAct φ s).cases (stop φ) fun k =>
    term φ k (chosen φ s k) (assign φ s (chosen φ s k).val.1)

private lemma card_pos : 0 < Fintype.card φ.Node := by
  letI : Nonempty φ.Node := ⟨root φ⟩
  exact Fintype.card_pos
private lemma card_deep (k : Fin φ.m) (l : {l // l ∈ φ.clause k}) : 3 ≤ Fintype.card φ.Node := by
  classical
  let vs : Finset φ.Node := {root φ,cl φ k,li φ k l}
  have h : vs.card = 3 := by simp [vs]
  exact h ▸ Finset.card_le_univ vs
private lemma stopPath : φ.game.path (stop φ) = [(root φ,Sum.inr 0)] := by
  obtain ⟨k,h⟩ := Nat.exists_eq_succ_of_ne_zero (card_pos φ).ne'
  rw [path,h,pathAux]; change φ.game.pathAux k (root φ) ++ _ = _
  cases k <;> rfl
private lemma termPath (k : Fin φ.m) (l : {l // l ∈ φ.clause k}) (b : Bool) :
    φ.game.path (term φ k l b) = [(root φ,Sum.inr (k.val+1)),
      (cl φ k,Sum.inr (φ.litIndex k l)),(li φ k l,Sum.inr (if b then 1 else 0))] := by
  have h := card_deep φ k l
  obtain ⟨d,hd⟩ : ∃ d, Fintype.card φ.Node = d+3 := ⟨_,Nat.sub_add_cancel h |>.symm⟩
  rw [path,hd]
  change ((φ.game.pathAux d (root φ) ++ _) ++ _) ++ _ = _
  cases d <;> rfl
private theorem stopCons (s : φ.game.Prof) :
    φ.game.ProfCons s (stop φ) ↔ (rootAct φ s).val = 0 := by
  unfold ProfCons ProfConsH StratCons histTuple hist
  rw [stopPath]
  change _ ↔ (s (0:Fin 2) (R φ)).val = 0
  constructor
  · intro h
    simpa [CNF.game,stratAct,rootAct,R,numInfo] using h (0 : Fin 2) (0,0) (by simp [CNF.game])
  · intro h i
    change Fin 2 at i
    fin_cases i <;> simp_all [CNF.game,stratAct,R,numInfo] <;> rintro _ _ rfl rfl <;> assumption

private theorem termCons (s : φ.game.Prof) (k : Fin φ.m) (l : {l // l ∈ φ.clause k}) (b : Bool) :
    φ.game.ProfCons s (term φ k l b) ↔
      (rootAct φ s).val = k.val+1 ∧ chosen φ s k = l ∧ assign φ s l.val.1 = b := by
  have hC : chosen φ s k = l ↔ (s (0:Fin 2) (C φ k)).val = φ.litIndex k l := by
    unfold chosen CNF.litIndex
    rw [Equiv.symm_apply_eq,Fin.ext_iff]
    rfl
  have hX : assign φ s l.val.1 = b ↔
      (s (1:Fin 2) (X φ l.val.1)).val = (if b then 1 else 0) := by
    have h := (s (1:Fin 2) (X φ l.val.1)).isLt
    change _ < φ.game.numAct (1:Fin 2) l.val.1.val at h
    rw [avar] at h
    cases b <;> simp [assign] <;> omega
  rw [hC,hX]
  unfold ProfCons ProfConsH StratCons histTuple hist
  rw [termPath]
  change _ ↔ (s (0:Fin 2) (R φ)).val = _ ∧ _ ∧ _
  have hz : k.val + 1 < φ.m+1 := by omega
  have ht := l.val.1.isLt
  constructor
  · intro h
    have hs := h (0:Fin 2)
    have hp := h (1:Fin 2)
    simp [CNF.game,stratAct,numInfo,ht,hz] at hs hp
    exact ⟨hs.1,hs.2,hp⟩
  · rintro ⟨hr,hc,hx⟩ i
    change Fin 2 at i
    fin_cases i <;> simp [CNF.game,stratAct,numInfo]
    · exact ⟨hr,hc⟩
    · exact hx

private theorem reachesOutcome (s : φ.game.Prof) (v : φ.Node) (hv : v ∈ φ.game.leaves) :
    φ.game.ProfCons s v ↔ outcome φ s = v := by
  have hleaf := (Finset.mem_filter.mp hv).2
  rcases v with _|(_|(k|(⟨k,l⟩|⟨k,l,b⟩)))
  · simpa [IsLeaf,CNF.game] using hleaf
  · rw [stopCons]
    unfold outcome
    generalize rootAct φ s = r
    cases r using Fin.cases <;> simp [stop,term]
  · simpa [IsLeaf,CNF.game] using hleaf
  · simpa [IsLeaf,CNF.game] using hleaf
  · rw [termCons]
    unfold outcome
    generalize rootAct φ s = r
    cases r using Fin.cases with
    | zero => simp
    | succ j =>
      by_cases e : j = k
      · subst j; simp [term]
        intro he; rw [he]
      · have ne : j.val ≠ k.val := fun h => e (Fin.ext h)
        simp [term,e,ne]
private theorem outcome_leaf (s : φ.game.Prof) : outcome φ s ∈ φ.game.leaves := by
  unfold outcome
  cases rootAct φ s using Fin.cases <;> simp [leaves,IsLeaf,CNF.game,term,stop]

private theorem sum_leaf (s : φ.game.Prof) (F : φ.Node → ℝ) :
    ∑ v ∈ φ.game.leaves, F v * ind (φ.game.ProfCons s v) = F (outcome φ s) := by
  rw [Finset.sum_eq_single (outcome φ s)]
  · rw [ind,if_pos ((reachesOutcome φ _ _ (outcome_leaf φ s)).2 rfl),mul_one]
  · intro v hv hn
    simp [ind,reachesOutcome φ _ _ hv,Ne.symm hn]
  · simp [outcome_leaf]

private theorem chance_one (v : φ.Node) (hv : v ∈ φ.game.leaves) : φ.game.chanceProb v = 1 := by
  have hleaf := (Finset.mem_filter.mp hv).2
  rcases v with _|(_|(k|(⟨k,l⟩|⟨k,l,b⟩)))
  · simpa [IsLeaf,CNF.game] using hleaf
  · unfold chanceProb; rw [stopPath]; simp [CNF.game]
  · simpa [IsLeaf,CNF.game] using hleaf
  · simpa [IsLeaf,CNF.game] using hleaf
  · unfold chanceProb; rw [termPath]; simp [CNF.game]

private noncomputable def fromChoices (r : Fin (φ.m+1)) (L : ∀ k, {l // l ∈ φ.clause k})
    (θ : Fin φ.n → Bool) : φ.game.Prof := by
  apply Fin.cases (motive := fun i : Fin 2 => φ.game.Strat i) ?_ ?_
  · intro I
    by_cases h : I.val = 0
    · exact ⟨r.val, by rw [h,aroot];exact r.isLt⟩
    · let k : Fin φ.m := ⟨I.val-1, by have := I.isLt; have := nroot φ; omega⟩
      have e : I.val = k.val+1 := by dsimp [k];omega
      exact ⟨φ.litIndex k (L k),by rw [e,acl];exact ((φ.clause k).equivFin (L k)).isLt⟩
  · intro j
    apply Fin.cases (motive := fun j : Fin 1 => φ.game.Strat j.succ) ?_ (fun z => z.elim0) j
    intro I
    let x : Fin φ.n := ⟨I.val,by have := I.isLt; change I.val < φ.game.numInfo (1 : Fin 2) at this; rwa [nvar] at this⟩
    exact ⟨if θ x then 1 else 0,by change _ < φ.game.numAct (1 : Fin 2) x.val; rw [avar];split <;> decide⟩

private theorem root_choices (r L θ) : rootAct φ (fromChoices φ r L θ) = r := by
  apply Fin.ext
  simp [rootAct,fromChoices,R]
private theorem lit_choices (r L θ k) : chosen φ (fromChoices φ r L θ) k = L k := by
  unfold chosen
  rw [Equiv.symm_apply_eq,Fin.ext_iff]
  simp [fromChoices,C,CNF.litIndex]
private theorem assign_choices (r L θ j) : assign φ (fromChoices φ r L θ) j = θ j := by
  change decide ((if θ j then 1 else 0 : ℕ) = 1) = θ j
  cases θ j <;> decide

private abbrev changeAct (s : φ.game.Prof) (i : Fin 2) (I : Fin (φ.game.numInfo i)) (a : Fin (φ.game.numAct i I.val)) :=
  φ.game.deviate s i (Function.update (s i) I a)

private theorem at_same (s : φ.game.Prof) (i : Fin 2) (I : Fin (φ.game.numInfo i)) (a) :
    changeAct φ s i I a i = Function.update (s i) I a :=
  Function.update_self ..
private theorem at_other (s : φ.game.Prof) (i j : Fin 2) (I : Fin (φ.game.numInfo i)) (a)
    (hn : j ≠ i) : changeAct φ s i I a j = s j := Function.update_of_ne hn ..

private theorem pure_sum (s : φ.game.Prof) (i : Fin 2) (T : φ.game.Prof → φ.game.Prof)
    (f : φ.game.Prof → φ.Node → ℝ) :
    (∑ σ, ∑ v ∈ φ.game.leaves, φ.game.dirac s σ * φ.game.chanceProb v * φ.game.util v i *
        ind (φ.game.ProfCons (T σ) v) * f σ v) =
      φ.game.util (outcome φ (T s)) i * f s (outcome φ (T s)) := by
  classical
  rw [Finset.sum_eq_single s]
  · calc
      _ = ∑ v ∈ φ.game.leaves, (φ.game.util v i * f s v) * ind (φ.game.ProfCons (T s) v) := by
        apply Finset.sum_congr rfl; intro v hv
        simp [dirac,chance_one φ v hv,mul_right_comm]
      _ = _ := sum_leaf φ (T s) _
  · intro b _ hb; simp [dirac,hb]
  · simp

private theorem win_tests (s : φ.game.Prof)
    (cond : ∀ i I a, let d := outcome φ (changeAct φ s i I a)
                     let o := outcome φ s
                     φ.game.util d i * ind (φ.game.BelowInfo i I.val d) ≤
                      φ.game.util o i * ind (φ.game.BelowInfo i I.val o)) :
    φ.game.IsAFCE (φ.game.dirac s) ∧ φ.game.IsAFCCE (φ.game.dirac s) := by
  constructor
  · intro i I a b
    simp_rw [mul_assoc (_ * _ * _ * ind _) (ind _) (ind _)]
    rw [pure_sum φ s i (fun σ => changeAct φ σ i I b)
          (fun σ v => ind (σ i I = a) * ind (φ.game.BelowInfo i I.val v)),
        pure_sum φ s i (fun x => x) (fun σ v => ind (σ i I = a) * ind (φ.game.BelowInfo i I.val v))]
    by_cases h : s i I = a
    · simpa [ind,h] using cond i I b
    · simp [ind,h]
  · intro i I b
    rw [pure_sum φ s i (fun σ => changeAct φ σ i I b)
          (fun _ v => ind (φ.game.BelowInfo i I.val v)),
        pure_sum φ s i (fun x => x) (fun _ v => ind (φ.game.BelowInfo i I.val v))]
    exact cond i I b

private theorem pureWelfare (s : φ.game.Prof) :
    φ.game.expObj (φ.game.dirac s) CNF.sw = ∑ i : Fin 2, φ.game.util (outcome φ s) i := by
  unfold expObj
  apply Finset.sum_congr rfl
  intro i _
  simpa [CNF.sw,expPay] using pure_sum φ s i (fun x => x) (fun _ _ => 1)

private theorem allBelow (v : φ.Node) (hv : v ∈ φ.game.leaves) :
    φ.game.BelowInfo (0:Fin 2) 0 v := by
  refine ⟨root φ,rfl,Or.inr ?_⟩
  have hleaf := (Finset.mem_filter.mp hv).2
  rcases v with _|(_|(k|(⟨k,l⟩|⟨k,l,b⟩)))
  · simpa [IsLeaf,CNF.game] using hleaf
  · rw [stopPath];simp
  · simpa [IsLeaf,CNF.game] using hleaf
  · simpa [IsLeaf,CNF.game] using hleaf
  · rw [termPath]; exact ⟨_,List.mem_cons_self ..⟩

private theorem stopped {s : φ.game.Prof} (hr : (rootAct φ s).val = 0) : outcome φ s = stop φ :=
  (reachesOutcome φ s _ (by simp [leaves,IsLeaf,CNF.game,stop])).mp ((stopCons φ s).mpr hr)

private theorem win_move (s : φ.game.Prof) (L : ∀ k, {l // l ∈ φ.clause k}) (θ : Fin φ.n → Bool)
    (hL : ∀ k, θ (L k).val.1 = (L k).val.2) (hc : ∀ k, chosen φ s k = L k)
    (hx : ∀ j, assign φ s j = θ j) :
    ∀ i : Fin 2, φ.game.util (outcome φ s) i = (CNF.winPay i : ℝ) := by
  intro i
  unfold outcome
  cases rootAct φ s using Fin.cases with
  | zero => rfl
  | succ k => simp [hc,hx,util,CNF.game,term,hL]

end SATProfiles
open SATProfiles

theorem solution (φ : CNF) (hφ : φ.Satisfiable) :
    (∃ σ : φ.game.Prof, φ.game.IsAFCE (φ.game.dirac σ) ∧
        φ.game.expObj (φ.game.dirac σ) CNF.sw = 1) ∧
    (∃ σ : φ.game.Prof, φ.game.IsAFCCE (φ.game.dirac σ) ∧
        φ.game.expObj (φ.game.dirac σ) CNF.sw = 1) := by
  classical
  obtain ⟨θ,hθ⟩ := hφ
  choose l hl ht using hθ
  let L (k) : {l // l ∈ φ.clause k} := ⟨l k,hl k⟩
  let s := fromChoices φ 0 L θ
  have root0 : rootAct φ s = 0 := root_choices ..
  have hs := stopped φ (congrArg Fin.val root0)
  have ce := win_tests φ s (by
    intro i I a
    dsimp only
    rw [hs]
    by_cases hi : i = (0:Fin 2)
    · subst i
      by_cases hI : I = R φ
      · subst I
        let d := changeAct φ s (0:Fin 2) (R φ) a
        have hc (k) : chosen φ d k = L k := by
          have hn : C φ k ≠ R φ := by intro e; have h := congrArg Fin.val e; simp [C,R] at h
          unfold d chosen
          rw [at_same,Function.update_of_ne hn]
          exact lit_choices φ 0 L θ k
        have hx (j) : assign φ d j = θ j := by
          unfold d assign
          rw [at_other _ _ _ _ _ _ (by decide : (1:Fin 2) ≠ 0)]
          exact assign_choices φ 0 L θ j
        have hh := win_move φ d L θ ht hc hx (0:Fin 2)
        have h1 := allBelow φ _ (outcome_leaf φ d)
        have h2 := allBelow φ _ (outcome_leaf φ s)
        rw [hs] at h2
        change φ.game.util (outcome φ d) (0:Fin 2) * ind (φ.game.BelowInfo (0:Fin 2) 0 (outcome φ d)) ≤ _
        rw [hh]
        change (CNF.winPay (0:Fin 2) : ℝ) * ind (φ.game.BelowInfo (0:Fin 2) 0 (outcome φ d)) ≤ (CNF.winPay (0:Fin 2) : ℝ) * ind (φ.game.BelowInfo (0:Fin 2) 0 (stop φ))
        simp only [ind,if_pos h1,if_pos h2,le_refl]
      · have hr : (rootAct φ (changeAct φ s (0:Fin 2) I a)).val = 0 := by
          unfold rootAct
          rw [at_same,Function.update_of_ne (Ne.symm hI)]
          exact congrArg Fin.val root0
        rw [stopped φ hr]
    · have hr : (rootAct φ (changeAct φ s i I a)).val = 0 := by
        unfold rootAct
        rw [at_other _ _ _ _ _ _ (Ne.symm hi)]
        exact congrArg Fin.val root0
      rw [stopped φ hr])
  have sw : φ.game.expObj (φ.game.dirac s) CNF.sw = 1 := by
    rw [pureWelfare,hs]
    change (∑ i : Fin 2, (CNF.winPay i : ℝ)) = 1
    rw [Fin.sum_univ_two]
    norm_num [util,CNF.game,stop,CNF.winPay]
  exact ⟨⟨s,ce.1,sw⟩,⟨s,ce.2,sw⟩⟩

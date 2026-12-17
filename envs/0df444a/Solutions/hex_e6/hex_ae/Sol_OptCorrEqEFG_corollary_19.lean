-- Prove2me | solution 1 for OptCorrEqEFG.corollary_19
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:31:12.505483+00:00
-- url     : https://prove2.me/submissions/1564d4e8-69d7-4f2e-a759-749054342d40

import Theorems.hex_f6.hex_7f.Thm_OptCorrEqEFG_lemma_17
import Theorems.hex_e9.hex_f9.Thm_OptCorrEqEFG_lemma_18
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

private theorem pureWelfare (s : φ.game.Prof) :
    φ.game.expObj (φ.game.dirac s) CNF.sw = ∑ i : Fin 2, φ.game.util (outcome φ s) i := by
  unfold expObj
  apply Finset.sum_congr rfl
  intro i _
  simpa [CNF.sw,expPay] using pure_sum φ s i (fun x => x) (fun _ _ => 1)

private theorem af_implies_coarse {V : Type} [Fintype V] [DecidableEq V] (G : EFG V)
    (μ : G.Prof → ℝ) (h : G.IsAFCE μ) : G.IsAFCCE μ := by
  classical
  intro i I b
  have splitRec (F : G.Prof → V → ℝ) :
      (∑ a, ∑ σ, ∑ v ∈ G.leaves, F σ v * ind (σ i I = a) * ind (G.BelowInfo i I.val v)) =
        ∑ σ, ∑ v ∈ G.leaves, F σ v * ind (G.BelowInfo i I.val v) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro σ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v _
    simp [ind,mul_ite,ite_mul]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun a _ => h i I a b)
  simpa only [splitRec] using hh


private theorem dirac_plan (s : φ.game.Prof) : φ.game.IsPlan (φ.game.dirac s) := by
  constructor
  · intro x; unfold dirac; split <;> norm_num
  · simp [dirac]
private theorem termBelow (k : Fin φ.m) (l : {l // l ∈ φ.clause k}) (b) :
    φ.game.BelowInfo (1:Fin 2) l.val.1.val (term φ k l b) :=
  ⟨li φ k l,rfl,Or.inr ⟨Sum.inr (if b then 1 else 0),by rw [termPath];simp⟩⟩

private theorem pure_one (s : φ.game.Prof) (hs : φ.game.IsAFCCE (φ.game.dirac s)) :
    φ.game.expObj (φ.game.dirac s) CNF.sw = 1 := by
  rw [pureWelfare]
  generalize hr : rootAct φ s = r
  cases r using Fin.cases with
  | zero =>
    have he : outcome φ s = stop φ := by simp [outcome,hr]
    rw [he]
    change (∑ i : Fin 2, (CNF.winPay i : ℝ)) = 1
    rw [Fin.sum_univ_two];norm_num [CNF.winPay]
  | succ k =>
    let l := chosen φ s k
    let x := l.val.1
    have he : outcome φ s = term φ k l (assign φ s x) := by simp [outcome,hr,l,x]
    by_cases good : assign φ s x = l.val.2
    · rw [he]
      have hpay (i : Fin 2) : φ.game.util (term φ k l (assign φ s x)) i = (CNF.winPay i : ℝ) := by
        simp [util,CNF.game,term,good]
      simp only [hpay]
      rw [Fin.sum_univ_two];norm_num [CNF.winPay]
    · let a : Fin (φ.game.numAct (1:Fin 2) (X φ x).val) :=
        ⟨if l.val.2 then 1 else 0,by change _ < φ.game.numAct (1:Fin 2) x.val;rw [avar];split <;> decide⟩
      let d := changeAct φ s (1:Fin 2) (X φ x) a
      have hroot : rootAct φ d = k.succ := by
        unfold d rootAct; rw [at_other _ _ _ _ _ _ (by decide : (0:Fin 2) ≠ 1)];exact hr
      have hcl : chosen φ d k = l := by
        unfold d chosen;rw [at_other _ _ _ _ _ _ (by decide : (0:Fin 2) ≠ 1)];rfl
      have hvar : assign φ d x = l.val.2 := by
        unfold d assign;rw [at_same,Function.update_self]; cases hb : l.val.2 <;> simp [a,hb]
      have hd : outcome φ d = term φ k l l.val.2 := by simp [outcome,hroot,hcl,show l.val.1 = x from rfl,hvar]
      let f := fun (_ : φ.game.Prof) v => ind (φ.game.BelowInfo (1:Fin 2) x.val v)
      let T := fun σ => changeAct φ σ (1:Fin 2) (X φ x) a
      have h := hs (1:Fin 2) (X φ x) a
      change (∑ σ, ∑ v ∈ φ.game.leaves, φ.game.dirac s σ * φ.game.chanceProb v * φ.game.util v (1:Fin 2) * ind (φ.game.ProfCons (T σ) v) * f σ v) ≤
        (∑ σ, ∑ v ∈ φ.game.leaves, φ.game.dirac s σ * φ.game.chanceProb v * φ.game.util v (1:Fin 2) * ind (φ.game.ProfCons σ v) * f σ v) at h
      rw [pure_sum φ s _ T f,pure_sum φ s _ (fun σ => σ) f,show T s = d from rfl,hd,he] at h
      have one (b) : f s (term φ k l b) = 1 := if_pos (termBelow φ k l b)
      simp only [one,mul_one] at h
      have hu : φ.game.util (term φ k l l.val.2) (1:Fin 2) = 2 := by simp [util,CNF.game,term,CNF.winPay]
      have hz : φ.game.util (term φ k l (assign φ s x)) (1:Fin 2) = 0 := by simp [util,CNF.game,term,good,CNF.zeroPay]
      linarith

end SATProfiles
open SATProfiles

theorem solution (φ : CNF) :
    ((∃ σ : φ.game.Prof, φ.game.IsAFCE (φ.game.dirac σ)) ↔ φ.Satisfiable) ∧
    ((∃ σ : φ.game.Prof, φ.game.IsAFCCE (φ.game.dirac σ)) ↔ φ.Satisfiable) := by
  have co (s : φ.game.Prof) (h : φ.game.IsAFCCE (φ.game.dirac s)) : φ.Satisfiable := by
    by_contra hn
    exact (lemma_18 φ hn).2 _ (dirac_plan φ s) h (pure_one φ s h)
  constructor <;> constructor
  · rintro ⟨s,h⟩;exact co s (af_implies_coarse _ _ h)
  · intro h; obtain ⟨s,hs,-⟩ := (lemma_17 φ h).1;exact ⟨s,hs⟩
  · rintro ⟨s,h⟩;exact co s h
  · intro h; obtain ⟨s,hs,-⟩ := (lemma_17 φ h).2;exact ⟨s,hs⟩

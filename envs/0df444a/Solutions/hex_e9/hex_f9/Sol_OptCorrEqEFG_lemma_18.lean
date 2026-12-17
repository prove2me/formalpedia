-- Prove2me | solution 1 for OptCorrEqEFG.lemma_18
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:29:59.840283+00:00
-- url     : https://prove2.me/submissions/2a01ddb5-d9ae-4eb8-ba64-428c5c82c20a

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

private theorem mix_sum (μ : φ.game.Prof → ℝ) (i : Fin 2) (T : φ.game.Prof → φ.game.Prof)
    (f : φ.game.Prof → φ.Node → ℝ) :
    (∑ σ, ∑ v ∈ φ.game.leaves, μ σ * φ.game.chanceProb v * φ.game.util v i *
        ind (φ.game.ProfCons (T σ) v) * f σ v) =
    ∑ σ, μ σ * (φ.game.util (outcome φ (T σ)) i * f σ (outcome φ (T σ))) := by
  apply Finset.sum_congr rfl; intro σ _
  calc
    _ = ∑ v ∈ φ.game.leaves, (μ σ * (φ.game.util v i * f σ v)) * ind (φ.game.ProfCons (T σ) v) := by
      apply Finset.sum_congr rfl; intro v hv
      rw [chance_one φ v hv]; ring
    _ = _ := sum_leaf φ (T σ) _

private theorem flip_pay (s : φ.game.Prof) :
    φ.game.util (outcome φ s) (1:Fin 2) = -2 * φ.game.util (outcome φ s) (0:Fin 2) ∧
    -1 ≤ φ.game.util (outcome φ s) (0:Fin 2) := by
  unfold outcome
  cases rootAct φ s using Fin.cases with
  | zero => change ((2 : ℚ) : ℝ) = -2 * ((-1 : ℚ) : ℝ) ∧ (-1 : ℝ) ≤ ((-1 : ℚ) : ℝ); norm_num
  | succ k => simp only [Fin.cases_succ,util,CNF.game,term]; split <;> norm_num [CNF.zeroPay,CNF.winPay]

private theorem welfare_eq (μ : φ.game.Prof → ℝ) : φ.game.expObj μ CNF.sw =
    -(∑ s, μ s * φ.game.util (outcome φ s) (0:Fin 2)) := by
  have pay (i : Fin 2) : φ.game.expPay μ i = ∑ s, μ s * φ.game.util (outcome φ s) i := by
    simpa [expPay] using mix_sum φ μ i (fun s => s) (fun _ _ => 1)
  change (∑ i : Fin 2, (CNF.sw i : ℝ) * φ.game.expPay μ i) = _
  rw [Fin.sum_univ_two,pay,pay]
  simp only [CNF.sw,Rat.cast_one,one_mul,← Finset.sum_add_distrib,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl;intro s _
  rw [(flip_pay φ s).1];ring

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

private def force (s : φ.game.Prof) (k : Fin φ.m) :=
  changeAct φ s (0:Fin 2) (R φ) ((k.succ).cast (aroot φ).symm)

private theorem forced (s : φ.game.Prof) (k : Fin φ.m) :
    outcome φ (force φ s k) = term φ k (chosen φ s k) (assign φ s (chosen φ s k).val.1) := by
  have hr : rootAct φ (force φ s k) = k.succ := by
    unfold rootAct force; rw [at_same,Function.update_self];rfl
  have hc : chosen φ (force φ s k) k = chosen φ s k := by
    have hn : C φ k ≠ R φ := by intro he; have := congrArg Fin.val he; simp [C,R] at this
    unfold chosen force;rw [at_same,Function.update_of_ne hn]
  have hx (j) : assign φ (force φ s k) j = assign φ s j := by
    unfold assign force;rw [at_other _ _ _ _ _ _ (by decide : (1:Fin 2) ≠ 0)]
  simp [outcome,hr,hc,hx]

private theorem root_test (μ : φ.game.Prof → ℝ) (hc : φ.game.IsAFCCE μ) (k : Fin φ.m) :
    ∑ s, μ s * φ.game.util (outcome φ (force φ s k)) (0:Fin 2) ≤
      ∑ s, μ s * φ.game.util (outcome φ s) (0:Fin 2) := by
  let T := fun s => force φ s k
  let f := fun (_ : φ.game.Prof) v => ind (φ.game.BelowInfo (0:Fin 2) 0 v)
  have h := hc (0:Fin 2) (R φ) (k.succ.cast (aroot φ).symm)
  change (∑ σ, ∑ v ∈ φ.game.leaves, μ σ * φ.game.chanceProb v * φ.game.util v (0:Fin 2) * ind (φ.game.ProfCons (T σ) v) * f σ v) ≤ (∑ σ, ∑ v ∈ φ.game.leaves, μ σ * φ.game.chanceProb v * φ.game.util v (0:Fin 2) * ind (φ.game.ProfCons σ v) * f σ v) at h
  rw [mix_sum φ μ (0:Fin 2) T f,mix_sum φ μ (0:Fin 2) (fun s => s) f] at h
  have ones (s t : φ.game.Prof) : f s (outcome φ t) = 1 := if_pos (allBelow φ _ (outcome_leaf φ t))
  simpa only [ones,mul_one,T] using h

end SATProfiles
open SATProfiles

theorem solution (φ : CNF) (hφ : ¬ φ.Satisfiable) :
    (∀ μ : φ.game.Prof → ℝ, φ.game.IsPlan μ → φ.game.IsAFCE μ →
        φ.game.expObj μ CNF.sw ≠ 1) ∧
    (∀ μ : φ.game.Prof → ℝ, φ.game.IsPlan μ → φ.game.IsAFCCE μ →
        φ.game.expObj μ CNF.sw ≠ 1) := by
  classical
  suffices bad : ∀ μ : φ.game.Prof → ℝ, φ.game.IsPlan μ → φ.game.IsAFCCE μ →
      φ.game.expObj μ CNF.sw ≠ 1 from ⟨fun μ h hc => bad μ h (af_implies_coarse _ μ hc),bad⟩
  intro μ hμ hc he
  obtain ⟨s,hs⟩ : ∃ s, 0 < μ s := by
    by_contra! hn
    have := Finset.sum_nonpos (s := Finset.univ) (fun s _ => hn s)
    rw [hμ.2] at this;norm_num at this
  obtain ⟨k,hk⟩ : ∃ k, assign φ s (chosen φ s k).val.1 ≠ (chosen φ s k).val.2 := by
    by_contra! hn
    exact hφ ⟨assign φ s,fun k => ⟨_,(chosen φ s k).property,hn k⟩⟩
  have zeroPay : φ.game.util (outcome φ (force φ s k)) (0:Fin 2) = 0 := by
    rw [forced];simp [util,CNF.game,term,hk,CNF.zeroPay]
  have gt : ∑ t, μ t * (-1) < ∑ t, μ t * φ.game.util (outcome φ (force φ t k)) (0:Fin 2) := by
    apply Finset.sum_lt_sum
    · intro t _;exact mul_le_mul_of_nonneg_left (flip_pay φ _).2 (hμ.1 t)
    · exact ⟨s,Finset.mem_univ _,by rw [zeroPay];linarith⟩
  rw [← Finset.sum_mul,hμ.2,one_mul] at gt
  rw [welfare_eq] at he
  linarith [root_test φ μ hc k]

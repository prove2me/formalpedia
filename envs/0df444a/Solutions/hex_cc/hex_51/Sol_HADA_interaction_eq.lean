-- Prove2me | solution 1 for HADA.interaction_eq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:30:26.532776+00:00
-- url     : https://prove2.me/submissions/4943d124-1c3d-4e2f-8155-ebbfc3f50b6b

import Definitions.hex_bd.hex_8a.Def_HADA_Defs
import Theorems.hex_e8.hex_a4.Thm_HADA_Proc_run_valid
import Theorems.hex_4f.hex_71.Thm_HADA_Proc_run_resp
import Theorems.hex_7c.hex_3a.Thm_HADA_Proc_run_law
set_option autoImplicit false
open MeasureTheory IsRandomnessNecessaryADA.Plain
namespace HADA
theorem inter_pubT_snoc {X : Type} (γ : ℝ) (A : Analyst X) (l : List ℤ) (a : ℤ) :
    pubT γ A (l ++ [a]) = pubT γ A l ++ [(QA γ A l, γ * (a : ℝ))] := by
  simp [pubT, List.foldl_append, QA]
theorem inter_pubT_length {X : Type} (γ : ℝ) (A : Analyst X) (l : List ℤ) :
    (pubT γ A l).length = l.length := by
  induction l using List.reverseRecOn with
  | nil => simp [pubT]
  | append_singleton l a ih => rw [inter_pubT_snoc]; simp [ih]
theorem inter_pubT_getElem {X : Type} (γ : ℝ) (A : Analyst X) (l : List ℤ) (t : ℕ)
    (ht : t < (pubT γ A l).length) :
    (pubT γ A l)[t] = (QA γ A (l.take t),
      γ * ((l[t]'(by rw [inter_pubT_length] at ht; exact ht)) : ℝ)) := by
  induction l using List.reverseRecOn generalizing t with
  | nil => simp [pubT] at ht
  | append_singleton l a ih =>
    have hlen := inter_pubT_length γ A l
    simp only [inter_pubT_snoc]
    have ht' : t < l.length + 1 := by
      rw [inter_pubT_length] at ht; simpa using ht
    rcases Nat.lt_or_ge t l.length with h | h
    · rw [List.getElem_append_left (by rw [hlen]; exact h), ih t (by rw [hlen]; exact h)]
      simp [List.take_append_of_le_length h.le, List.getElem_append_left h]
    · have heq : t = l.length := by omega
      subst heq
      rw [List.getElem_append_right (by rw [hlen])]
      simp [hlen]
theorem mem_pubT {X : Type} (γ : ℝ) (A : Analyst X) (ans : List ℤ)
    (qa : StatisticalQuery X × ℝ) (h : qa ∈ pubT γ A ans) :
    ∃ t, ∃ ht : t < ans.length, qa = (QA γ A (ans.take t), γ * (ans[t] : ℝ)) := by
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem h
  have ht' : t < ans.length := by rw [inter_pubT_length] at ht; exact ht
  exact ⟨t, ht', inter_pubT_getElem γ A ans t ht⟩
theorem inter_step_ans_prefix {k p b : ℕ} (st : St) (x : (Fin k ⊕ (Fin p × Fin b)) × ℤ) :
    st.ans <+: (St.step st x).ans := by
  rcases x with ⟨c | c, r⟩
  · simp [St.step]
  · simp only [St.step]
    split_ifs <;> simp
theorem inter_foldl_prefix {k p b : ℕ} (r : List ((Fin k ⊕ (Fin p × Fin b)) × ℤ)) (st : St) :
    st.ans <+: (r.foldl St.step st).ans := by
  induction r generalizing st with
  | nil => simp
  | cons x r ih => exact (inter_step_ans_prefix st x).trans (ih _)
theorem inter_fold_prefix {k p b : ℕ} (h r : List ((Fin k ⊕ (Fin p × Fin b)) × ℤ)) :
    (fold h).ans <+: (fold (h ++ r)).ans := by
  unfold fold; rw [List.foldl_append]; exact inter_foldl_prefix r _
theorem inter_fold_take_prefix {k p b : ℕ} (h : List ((Fin k ⊕ (Fin p × Fin b)) × ℤ)) (m : ℕ) :
    (fold (h.take m)).ans <+: (fold h).ans := by
  have := inter_fold_prefix (h.take m) (h.drop m)
  rwa [List.take_append_drop] at this
theorem inter_resp_congr {X : Type} (prm : Prm) (S : (j : Fin prm.p) → Fin (prm.n j) → X)
    (Q1 Q2 : List ℤ → StatisticalQuery X) (c : Comp prm) (h : Hist (Comp prm))
    (η : Fin (prm.F + 1) → ℤ)
    (hQ : ∀ n, Q1 ((fold h).ans.take n) = Q2 ((fold h).ans.take n)) :
    resp prm S Q1 c h η = resp prm S Q2 c h η := by
  have h1 : Q1 (fold h).ans = Q2 (fold h).ans := by
    simpa using hQ (fold h).ans.length
  have h2 : score Q1 (fold h) = score Q2 (fold h) := by
    funext j x
    unfold score
    congr 1
    apply List.map_congr_left
    intro c _
    rw [hQ]
  have h3 : mu prm S Q1 (fold h) = mu prm S Q2 (fold h) := by
    funext j f
    unfold mu wts
    rw [h2]
  unfold resp
  simp only [h1, h3]
theorem inter_run_agree {C : Type} {M : ℕ} (P1 P2 : Proc C M) (hnext : P1.next = P2.next)
    (ω : C → Fin M → ℤ) (F m0 : ℕ) (hm0 : m0 ≤ (P2.run ω F).length)
    (hresp : ∀ m, m < m0 → ∀ c η, P1.resp c ((P2.run ω F).take m) η =
      P2.resp c ((P2.run ω F).take m) η) :
    (P1.run ω F).take m0 = (P2.run ω F).take m0 := by
  set H1 := P1.run ω F with hH1
  set H2 := P2.run ω F with hH2
  obtain ⟨hl1, hn1, he1⟩ := Proc.run_valid P1 ω F
  obtain ⟨hl2, hn2, he2⟩ := Proc.run_valid P2 ω F
  rw [← hH1] at hl1 hn1 he1
  rw [← hH2] at hl2 hn2 he2
  suffices ∀ m, m ≤ m0 → H1.take m = H2.take m from this m0 le_rfl
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    have hmm : m < m0 := by omega
    have hm2 : m < H2.length := by omega
    have ih' := ih (by omega)
    have hn2m := hn2 m hm2
    have hm1 : m < H1.length := by
      by_contra hc
      push Not at hc
      have hH1eq : H1 = H2.take m := by rw [← ih', List.take_of_length_le hc]
      have hlen : H1.length = m := by rw [hH1eq, List.length_take]; omega
      have hlt : H1.length < F := by omega
      have := he1 hlt
      rw [hH1eq, hnext, hn2m] at this
      exact absurd this (by simp)
    have hn1m := hn1 m hm1
    rw [ih', hnext, hn2m] at hn1m
    have hc : (H1[m]'hm1).1 = (H2[m]'hm2).1 := by
      have := Option.some.inj hn1m; exact this.symm
    have hr1 : (H1[m]'hm1).2 = P1.resp (H1[m]'hm1).1 (H1.take m) (ω (H1[m]'hm1).1) :=
      Proc.run_resp P1 ω F m hm1
    have hr2 : (H2[m]'hm2).2 = P2.resp (H2[m]'hm2).1 (H2.take m) (ω (H2[m]'hm2).1) :=
      Proc.run_resp P2 ω F m hm2
    have hval : H1[m]'hm1 = H2[m]'hm2 := by
      apply Prod.ext hc
      rw [hr1, hr2, hc, ih', hresp m hmm]
    rw [List.take_succ_eq_append_getElem hm1, List.take_succ_eq_append_getElem hm2, ih', hval]
theorem inter_core {X : Type} (prm : Prm) (S : (j : Fin prm.p) → Fin (prm.n j) → X)
    (Q1 Q2 : List ℤ → StatisticalQuery X) (ω : Seed prm) (t : ℕ)
    (ht : t < (fold (trans prm S Q2 ω)).ans.length)
    (hQ : ∀ i, i ≤ t → Q1 ((fold (trans prm S Q2 ω)).ans.take i) =
      Q2 ((fold (trans prm S Q2 ω)).ans.take i)) :
    (fold (trans prm S Q1 ω)).ans[t]? = (fold (trans prm S Q2 ω)).ans[t]? := by
  set H2 := trans prm S Q2 ω with hH2
  set H1 := trans prm S Q1 ω with hH1
  set ans := (fold H2).ans with hans
  have hex : ∃ m, t < (fold (H2.take m)).ans.length :=
    ⟨H2.length, by rw [List.take_length]; exact ht⟩
  classical
  set m0 := Nat.find hex with hm0def
  have hspec : t < (fold (H2.take m0)).ans.length := Nat.find_spec hex
  have hmin : ∀ m, m < m0 → (fold (H2.take m)).ans.length ≤ t := by
    intro m hm
    have := Nat.find_min hex hm
    omega
  have hm0le : m0 ≤ H2.length :=
    Nat.find_min' hex (by rw [List.take_length]; exact ht)
  have hagree : H1.take m0 = H2.take m0 := by
    apply inter_run_agree (proc prm S Q1) (proc prm S Q2) rfl ω prm.F m0 hm0le
    intro m hm c η
    apply inter_resp_congr
    intro n
    change Q1 (List.take n (fold (List.take m H2)).ans) = Q2 (List.take n (fold (List.take m H2)).ans)
    have hpre := inter_fold_take_prefix H2 m
    rw [← hans] at hpre
    have hL := List.prefix_iff_eq_take.mp hpre
    rw [hL, List.take_take]
    apply hQ
    have := hmin m hm
    omega
  have hp1 : (fold (H2.take m0)).ans <+: (fold H1).ans := by
    rw [← hagree]; exact inter_fold_take_prefix H1 m0
  have hp2 : (fold (H2.take m0)).ans <+: ans := inter_fold_take_prefix H2 m0
  obtain ⟨r1, hr1⟩ := hp1
  obtain ⟨r2, hr2⟩ := hp2
  rw [← hr1, ← hr2, List.getElem?_append_left hspec, List.getElem?_append_left hspec]
theorem interaction_eq {X : Type} (prm : Prm) (A : Analyst X) (s : Fin (∑ j, prm.n j) → X)
    (ω : Seed prm)
    (h : (fold (trans prm (blocksOf prm s) (QA prm.γ A) ω)).ans.length = prm.k) :
    interaction (mech prm ω) A s prm.k =
      pubT prm.γ A (fold (trans prm (blocksOf prm s) (QA prm.γ A) ω)).ans := by
  set ans := (fold (trans prm (blocksOf prm s) (QA prm.γ A) ω)).ans with hans
  have key : ∀ t, t ≤ prm.k → interaction (mech prm ω) A s t = pubT prm.γ A (ans.take t) := by
    intro t
    induction t with
    | zero => intro _; simp [interaction, pubT]
    | succ t ih =>
      intro ht
      have ht' : t < ans.length := by omega
      have ih' := ih (by omega)
      rw [List.take_succ_eq_append_getElem ht', inter_pubT_snoc]
      set T := interaction (mech prm ω) A s t with hT
      have hQA : QA prm.γ A (ans.take t) = A T := by rw [ih']; rfl
      rw [hQA, ← ih']
      show T ++ [(A T, mech prm ω s T (A T))] = _
      congr 3
      have hTlen : T.length = t := by
        rw [ih', inter_pubT_length, List.length_take]; omega
      have hcore := inter_core prm (blocksOf prm s)
        (fun as => (T.map Prod.fst ++ [A T]).getD as.length (A T)) (QA prm.γ A) ω t ht' (by
          intro i hi
          have hlen : (ans.take i).length = i := by rw [List.length_take]; omega
          show (T.map Prod.fst ++ [A T]).getD (ans.take i).length (A T) = QA prm.γ A (ans.take i)
          rw [hlen]
          rcases Nat.lt_or_ge i t with h | h
          · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hTlen]; omega)]
            have hiT : i < T.length := by omega
            rw [List.getElem?_map, List.getElem?_eq_getElem hiT]
            simp only [Option.map_some, Option.getD_some]
            have hg := inter_pubT_getElem prm.γ A (ans.take t) i (by rw [← ih']; exact hiT)
            have hTi : T[i]'hiT = (pubT prm.γ A (ans.take t))[i]'(by rw [← ih']; exact hiT) := by
              simp only [ih']
            rw [hTi, hg, List.take_take, min_eq_left h.le]
          · have heq : i = t := by omega
            subst heq
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [hTlen])]
            simp [hTlen, hQA])
      unfold mech
      simp only [hTlen]
      rw [hcore, List.getElem?_eq_getElem ht']
  have := key prm.k le_rfl
  rwa [List.take_of_length_le (by rw [h])] at this
end HADA

open MeasureTheory IsRandomnessNecessaryADA.Plain
open HADA
theorem solution {X : Type} (prm : Prm) (A : Analyst X) (s : Fin (∑ j, prm.n j) → X)
    (ω : Seed prm)
    (h : (fold (trans prm (blocksOf prm s) (QA prm.γ A) ω)).ans.length = prm.k) :
    interaction (mech prm ω) A s prm.k =
      pubT prm.γ A (fold (trans prm (blocksOf prm s) (QA prm.γ A) ω)).ans := @HADA.interaction_eq X prm A s ω h

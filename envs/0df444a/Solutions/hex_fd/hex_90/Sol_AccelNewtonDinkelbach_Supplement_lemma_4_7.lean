-- Prove2me | solution 1 for AccelNewtonDinkelbach.Supplement.lemma_4_7
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:48:25.145486+00:00
-- url     : https://prove2.me/submissions/62202bd6-a645-4858-84f5-9a2731ca1cad

import Mathlib
import Definitions.hex_10.hex_99.Def_AccelNewtonDinkelbach_Supplement_M2VPIFractional
import Definitions.hex_d7.hex_3c.Def_AccelNewtonDinkelbach_Supplement_Grapevine

open AccelNewtonDinkelbach
open AccelNewtonDinkelbach.Supplement

set_option autoImplicit false

/-- **Lemma 4.7 (warm-started Grapevine solves the next dual LP).**
Dadush, Koh, Natura, Végh, arXiv:2004.08634v4, Lemma 4.7, p.14.
The universal quantification over Grapevine outputs includes every allowed tie-break. -/
theorem solution {n m : ℕ} (M : M2VPI n m) (A : Fin m → Prop) (u : Fin n)
    (δ δ' : ℝ) (hδ : δ' < δ) (y : Fin n → ℝ) (hy : M.DualOptimal A u δ y) :
    let input : M2VPI.SplitNode n → EReal := fun v =>
      match v with | none => (δ' : EReal) | some w => (y w : EReal)
    ∀ (output : M2VPI.SplitNode n → EReal) (P : M.SplitWalk A u),
      M.Grapevine A u input output P →
      ∃ z : Fin n → ℝ, (∀ v, output (some v) = (z v : EReal)) ∧ output none = (δ' : EReal) ∧
        ((¬ M.DualFeasible A u δ' z → M.paramF A u δ' = ⊥) ∧
          (M.DualFeasible A u δ' z → M.DualOptimal A u δ' z ∧ P.IsShortest input)) := by
            classical
            intro input output P hG
            obtain ⟨ys, pred, h0, hstep, hout, hPs, hPe⟩ := hG
            -- basic walk facts
            have hvnil : ∀ s t, M.IsSplitWalkEdges A u s t [] ↔ s = t := fun s t => Iff.rfl
            have hvcons : ∀ s t e es, M.IsSplitWalkEdges A u s t (e :: es) ↔
                A e ∧ M.splitTail e = s ∧ M.IsSplitWalkEdges A u (M.splitHead u e) t es :=
              fun _ _ _ _ => Iff.rfl
            have hcnil : M2VPI.Walk.cost M [] = 0 := rfl
            have hgnil : M2VPI.Walk.gain M [] = 1 := rfl
            have hccons : ∀ e es, M2VPI.Walk.cost M (e :: es) = M.cost e + M.gain e * M2VPI.Walk.cost M es :=
              fun _ _ => rfl
            have hgcons : ∀ e es, M2VPI.Walk.gain M (e :: es) = M.gain e * M2VPI.Walk.gain M es :=
              fun _ _ => rfl
            have hsT : ∀ e, M.splitTail e = some (M.tail e) := fun _ => rfl
            have hsH : ∀ e, M.splitHead u e = if M.head e = u then none else some (M.head e) := fun _ => rfl
            have hsHne : ∀ e, M.splitHead u e ≠ some u := by
              intro e; rw [hsH]; split_ifs with h
              · simp
              · simpa using h
            have hsHsome : ∀ e v, v ≠ u → (M.splitHead u e = some v ↔ M.head e = v) := by
              intro e v hv; rw [hsH]; split_ifs with h
              · simp only [false_iff]; intro h'; exact hv (h' ▸ h)
              · simp
            have hsHnone : ∀ e, (M.splitHead u e = none ↔ M.head e = u) := by
              intro e; rw [hsH]; split_ifs with h <;> simp [h]
            have hgpos : ∀ l, 0 < M2VPI.Walk.gain M l := by
              intro l; induction l with
              | nil => rw [hgnil]; norm_num
              | cons e es ih => rw [hgcons]; exact mul_pos (M.gain_pos e) ih
            have htele : ∀ L : M2VPI.SplitNode n → ℝ,
                (∀ e, A e → L (some (M.tail e)) ≤ M.cost e + M.gain e * L (M.splitHead u e)) →
                ∀ l s t, M.IsSplitWalkEdges A u s t l →
                  L s ≤ M2VPI.Walk.cost M l + M2VPI.Walk.gain M l * L t := by
              intro L hL l
              induction l with
              | nil => intro s t h; rw [hvnil] at h; subst h; rw [hcnil, hgnil]; simp
              | cons e es ih =>
                intro s t h
                obtain ⟨hA, hs, hr⟩ := (hvcons _ _ _ _).1 h
                have h1 := ih _ _ hr
                have hg := M.gain_pos e
                rw [hccons, hgcons, ← hs, hsT]
                have h2 := hL e hA
                nlinarith
            have happ : ∀ l1 s w l2 t, M.IsSplitWalkEdges A u s w l1 → M.IsSplitWalkEdges A u w t l2 →
                M.IsSplitWalkEdges A u s t (l1 ++ l2) := by
              intro l1; induction l1 with
              | nil => intro s w l2 t h1 h2; rw [hvnil] at h1; subst h1; simpa using h2
              | cons e es ih =>
                intro s w l2 t h1 h2
                obtain ⟨hA, hs, hr⟩ := (hvcons _ _ _ _).1 h1
                exact (hvcons _ _ _ _).2 ⟨hA, hs, ih _ _ _ _ hr h2⟩
            have hcapp : ∀ l1 l2, M2VPI.Walk.cost M (l1 ++ l2) =
                M2VPI.Walk.cost M l1 + M2VPI.Walk.gain M l1 * M2VPI.Walk.cost M l2 := by
              intro l1 l2; induction l1 with
              | nil => simp [hcnil, hgnil]
              | cons e es ih => simp only [List.cons_append, hccons, hgcons, ih]; ring
            have hgapp : ∀ l1 l2, M2VPI.Walk.gain M (l1 ++ l2) =
                M2VPI.Walk.gain M l1 * M2VPI.Walk.gain M l2 := by
              intro l1 l2; induction l1 with
              | nil => simp [hgnil]
              | cons e es ih => simp only [List.cons_append, hgcons, ih]; ring
            have huniq : ∀ l s t t', M.IsSplitWalkEdges A u s t l → M.IsSplitWalkEdges A u s t' l → t = t' := by
              intro l; induction l with
              | nil => intro s t t' h1 h2; rw [hvnil] at h1 h2; rw [← h1, ← h2]
              | cons e es ih =>
                intro s t t' h1 h2
                exact ih _ _ _ ((hvcons _ _ _ _).1 h1).2.2 ((hvcons _ _ _ _).1 h2).2.2
            have hnone_walk : ∀ l t, M.IsSplitWalkEdges A u none t l → l = [] ∧ t = none := by
              intro l t h
              cases l with
              | nil => rw [hvnil] at h; exact ⟨rfl, h.symm⟩
              | cons e es => obtain ⟨-, hs, -⟩ := (hvcons _ _ _ _).1 h; rw [hsT] at hs; cases hs
            have hfin_ne : ∀ l s t, l ≠ [] → M.IsSplitWalkEdges A u s t l → t ≠ some u := by
              intro l; induction l with
              | nil => intro s t h; exact absurd rfl h
              | cons e es ih =>
                intro s t _ h
                obtain ⟨-, -, hr⟩ := (hvcons _ _ _ _).1 h
                by_cases hes : es = []
                · subst hes; rw [hvnil] at hr; rw [← hr]; exact hsHne e
                · exact ih _ _ hes hr
            set N := Fintype.card (M2VPI.SplitNode n) with hN
            have hupd : ∀ i < N, ∀ v, ys (i+1) v ≤ ys i v ∧
                (∀ e, A e → M.splitTail e = v →
                  ys (i+1) v ≤ (M.cost e : EReal) + (M.gain e : EReal) * ys i (M.splitHead u e)) ∧
                (pred (i+1) v = none → ys (i+1) v = ys i v) ∧
                (∀ e, pred (i+1) v = some e → A e ∧ M.splitTail e = v ∧
                  ys (i+1) v = (M.cost e : EReal) + (M.gain e : EReal) * ys i (M.splitHead u e) ∧
                  ys (i+1) v < ys i v) := by
              intro i hi v
              obtain ⟨h1, h2⟩ := hstep i hi
              have hle : ys (i+1) v ≤ ys i v := by
                rw [h1 v]; exact sInf_le (Set.mem_union_left _ (Set.mem_singleton _))
              refine ⟨hle, ?_, ?_, ?_⟩
              · intro e hA he; rw [h1 v]; exact sInf_le (Set.mem_union_right _ ⟨e, hA, he, rfl⟩)
              · intro hp
                have := h2 v
                split_ifs at this with hlt
                · obtain ⟨e, he, -⟩ := this; rw [hp] at he; cases he
                · exact le_antisymm hle (not_lt.mp hlt)
              · intro e hp
                have := h2 v
                split_ifs at this with hlt
                · obtain ⟨e', he', hA, hs, heq⟩ := this
                  rw [hp] at he'; cases he'
                  exact ⟨hA, hs, heq, hlt⟩
                · rw [hp] at this; cases this
            have hfin : ∀ k ≤ N, ∀ v, ∃ r : ℝ, ys k v = r := by
              intro k
              induction k with
              | zero => intro _ v; rw [h0]; cases v with
                | none => exact ⟨δ', rfl⟩
                | some w => exact ⟨y w, rfl⟩
              | succ k ih =>
                intro hk v
                obtain ⟨-, -, h3, h4⟩ := hupd k (by omega) v
                cases hp : pred (k+1) v with
                | none => rw [h3 hp]; exact ih (by omega) v
                | some e =>
                  obtain ⟨-, -, heq, -⟩ := h4 e hp
                  obtain ⟨r, hr⟩ := ih (by omega) (M.splitHead u e)
                  exact ⟨M.cost e + M.gain e * r, by rw [heq, hr]; norm_cast⟩
            obtain ⟨Y, hY⟩ : ∃ Y : ℕ → M2VPI.SplitNode n → ℝ, ∀ k ≤ N, ∀ v, ys k v = (Y k v : EReal) := by
              refine ⟨fun k v => (ys k v).toReal, fun k hk v => ?_⟩
              obtain ⟨r, hr⟩ := hfin k hk v
              show ys k v = ((ys k v).toReal : EReal); rw [hr, EReal.toReal_coe]
            have hY0n : Y 0 none = δ' := by
              have : ((Y 0 none : ℝ) : EReal) = (δ' : EReal) := by rw [← hY 0 (Nat.zero_le _) none, h0]
              exact_mod_cast this
            have hY0s : ∀ w, Y 0 (some w) = y w := by
              intro w
              have : ((Y 0 (some w) : ℝ) : EReal) = (y w : EReal) := by
                rw [← hY 0 (Nat.zero_le _) (some w), h0]
              exact_mod_cast this
            have hYupd : ∀ i < N, ∀ v, Y (i+1) v ≤ Y i v ∧
                (∀ e, A e → M.splitTail e = v → Y (i+1) v ≤ M.cost e + M.gain e * Y i (M.splitHead u e)) ∧
                (pred (i+1) v = none → Y (i+1) v = Y i v) ∧
                (∀ e, pred (i+1) v = some e → A e ∧ M.splitTail e = v ∧
                  Y (i+1) v = M.cost e + M.gain e * Y i (M.splitHead u e) ∧ Y (i+1) v < Y i v) := by
              intro i hi v
              obtain ⟨h1, h2, h3, h4⟩ := hupd i hi v
              have e1 := hY (i+1) hi
              have e0 := hY i hi.le
              refine ⟨?_, ?_, ?_, ?_⟩
              · rw [e1, e0] at h1; exact_mod_cast h1
              · intro e hA hs; have := h2 e hA hs; rw [e1, e0] at this
                exact_mod_cast this
              · intro hp; have := h3 hp; rw [e1, e0] at this; exact_mod_cast this
              · intro e hp; obtain ⟨hA, hs, heq, hlt⟩ := h4 e hp
                rw [e1, e0] at heq hlt
                refine ⟨hA, hs, ?_, by exact_mod_cast hlt⟩
                have : ((Y (i+1) v : ℝ) : EReal) = ((M.cost e + M.gain e * Y i (M.splitHead u e) : ℝ) : EReal) := by
                  rw [heq]; norm_cast
                exact_mod_cast this
            have hmono : ∀ v j k, j ≤ k → k ≤ N → Y k v ≤ Y j v := by
              intro v j k hjk hkN
              induction k, hjk using Nat.le_induction with
              | base => exact le_refl _
              | succ k hjk ih => exact ((hYupd k (by omega) v).1).trans (ih (by omega))
            have hYnone : ∀ k ≤ N, Y k none = δ' := by
              intro k; induction k with
              | zero => intro _; exact hY0n
              | succ k ih =>
                intro hk
                obtain ⟨-, -, h3, h4⟩ := hYupd k (by omega) none
                cases hp : pred (k+1) none with
                | none => rw [h3 hp]; exact ih (by omega)
                | some e => obtain ⟨-, hs, -⟩ := h4 e hp; rw [hsT] at hs; cases hs
            -- lower bound by walks
            have hlow : ∀ k ≤ N, ∀ l s t, M.IsSplitWalkEdges A u s t l → l.length ≤ k →
                Y k s ≤ M2VPI.Walk.cost M l + M2VPI.Walk.gain M l * Y 0 t := by
              intro k; induction k with
              | zero =>
                intro _ l s t h hl
                have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
                subst this; rw [hvnil] at h; subst h; rw [hcnil, hgnil]; simp
              | succ k ih =>
                intro hk l s t h hl
                cases l with
                | nil => exact ((hYupd k (by omega) s).1).trans (ih (by omega) [] s t h (by simp))
                | cons e es =>
                  obtain ⟨hA, hs, hr⟩ := (hvcons _ _ _ _).1 h
                  have h1 := (hYupd k (by omega) s).2.1 e hA hs
                  have h2 := ih (by omega) es _ t hr (by simp at hl; omega)
                  have hg := M.gain_pos e
                  rw [hccons, hgcons]; nlinarith
            -- trace
            have htrace : ∀ k ≤ N, ∀ s, ∃ t, M.IsSplitWalkEdges A u s t (M.traceEdges u pred k s) ∧
                (M.traceEdges u pred k s).length ≤ k ∧
                Y k s = M2VPI.Walk.cost M (M.traceEdges u pred k s) +
                  M2VPI.Walk.gain M (M.traceEdges u pred k s) * Y 0 t := by
              intro k; induction k with
              | zero => intro _ s; refine ⟨s, (hvnil _ _).2 rfl, by simp [M2VPI.traceEdges], ?_⟩
                        simp [M2VPI.traceEdges, hcnil, hgnil]
              | succ k ih =>
                intro hk s
                obtain ⟨-, -, h3, h4⟩ := hYupd k (by omega) s
                cases hp : pred (k+1) s with
                | none =>
                  obtain ⟨t, ht1, ht2, ht3⟩ := ih (by omega) s
                  refine ⟨t, ?_, ?_, ?_⟩
                  · simpa [M2VPI.traceEdges, hp] using ht1
                  · simp [M2VPI.traceEdges, hp]; omega
                  · simp only [M2VPI.traceEdges, hp]; rw [h3 hp]; exact ht3
                | some e =>
                  obtain ⟨hA, hs, heq, -⟩ := h4 e hp
                  obtain ⟨t, ht1, ht2, ht3⟩ := ih (by omega) (M.splitHead u e)
                  refine ⟨t, ?_, ?_, ?_⟩
                  · simp only [M2VPI.traceEdges, hp]; exact (hvcons _ _ _ _).2 ⟨hA, hs, ht1⟩
                  · simp [M2VPI.traceEdges, hp]; omega
                  · simp only [M2VPI.traceEdges, hp]; rw [heq, ht3, hccons, hgcons]; ring
            -- linearity
            have hOlin : ∀ (a b : ℝ) (x x' : Fin m → ℝ) v, M.outgoingMass A (fun e => a * x e + b * x' e) v =
                a * M.outgoingMass A x v + b * M.outgoingMass A x' v := by
              intro a b x x' v
              simp only [M2VPI.outgoingMass, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun e _ => ?_
              split_ifs <;> ring
            have hIlin : ∀ (a b : ℝ) (x x' : Fin m → ℝ) v, M.incomingGainMass A (fun e => a * x e + b * x' e) v =
                a * M.incomingGainMass A x v + b * M.incomingGainMass A x' v := by
              intro a b x x' v
              simp only [M2VPI.incomingGainMass, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun e _ => ?_
              split_ifs <;> ring
            have hFlin : ∀ (a b : ℝ) (x x' : Fin m → ℝ), M.flowCost A (fun e => a * x e + b * x' e) =
                a * M.flowCost A x + b * M.flowCost A x' := by
              intro a b x x'
              simp only [M2VPI.flowCost, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun e _ => ?_
              split_ifs <;> ring
            have hOind : ∀ a v, M.outgoingMass A (fun e => if a = e then 1 else 0) v =
                if A a ∧ M.tail a = v then 1 else 0 := by
              intro a v
              simp only [M2VPI.outgoingMass]
              rw [Finset.sum_eq_single a]
              · simp
              · intro b _ hb; simp [Ne.symm hb]
              · simp
            have hIind : ∀ a v, M.incomingGainMass A (fun e => if a = e then 1 else 0) v =
                if A a ∧ M.head a = v then M.gain a else 0 := by
              intro a v
              simp only [M2VPI.incomingGainMass]
              rw [Finset.sum_eq_single a]
              · simp
              · intro b _ hb; simp [Ne.symm hb]
              · simp
            have hFind : ∀ a, M.flowCost A (fun e => if a = e then 1 else 0) = if A a then M.cost a else 0 := by
              intro a
              simp only [M2VPI.flowCost]
              rw [Finset.sum_eq_single a]
              · simp
              · intro b _ hb; simp [Ne.symm hb]
              · simp
            have hpfnil : M.pathUnitFlow [] = fun _ => 0 := by funext e; rfl
            have hpfcons : ∀ a es, M.pathUnitFlow (a :: es) =
                fun e => 1 * (if a = e then 1 else 0) + M.gain a * M.pathUnitFlow es e := by
              intro a es; funext e; simp [M2VPI.pathUnitFlow]
            have hpfnn : ∀ l e, 0 ≤ M.pathUnitFlow l e := by
              intro l; induction l with
              | nil => intro e; rw [hpfnil]
              | cons a es ih =>
                intro e; rw [hpfcons]
                have := M.gain_pos a
                have := ih e
                dsimp only; split_ifs <;> positivity
            have hflow : ∀ l s t, M.IsSplitWalkEdges A u s t l →
                M.flowCost A (M.pathUnitFlow l) = M2VPI.Walk.cost M l ∧
                M.incomingGainMass A (M.pathUnitFlow l) u =
                  (if t = none then M2VPI.Walk.gain M l else 0) - (if s = none then 1 else 0) ∧
                M.outgoingMass A (M.pathUnitFlow l) u =
                  (if s = some u then 1 else 0) - (if t = some u then M2VPI.Walk.gain M l else 0) ∧
                ∀ v, v ≠ u → M.netFlow A (M.pathUnitFlow l) v =
                  (if s = some v then 1 else 0) - (if t = some v then M2VPI.Walk.gain M l else 0) := by
              intro l; induction l with
              | nil =>
                intro s t h; rw [hvnil] at h; subst h
                have h0' : (M.pathUnitFlow [] : Fin m → ℝ) = fun e => 0 * (0:ℝ) + 0 * (0:ℝ) := by
                  rw [hpfnil]; funext e; ring
                refine ⟨?_, ?_, ?_, ?_⟩
                · rw [h0', hFlin, hcnil]; ring
                · rw [h0', hIlin, hgnil]; split_ifs <;> ring
                · rw [h0', hOlin, hgnil]; split_ifs <;> ring
                · intro v hv; simp only [M2VPI.netFlow]; rw [h0', hOlin, hIlin, hgnil]; split_ifs <;> ring
              | cons a es ih =>
                intro s t h
                obtain ⟨hA, hs, hr⟩ := (hvcons _ _ _ _).1 h
                obtain ⟨i1, i2, i3, i4⟩ := ih _ _ hr
                rw [hsT] at hs; subst hs
                have hsn : (some (M.tail a) : M2VPI.SplitNode n) ≠ none := by simp
                refine ⟨?_, ?_, ?_, ?_⟩
                · rw [hpfcons, hFlin, hFind, i1, hccons]; simp [hA]
                · rw [hpfcons, hIlin, hIind, i2, hgcons]
                  by_cases hh : M.head a = u
                  · have := (hsHnone a).2 hh
                    obtain ⟨rfl, rfl⟩ := hnone_walk es t (this ▸ hr)
                    simp [hA, hh, this, hgnil]
                  · have := mt (hsHnone a).1 hh; simp [hA, hh, this]
                · rw [hpfcons, hOlin, hOind, i3]
                  have := hsHne a
                  have h5 : t ≠ some u := hfin_ne (a :: es) _ t (by simp) h
                  simp [hA, this, h5]
                · intro v hv
                  have i4' := i4 v hv
                  simp only [M2VPI.netFlow] at i4' ⊢
                  rw [hpfcons, hOlin, hIlin, hOind, hIind, hgcons]
                  have hq := hsHsome a v hv
                  by_cases hh : M.head a = v
                  · have := hq.2 hh; rw [this] at i4'; simp only [if_true] at i4'
                    simp [hA, hh] at i4' ⊢
                    split_ifs at i4' ⊢ <;> linear_combination (M.gain a) * i4'
                  · have h6 : M.splitHead u a ≠ some v := fun h' => hh (hq.1 h')
                    simp only [h6, if_false] at i4'
                    simp [hA, hh] at i4' ⊢
                    split_ifs at i4' ⊢ <;> linear_combination (M.gain a) * i4'
            have hexch : ∀ (f : Fin n → ℝ) (x : Fin m → ℝ), ∑ v, f v * M.outgoingMass A x v =
                ∑ e, if A e then f (M.tail e) * x e else 0 := by
              intro f x
              simp only [M2VPI.outgoingMass, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun e _ => ?_
              by_cases hA : A e <;> simp [hA]
            have hexch2 : ∀ (f : Fin n → ℝ) (x : Fin m → ℝ), ∑ v, f v * M.incomingGainMass A x v =
                ∑ e, if A e then f (M.head e) * (M.gain e * x e) else 0 := by
              intro f x
              simp only [M2VPI.incomingGainMass, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun e _ => ?_
              by_cases hA : A e <;> simp [hA]
            have hweak : ∀ z : Fin n → ℝ, M.DualFeasible A u δ' z → ∀ x, M.InD A u x →
                z u - δ' ≤ M.flowCost A x - δ' * M.denominator A u x := by
              intro z hz x hx
              obtain ⟨hx0, hxu, hxv⟩ := hx
              have key : (∑ e, if A e then (z (M.tail e) - M.gain e *
                  (if M.head e = u then δ' else z (M.head e))) * x e else 0) ≤ M.flowCost A x := by
                unfold M2VPI.flowCost
                refine Finset.sum_le_sum fun e _ => ?_
                by_cases hA : A e
                · have h1 := hz e hA
                  simp only [hA, if_true]
                  apply mul_le_mul_of_nonneg_right _ (hx0 e)
                  split_ifs at h1 ⊢ <;> linarith
                · simp [hA]
              have hsplit : (∑ e, if A e then (z (M.tail e) - M.gain e *
                  (if M.head e = u then δ' else z (M.head e))) * x e else 0) =
                  (∑ v, z v * M.outgoingMass A x v) - (∑ v, z v * M.incomingGainMass A x v) +
                    (z u - δ') * M.incomingGainMass A x u := by
                rw [hexch, hexch2]
                unfold M2VPI.incomingGainMass
                rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun e _ => ?_
                by_cases hA : A e <;> by_cases hh : M.head e = u <;> simp [hA, hh] <;> ring
              have hnet : (∑ v, z v * M.outgoingMass A x v) - (∑ v, z v * M.incomingGainMass A x v) =
                  z u * (1 - M.incomingGainMass A x u) := by
                rw [← Finset.sum_sub_distrib]
                rw [Finset.sum_eq_single u]
                · rw [hxu]; ring
                · intro v _ hv; have := hxv v hv; unfold M2VPI.netFlow at this
                  rw [← mul_sub, this, mul_zero]
                · simp
              unfold M2VPI.denominator
              nlinarith
            have hD : ∃ x0, M.InD A u x0 := by
              by_contra hne
              push_neg at hne
              have : M.paramF A u δ = ⊤ := by
                unfold M2VPI.paramF
                rw [sInf_eq_top]
                rintro z ⟨x, hx, -⟩; exact absurd hx (hne x)
              rw [hy.2] at this; exact EReal.coe_ne_top _ this
            have hinnn : ∀ x, M.InD A u x → 0 ≤ M.incomingGainMass A x u := by
              intro x hx
              exact Finset.sum_nonneg fun e _ => by
                split_ifs
                · exact mul_nonneg (M.gain_pos e).le (hx.1 e)
                · exact le_refl 0
            have hparam_y : M.paramF A u δ' ≤ ((y u - δ' : ℝ) : EReal) := by
              by_contra hlt; push_neg at hlt
              obtain ⟨r, hr1, hr2⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
              have hr1' : y u - δ' < r := by exact_mod_cast hr1
              have h1 : M.paramF A u δ < ((r - (δ - δ') : ℝ) : EReal) := by
                rw [hy.2]; exact_mod_cast (by linarith : y u - δ < r - (δ - δ'))
              unfold M2VPI.paramF at h1
              obtain ⟨a, ⟨x, hx, rfl⟩, ha⟩ := sInf_lt_iff.1 h1
              have ha' : M.flowCost A x - δ * M.denominator A u x < r - (δ - δ') := by exact_mod_cast ha
              have hin := hinnn x hx
              have h2 : M.paramF A u δ' ≤ ((M.flowCost A x - δ' * M.denominator A u x : ℝ) : EReal) :=
                sInf_le ⟨x, hx, rfl⟩
              have h3 : M.flowCost A x - δ' * M.denominator A u x < r := by
                unfold M2VPI.denominator at ha' ⊢
                nlinarith [mul_nonneg (sub_nonneg.2 hδ.le) hin]
              exact absurd hr2 (not_lt.2 (h2.trans (by exact_mod_cast h3.le)))
            have hZ : ∀ s, ys N s = (Y N s : EReal) := hY N le_rfl
            have hin : ∀ s, input s = ((Y 0 s : ℝ) : EReal) := fun s => by
              rw [← h0]; exact hY 0 (Nat.zero_le _) s
            have hLδ : ∀ e, A e → (fun s : M2VPI.SplitNode n => s.elim δ y) (some (M.tail e)) ≤
                M.cost e + M.gain e * (fun s : M2VPI.SplitNode n => s.elim δ y) (M.splitHead u e) := by
              intro e hA
              have h1 := hy.1 e hA
              show y (M.tail e) ≤ M.cost e + M.gain e * (M.splitHead u e).elim δ y
              rw [hsH]
              split_ifs at h1 ⊢ <;> simp only [Option.elim] <;> linarith
            refine ⟨fun v => Y N (some v), fun v => by rw [hout]; exact hZ (some v),
              by rw [hout, hZ, hYnone N le_rfl], ?_, ?_⟩
            rotate_left
            · intro hfeas
              have hZf : ∀ e, A e → Y N (some (M.tail e)) ≤ M.cost e + M.gain e * Y N (M.splitHead u e) := by
                intro e hA
                have h1 := hfeas e hA
                rw [hsH]
                split_ifs at h1 ⊢ with hh
                · rw [hYnone N le_rfl]; linarith
                · linarith
              have hcontra : ∀ w C a, M.IsSplitWalkEdges A u (some w) (some w) C → Y N (some w) ≤ a →
                  a ≤ y w → M2VPI.Walk.cost M C + M2VPI.Walk.gain M C * a < a → False := by
                intro w C a hC ha1 ha2 hlt
                have h1 := htele (fun s : M2VPI.SplitNode n => s.elim δ y) hLδ C _ _ hC
                have h2 := htele _ hZf C _ _ hC
                simp only [Option.elim] at h1
                have hg := hgpos C
                by_cases hg1 : M2VPI.Walk.gain M C ≤ 1
                · nlinarith [mul_nonneg (sub_nonneg.2 hg1) (sub_nonneg.2 ha2)]
                · push_neg at hg1
                  nlinarith [mul_nonneg (sub_nonneg.2 hg1.le) (sub_nonneg.2 ha1)]
              have hJ : ∀ k ≤ N, ∀ v,
                  (M2VPI.SplitWalk.verticesFrom M u v (M.traceEdges u pred k v)).Nodup ∧
                  ∀ w ∈ M2VPI.SplitWalk.verticesFrom M u v (M.traceEdges u pred k v), ∃ j ≤ k, ∃ pre,
                    M.IsSplitWalkEdges A u v w pre ∧
                    Y k v = M2VPI.Walk.cost M pre + M2VPI.Walk.gain M pre * Y j w := by
                intro k; induction k with
                | zero =>
                  intro _ v
                  simp only [M2VPI.traceEdges, M2VPI.SplitWalk.verticesFrom]
                  refine ⟨List.nodup_singleton _, ?_⟩
                  intro w hw; simp at hw; subst hw
                  exact ⟨0, le_rfl, [], (hvnil _ _).2 rfl, by rw [hcnil, hgnil]; ring⟩
                | succ k ih =>
                  intro hk v
                  obtain ⟨-, -, h3, h4⟩ := hYupd k (by omega) v
                  cases hp : pred (k+1) v with
                  | none =>
                    simp only [M2VPI.traceEdges, hp]
                    obtain ⟨n1, n2⟩ := ih (by omega) v
                    refine ⟨n1, fun w hw => ?_⟩
                    obtain ⟨j, hj, pre, hpre, heq⟩ := n2 w hw
                    exact ⟨j, by omega, pre, hpre, by rw [h3 hp]; exact heq⟩
                  | some e =>
                    obtain ⟨hA, hs, heq, hlt⟩ := h4 e hp
                    rw [hsT] at hs; subst hs
                    simp only [M2VPI.traceEdges, hp, M2VPI.SplitWalk.verticesFrom]
                    obtain ⟨n1, n2⟩ := ih (by omega) (M.splitHead u e)
                    refine ⟨List.nodup_cons.2 ⟨fun hv => ?_, n1⟩, fun w hw => ?_⟩
                    · obtain ⟨j, hj, pre, hpre, heq2⟩ := n2 _ hv
                      have hm1 := hmono (some (M.tail e)) j k hj (by omega)
                      have hm2 := hmono (some (M.tail e)) j N (by omega) le_rfl
                      have hm3 := hmono (some (M.tail e)) 0 j (by omega) (by omega)
                      rw [hY0s] at hm3
                      have hmul : M.gain e * Y k (M.splitHead u e) = M.gain e * M2VPI.Walk.cost M pre +
                          M.gain e * M2VPI.Walk.gain M pre * Y j (some (M.tail e)) := by rw [heq2]; ring
                      exact hcontra (M.tail e) (e :: pre) (Y j (some (M.tail e)))
                        ((hvcons _ _ _ _).2 ⟨hA, hsT e, hpre⟩) hm2 hm3
                        (by rw [hccons, hgcons]; linarith)
                    · rcases List.mem_cons.1 hw with rfl | hw
                      · exact ⟨k+1, le_rfl, [], (hvnil _ _).2 rfl, by rw [hcnil, hgnil]; ring⟩
                      · obtain ⟨j, hj, pre, hpre, heq2⟩ := n2 w hw
                        exact ⟨j, by omega, e :: pre, (hvcons _ _ _ _).2 ⟨hA, hsT e, hpre⟩,
                          by rw [heq, heq2, hccons, hgcons]; ring⟩
              obtain ⟨t, ht1, ht2, ht3⟩ := htrace N le_rfl (some u)
              have hPv : M.IsSplitWalkEdges A u (some u) P.finish (M.traceEdges u pred N (some u)) := by
                have := P.valid; rw [hPs, hPe] at this; exact this
              have hPfin : P.finish = t := huniq _ _ _ _ hPv ht1
              refine ⟨⟨hfeas, le_antisymm ?_ ?_⟩, ?_, ?_⟩
              · -- upper bound
                cases t with
                | none =>
                  obtain ⟨f1, f2, f3, f4⟩ := hflow _ _ _ ht1
                  have hInD : M.InD A u (M.pathUnitFlow (M.traceEdges u pred N (some u))) := by
                    refine ⟨hpfnn _, by rw [f3]; simp, fun v hv => ?_⟩
                    rw [f4 v hv]; simp [Ne.symm hv]
                  have hle : M.paramF A u δ' ≤ ((M.flowCost A (M.pathUnitFlow (M.traceEdges u pred N (some u))) - δ' * M.denominator A u (M.pathUnitFlow (M.traceEdges u pred N (some u))) : ℝ) : EReal) :=
                    sInf_le ⟨_, hInD, rfl⟩
                  refine hle.trans ?_
                  unfold M2VPI.denominator
                  rw [f1, f2]
                  simp only [if_true, reduceCtorEq, if_false, sub_zero]
                  rw [ht3, hY0n]
                  apply le_of_eq; congr 1; ring
                | some w =>
                  have h1 := htele (fun s : M2VPI.SplitNode n => s.elim δ y) hLδ _ _ _ ht1
                  simp only [Option.elim] at h1
                  rw [hY0s] at ht3
                  refine hparam_y.trans ?_
                  exact_mod_cast (by linarith : y u - δ' ≤ Y N (some u) - δ')
              · exact le_sInf (by rintro _ ⟨x, hx, rfl⟩; exact_mod_cast hweak _ hfeas x hx)
              · unfold M2VPI.SplitWalk.IsPath M2VPI.SplitWalk.vertices
                rw [hPs, hPe]; exact (hJ N le_rfl (some u)).1
              · intro Q hQs hQf
                have hQv : M.IsSplitWalkEdges A u (some u) t Q.edges := by
                  have := Q.valid; rw [hQs, hPs, hQf, hPfin] at this; exact this
                unfold M2VPI.SplitWalk.yCost M2VPI.SplitWalk.walkCost M2VPI.SplitWalk.walkGain
                rw [hQf, hPfin, hin, hPe]
                have h1 := htele (Y N) hZf Q.edges _ _ hQv
                have h2 := hmono t 0 N (Nat.zero_le _) le_rfl
                have h3 := hgpos Q.edges
                have hle : M2VPI.Walk.cost M (M.traceEdges u pred N (some u)) +
                    M2VPI.Walk.gain M (M.traceEdges u pred N (some u)) * Y 0 t ≤
                    M2VPI.Walk.cost M Q.edges + M2VPI.Walk.gain M Q.edges * Y 0 t := by
                  rw [← ht3]; nlinarith
                exact_mod_cast hle
            · intro hnf
              have hmem : ∀ l s t w, M.IsSplitWalkEdges A u s t l →
                  w ∈ M2VPI.SplitWalk.verticesFrom M u s l →
                  ∃ pre suf, l = pre ++ suf ∧ M.IsSplitWalkEdges A u s w pre ∧ M.IsSplitWalkEdges A u w t suf := by
                intro l; induction l with
                | nil =>
                  intro s t w h hw
                  simp only [M2VPI.SplitWalk.verticesFrom, List.mem_singleton] at hw; subst hw
                  exact ⟨[], [], rfl, (hvnil _ _).2 rfl, h⟩
                | cons e es ih =>
                  intro s t w h hw
                  simp only [M2VPI.SplitWalk.verticesFrom, List.mem_cons] at hw
                  obtain ⟨hA, hs, hr⟩ := (hvcons _ _ _ _).1 h
                  rcases hw with rfl | hw
                  · exact ⟨[], e :: es, rfl, (hvnil _ _).2 rfl, h⟩
                  · obtain ⟨pre, suf, h1, h2, h3⟩ := ih _ _ _ hr hw
                    exact ⟨e :: pre, suf, by rw [h1]; rfl, (hvcons _ _ _ _).2 ⟨hA, hs, h2⟩, h3⟩
              have hdec : ∀ l s t, M.IsSplitWalkEdges A u s t l →
                  ¬ (M2VPI.SplitWalk.verticesFrom M u s l).Nodup →
                  ∃ l1 C l2 w, l = l1 ++ C ++ l2 ∧ C ≠ [] ∧ M.IsSplitWalkEdges A u s w l1 ∧
                    M.IsSplitWalkEdges A u w w C ∧ M.IsSplitWalkEdges A u w t l2 := by
                intro l; induction l with
                | nil => intro s t _ hnd; exact absurd (List.nodup_singleton s) hnd
                | cons e es ih =>
                  intro s t h hnd
                  obtain ⟨hA, hs, hr⟩ := (hvcons _ _ _ _).1 h
                  simp only [M2VPI.SplitWalk.verticesFrom, List.nodup_cons, not_and_or, not_not] at hnd
                  rcases hnd with hin' | hnd
                  · obtain ⟨pre, suf, h1, h2, h3⟩ := hmem _ _ _ _ hr hin'
                    exact ⟨[], e :: pre, suf, s, by rw [h1]; rfl, by simp, (hvnil _ _).2 rfl,
                      (hvcons _ _ _ _).2 ⟨hA, hs, h2⟩, h3⟩
                  · obtain ⟨l1, C, l2, w, h1, h2, h3, h4, h5⟩ := ih _ _ hr hnd
                    exact ⟨e :: l1, C, l2, w, by rw [h1]; rfl, h2, (hvcons _ _ _ _).2 ⟨hA, hs, h3⟩, h4, h5⟩
              have hvlen : ∀ l s, (M2VPI.SplitWalk.verticesFrom M u s l).length = l.length + 1 := by
                intro l; induction l with
                | nil => intro s; rfl
                | cons e es ih => intro s; simp [M2VPI.SplitWalk.verticesFrom, ih]
              have hNlin : ∀ (a b : ℝ) (x x' : Fin m → ℝ) v, M.netFlow A (fun e => a * x e + b * x' e) v =
                  a * M.netFlow A x v + b * M.netFlow A x' v := by
                intro a b x x' v; unfold M2VPI.netFlow; rw [hOlin, hIlin]; ring
              have : ∃ e, A e ∧ M.cost e + M.gain e * Y N (M.splitHead u e) < Y N (some (M.tail e)) := by
                by_contra hc; push_neg at hc
                apply hnf
                intro e hA
                have h1 := hc e hA
                rw [hsH] at h1
                split_ifs at h1 ⊢ with hh
                · rw [hYnone N le_rfl] at h1; linarith
                · linarith
              obtain ⟨e, hA, hviol⟩ := this
              obtain ⟨t, ht1, ht2, ht3⟩ := htrace N le_rfl (M.splitHead u e)
              have hWv : M.IsSplitWalkEdges A u (some (M.tail e)) t
                  (e :: M.traceEdges u pred N (M.splitHead u e)) := (hvcons _ _ _ _).2 ⟨hA, hsT e, ht1⟩
              have hVW : M2VPI.Walk.cost M (e :: M.traceEdges u pred N (M.splitHead u e)) +
                  M2VPI.Walk.gain M (e :: M.traceEdges u pred N (M.splitHead u e)) * Y 0 t <
                  Y N (some (M.tail e)) := by
                calc _ = M.cost e + M.gain e * Y N (M.splitHead u e) := by
                          rw [ht3, hccons, hgcons]; ring
                  _ < _ := hviol
              have hnd : ¬ (M2VPI.SplitWalk.verticesFrom M u (some (M.tail e))
                  (e :: M.traceEdges u pred N (M.splitHead u e))).Nodup := by
                intro hnd
                have h1 := hnd.length_le_card
                rw [hvlen] at h1
                simp only [List.length_cons] at h1
                have h2 := hlow N le_rfl _ _ _ hWv (by simp; omega)
                linarith
              obtain ⟨l1, C, l2, w, hsplit, hCne, hl1, hC, hl2⟩ := hdec _ _ _ hWv hnd
              have hlenW : (l1 ++ C ++ l2).length ≤ N + 1 := by rw [← hsplit]; simp; omega
              have hClen : 0 < C.length := List.length_pos_iff.2 hCne
              have h12 : Y N (some (M.tail e)) ≤ M2VPI.Walk.cost M (l1 ++ l2) +
                  M2VPI.Walk.gain M (l1 ++ l2) * Y 0 t :=
                hlow N le_rfl _ _ _ (happ _ _ _ _ _ hl1 hl2) (by simp at hlenW ⊢; omega)
              rw [hsplit, List.append_assoc, hcapp, hgapp, hcapp, hgapp] at hVW
              rw [hcapp, hgapp] at h12
              obtain ⟨w', rfl⟩ : ∃ w', w = some w' := by
                cases w with
                | none => exact absurd (hnone_walk C none hC).1 hCne
                | some w' => exact ⟨w', rfl⟩
              set R := M2VPI.Walk.cost M l2 + M2VPI.Walk.gain M l2 * Y 0 t with hR
              set g1 := M2VPI.Walk.gain M l1
              set gC := M2VPI.Walk.gain M C with hgCdef
              have hg1 : 0 < g1 := hgpos l1
              have hgC : 0 < gC := hgpos C
              have hVW' : M2VPI.Walk.cost M l1 + g1 * (M2VPI.Walk.cost M C + gC * R) <
                  Y N (some (M.tail e)) := by
                have : M2VPI.Walk.cost M l1 + g1 * (M2VPI.Walk.cost M C + gC * R) =
                    M2VPI.Walk.cost M l1 + g1 * (M2VPI.Walk.cost M C + gC * M2VPI.Walk.cost M l2) +
                    g1 * (gC * M2VPI.Walk.gain M l2) * Y 0 t := by rw [hR]; ring
                linarith
              have h12' : Y N (some (M.tail e)) ≤ M2VPI.Walk.cost M l1 + g1 * R := by
                have : M2VPI.Walk.cost M l1 + g1 * R = M2VPI.Walk.cost M l1 + g1 * M2VPI.Walk.cost M l2 +
                    g1 * M2VPI.Walk.gain M l2 * Y 0 t := by rw [hR]; ring
                linarith
              have hcyc : M2VPI.Walk.cost M C + gC * R < R := by
                have : g1 * (M2VPI.Walk.cost M C + gC * R) < g1 * R := by linarith
                exact lt_of_mul_lt_mul_left this hg1.le
              have hy1 := htele (fun s : M2VPI.SplitNode n => s.elim δ y) hLδ _ _ _ hl1
              have hy2 := htele (fun s : M2VPI.SplitNode n => s.elim δ y) hLδ _ _ _ hC
              simp only [Option.elim] at hy1 hy2
              have hYs := hmono (some (M.tail e)) 0 N (Nat.zero_le _) le_rfl
              rw [hY0s] at hYs
              have hgC1 : 1 ≤ gC := by
                by_contra hlt; push_neg at hlt
                have hyR : y w' < R := by
                  by_contra hle; push_neg at hle
                  have := mul_le_mul_of_nonneg_left hle (sub_nonneg.2 hlt.le)
                  nlinarith
                have hV : y w' < M2VPI.Walk.cost M C + gC * R := by
                  nlinarith [mul_lt_mul_of_pos_left hyR hgC]
                have := mul_lt_mul_of_pos_left hV hg1
                linarith
              cases t with
              | some t' =>
                exfalso
                have hy3 := htele (fun s : M2VPI.SplitNode n => s.elim δ y) hLδ _ _ _ hl2
                simp only [Option.elim] at hy3
                rw [hY0s] at hR
                have hRy : y w' ≤ R := by rw [hR]; exact hy3
                have := mul_le_mul_of_nonpos_left hRy (by linarith : 1 - gC ≤ 0)
                nlinarith
              | none =>
              rw [hY0n] at hR
              have hw'u : w' ≠ u := by
                intro h; exact hfin_ne C _ _ hCne hC (by rw [h])
              obtain ⟨fC1, fC2, fC3, fC4⟩ := hflow C _ _ hC
              obtain ⟨fL1, fL2, fL3, fL4⟩ := hflow l2 _ _ hl2
              obtain ⟨x0, hx0⟩ := hD
              set slope := M2VPI.Walk.cost M C + gC * R - R with hslope
              have hslope_neg : slope < 0 := by rw [hslope]; linarith
              set obj0 := M.flowCost A x0 - δ' * M.denominator A u x0 with hobj0
              have hτ : ∀ τ : ℝ, 0 ≤ τ →
                  M.InD A u (fun e => 1 * x0 e + τ * (1 * M.pathUnitFlow C e + (gC - 1) * M.pathUnitFlow l2 e)) ∧
                  M.flowCost A (fun e => 1 * x0 e + τ * (1 * M.pathUnitFlow C e + (gC - 1) * M.pathUnitFlow l2 e)) -
                    δ' * M.denominator A u (fun e => 1 * x0 e + τ * (1 * M.pathUnitFlow C e +
                      (gC - 1) * M.pathUnitFlow l2 e)) = obj0 + τ * slope := by
                intro τ hτ0
                refine ⟨⟨fun f => ?_, ?_, fun v hv => ?_⟩, ?_⟩
                · have := hx0.1 f
                  exact add_nonneg (by linarith) (mul_nonneg hτ0 (add_nonneg (by linarith [hpfnn C f])
                    (mul_nonneg (by linarith) (hpfnn l2 f))))
                · rw [hOlin, hOlin, hx0.2.1, fC3, fL3]; simp [hw'u]
                · rw [hNlin, hNlin, hx0.2.2 v hv, fC4 v hv, fL4 v hv, ← hgCdef]
                  simp only [reduceCtorEq, if_false]
                  split_ifs <;> ring
                · unfold M2VPI.denominator
                  rw [hFlin, hFlin, hIlin, hIlin, fC1, fC2, fL1, fL2, hslope, hR, hobj0]
                  simp only [reduceCtorEq, if_false, if_true, sub_zero]
                  unfold M2VPI.denominator at *
                  ring
              unfold M2VPI.paramF
              rw [sInf_eq_bot]
              intro b hb
              obtain ⟨r, -, hr⟩ := EReal.lt_iff_exists_real_btwn.1 hb
              set τ := (|obj0 - r| + 1) / (-slope) with hτdef
              have hτ0 : 0 ≤ τ := div_nonneg (by positivity) (by linarith)
              obtain ⟨hIn, hval⟩ := hτ τ hτ0
              refine ⟨_, ⟨_, hIn, rfl⟩, lt_trans ?_ hr⟩
              rw [hval]
              have : τ * slope = -(|obj0 - r| + 1) := by
                have hs0 := hslope_neg.ne
                rw [hτdef]; field_simp
              have := le_abs_self (obj0 - r)
              exact_mod_cast (by linarith : obj0 + τ * slope < r)

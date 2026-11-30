-- Prove2me | solution 1 for TokenQueue.ProductForm.Supplement.theorem_6
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:35:36.10517+00:00
-- url     : https://prove2.me/submissions/95a529ad-31dd-47c1-a7c9-8422bf141710

import Mathlib
import Definitions.hex_3f.hex_98.Def_KellyStochasticNetworks_Balance
import Definitions.hex_f4.hex_19.Def_TokenQueue_ProductForm_Model
import Definitions.hex_7f.hex_c0.Def_TokenQueue_ProductForm_Supplement_CustomerChain

open TokenQueue
open TokenQueue.ProductForm
open TokenQueue.ProductForm.Supplement

open Finset
set_option maxHeartbeats 0

/-- **Theorem 6**, p. 11 (corrected: `η` constant on `{n : n ≥ |𝒯_c| + 1}`, the numbers of
customers present while a type-`c` customer waits, and the series (22) assumed convergent). For complex `s` with `Re s > 0`, the LST `E[e^{−sW_c}]` of the time-till-token of a
type-`c` customer arriving to the stationary system `Q` is the series (22). -/
theorem solution {C T : Type} [Fintype C] [DecidableEq C] [Fintype T] [DecidableEq T]
    (P : Params C T) (hS : P.Standing) (h1 : Condition1 P) (h2 : Condition2 P) (hk : KPos P)
    (hstab : Summable (weight P)) (Q : CState C T → ℝ) (hQ : IsStationaryLaw P Q)
    (c : C) (hη : ∀ j, (P.tok c).card + 1 ≤ j → P.eta j = P.eta ((P.tok c).card + 1))
    (s : ℂ) (hs : 0 < s.re)
    (hsum : Summable (fun x : State T => (commonFactor P x.1 : ℂ) *
        ∏ j : Fin x.1.length,
          ((alpha P ((toks x.1).take (j + 1)) : ℂ) *
            (1 - s * (if P.tok c ⊆ ((toks x.1).take (j + 1)).toFinset then 1 else 0) /
              (lamU P ((toks x.1).take (j + 1)).toFinset : ℂ))) ^ (x.1.get j).2)) :
    HasSum (fun x : State T => (commonFactor P x.1 : ℂ) *
        ∏ j : Fin x.1.length,
          ((alpha P ((toks x.1).take (j + 1)) : ℂ) *
            (1 - s * (if P.tok c ⊆ ((toks x.1).take (j + 1)).toFinset then 1 else 0) /
              (lamU P ((toks x.1).take (j + 1)).toFinset : ℂ))) ^ (x.1.get j).2)
      (lstW P Q c s) := by
        have G1a (S E : Type) [NormedAddCommGroup E] (K : Finset S) (h : S → List S → E) (a : S → E)
            (h1 : ∀ z' ∈ K, HasSum (h z') (a z')) (h2 : ∀ z', z' ∉ K → ∀ l, h z' l = 0)
            (Φ : List S → E) (h3 : Φ [] = 0) (h4 : ∀ z' l, Φ (z' :: l) = h z' l) :
            HasSum Φ (∑ z' ∈ K, a z') := by
          classical
          have hinj : ∀ z' : S, Function.Injective (List.cons z') := fun z' l l' h => by simpa using h
          have key : Φ = fun ℓ => ∑ z' ∈ K, Function.extend (List.cons z') (h z') 0 ℓ := by
            funext ℓ
            cases ℓ with
            | nil =>
              rw [h3]
              symm
              refine Finset.sum_eq_zero (fun z' _ => ?_)
              rw [Function.extend_apply']
              · rfl
              · rintro ⟨l, hl⟩
                exact absurd hl (by simp)
            | cons w l =>
              rw [h4]
              have hne : ∀ z', z' ≠ w → Function.extend (List.cons z') (h z') 0 (w :: l) = 0 := by
                intro z' hz
                rw [Function.extend_apply']
                · rfl
                · rintro ⟨l', hl⟩
                  exact hz (List.cons.inj hl).1
              have heq : Function.extend (List.cons w) (h w) 0 (w :: l) = h w l :=
                (hinj w).extend_apply _ _ _
              by_cases hw : w ∈ K
              · rw [Finset.sum_eq_single_of_mem w hw (fun z' _ hz => hne z' hz), heq]
              · rw [h2 w hw l]
                symm
                refine Finset.sum_eq_zero (fun z' hz' => hne z' ?_)
                rintro rfl
                exact hw hz'
          rw [key]
          refine hasSum_sum (fun z' hz' => ?_)
          exact (hasSum_extend_zero (hinj z')).2 (h1 z' hz')
        have G1 : ∀ (S : Type) (q : S → S → ℝ) (A : S → Bool) (s : ℂ) (g : S → ℂ) (I : S → Prop) (B : ℝ),
            0 < s.re → (∀ z z', 0 ≤ q z z') → (∀ z, I z → A z = true → g z = 1) → (∀ z, ‖g z‖ ≤ 1) →
            (∀ z, I z → A z = false → (Function.support (q z)).Finite) →
            (∀ z, I z → A z = false → ∑' z', q z z' ≤ B) →
            (∀ z, I z → A z = false → ∀ z', q z z' ≠ 0 → I z') →
            (∀ z, I z → A z = false →
              (s + ((∑' w, q z w : ℝ) : ℂ)) * g z = ∑' z', (q z z' : ℂ) * g z') →
            ∀ z, I z → hitLST q A s z = g z := by
          intro S q A s g I B hs hq hA hg hfin hB hI heq
          classical
          set B' : ℝ := max B 1 with hB'
          have hB'0 : 0 < B' := lt_of_lt_of_le one_pos (le_max_right _ _)
          set r : ℝ := B' / (s.re + B') with hr
          have hr0 : 0 ≤ r := by positivity
          have hr1 : r < 1 := by rw [hr, div_lt_one (by positivity)]; linarith
          have claim : ∀ n : ℕ, ∀ z, I z → ∃ b : ℂ, ∃ b' : ℝ,
              HasSum (fun l : List S => if l.length < n then pathWeight q A s z l else 0) b ∧
              HasSum (fun l : List S => if l.length < n then ‖pathWeight q A s z l‖ else 0) b' ∧
              b' ≤ 1 ∧ ‖g z - b‖ ≤ r ^ n := by
            intro n
            induction n with
            | zero =>
              intro z _
              refine ⟨0, 0, ?_, ?_, zero_le_one, ?_⟩
              · simp
              · simp
              · simpa using hg z
            | succ n ih =>
              intro z hz
              cases hAz : A z with
              | true =>
                have hp : ∀ l : List S, l ≠ [] → pathWeight q A s z l = 0 := by
                  intro l hl
                  cases l with
                  | nil => exact absurd rfl hl
                  | cons w l => simp [pathWeight, hAz]
                have hp0 : pathWeight q A s z [] = 1 := by simp [pathWeight, hAz]
                refine ⟨1, 1, ?_, ?_, le_refl _, ?_⟩
                · have := hasSum_single (f := fun l : List S => if l.length < n + 1 then pathWeight q A s z l else 0) []
                    (fun l hl => by simp [hp l hl])
                  simpa [hp0] using this
                · have := hasSum_single (f := fun l : List S => if l.length < n + 1 then ‖pathWeight q A s z l‖ else 0) []
                    (fun l hl => by simp [hp l hl])
                  simpa [hp0] using this
                · rw [hA z hz hAz]; simp; positivity
              | false =>
                set K : Finset S := (hfin z hz hAz).toFinset with hK
                have hKn : ∀ z', z' ∉ K → q z z' = 0 := by
                  intro z' h
                  by_contra hne
                  exact h (by simp [hK, hne])
                have hKI : ∀ z' ∈ K, I z' := by
                  intro z' h
                  exact hI z hz hAz z' (by simpa [hK] using h)
                set qt : ℝ := ∑' w, q z w with hqt
                have hqtK : qt = ∑ w ∈ K, q z w := tsum_eq_sum (fun w hw => hKn w hw)
                have hqt0 : 0 ≤ qt := tsum_nonneg (hq z)
                have hqtB : qt ≤ B' := le_trans (hB z hz hAz) (le_max_left _ _)
                have hden : s.re + qt ≤ ‖s + (qt : ℂ)‖ := by
                  have := Complex.re_le_norm (s + (qt : ℂ))
                  simpa using this
                have hdpos : 0 < s.re + qt := by linarith
                have hdn : s + (qt : ℂ) ≠ 0 := by
                  intro h0
                  rw [h0, norm_zero] at hden
                  linarith
                set k : S → ℂ := fun z' => ((q z z' : ℝ) : ℂ) / (s + (qt : ℂ)) with hk
                have hkn : ∀ z', z' ∉ K → k z' = 0 := by
                  intro z' h; simp [hk, hKn z' h]
                have hksum : ∑ w ∈ K, ‖k w‖ ≤ r := by
                  have h1 : ∀ w ∈ K, ‖k w‖ = q z w / ‖s + (qt : ℂ)‖ := by
                    intro w _
                    simp only [hk, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hq z w)]
                  rw [Finset.sum_congr rfl h1, ← Finset.sum_div, ← hqtK]
                  have h2 : qt / ‖s + (qt : ℂ)‖ ≤ qt / (s.re + qt) :=
                    div_le_div_of_nonneg_left hqt0 hdpos hden
                  refine le_trans h2 ?_
                  rw [hr, div_le_div_iff₀ hdpos (by positivity)]
                  nlinarith
                choose! b b' hb hb' hb1 hgb using ih
                have hp0 : pathWeight q A s z [] = 0 := by simp [pathWeight, hAz]
                have hpc : ∀ w l, pathWeight q A s z (w :: l) = k w * pathWeight q A s w l := by
                  intro w l
                  simp [pathWeight, hAz, hk, hqt]
                refine ⟨∑ w ∈ K, k w * b w, ∑ w ∈ K, ‖k w‖ * b' w, ?_, ?_, ?_, ?_⟩
                · refine G1a S ℂ K (fun w l => k w * (if l.length < n then pathWeight q A s w l else 0))
                    (fun w => k w * b w) (fun w hw => (hb w (hKI w hw)).mul_left _) ?_ _ ?_ ?_
                  · intro w hw l
                    simp [hkn w hw]
                  · simp [hp0]
                  · intro w l
                    simp [hpc]
                · refine G1a S ℝ K (fun w l => ‖k w‖ * (if l.length < n then ‖pathWeight q A s w l‖ else 0))
                    (fun w => ‖k w‖ * b' w) (fun w hw => (hb' w (hKI w hw)).mul_left _) ?_ _ ?_ ?_
                  · intro w hw l
                    simp [hkn w hw]
                  · simp [hp0]
                  · intro w l
                    simp [hpc]
                · calc ∑ w ∈ K, ‖k w‖ * b' w ≤ ∑ w ∈ K, ‖k w‖ * 1 :=
                        Finset.sum_le_sum (fun w hw =>
                          mul_le_mul_of_nonneg_left (hb1 w (hKI w hw)) (norm_nonneg _))
                    _ ≤ 1 := by simp only [mul_one]; linarith
                · have hgz : g z = ∑ w ∈ K, k w * g w := by
                    have h1 := heq z hz hAz
                    have h1' : ∑' z', ((q z z' : ℝ) : ℂ) * g z' = ∑ w ∈ K, (q z w : ℂ) * g w :=
                      tsum_eq_sum (s := K) (fun w hw => by simp [hKn w hw])
                    rw [h1'] at h1
                    have h2 : g z = (∑ w ∈ K, (q z w : ℂ) * g w) / (s + (qt : ℂ)) := by
                      rw [eq_div_iff hdn, ← h1]; ring
                    rw [h2, Finset.sum_div]
                    refine Finset.sum_congr rfl (fun w _ => ?_)
                    simp only [hk]; ring
                  rw [hgz, ← Finset.sum_sub_distrib]
                  calc ‖∑ w ∈ K, (k w * g w - k w * b w)‖
                      ≤ ∑ w ∈ K, ‖k w * g w - k w * b w‖ := norm_sum_le _ _
                    _ ≤ ∑ w ∈ K, ‖k w‖ * r ^ n := by
                        refine Finset.sum_le_sum (fun w hw => ?_)
                        rw [← mul_sub, norm_mul]
                        exact mul_le_mul_of_nonneg_left (hgb w (hKI w hw)) (norm_nonneg _)
                    _ = (∑ w ∈ K, ‖k w‖) * r ^ n := by rw [Finset.sum_mul]
                    _ ≤ r * r ^ n := mul_le_mul_of_nonneg_right hksum (by positivity)
                    _ = r ^ (n + 1) := by ring
          intro z hz
          choose b b' hb hb' hb1 hgb using fun n => claim n z hz
          have hsm : Summable (fun l : List S => ‖pathWeight q A s z l‖) := by
            refine summable_of_sum_le (c := 1) (fun l => norm_nonneg _) (fun u => ?_)
            have hlen : ∀ l ∈ u, l.length < u.sup List.length + 1 :=
              fun l hl => Nat.lt_succ_of_le (Finset.le_sup (f := List.length) hl)
            calc ∑ l ∈ u, ‖pathWeight q A s z l‖
                = ∑ l ∈ u, (if l.length < u.sup List.length + 1 then ‖pathWeight q A s z l‖ else 0) :=
                  Finset.sum_congr rfl (fun l hl => by rw [if_pos (hlen l hl)])
              _ ≤ b' (u.sup List.length + 1) :=
                  sum_le_hasSum u (fun l _ => by split_ifs <;> positivity) (hb' _)
              _ ≤ 1 := hb1 _
          have hT : Filter.Tendsto (fun n => ∑' l : List S, if l.length < n then pathWeight q A s z l else 0)
              Filter.atTop (nhds (∑' l : List S, pathWeight q A s z l)) := by
            refine tendsto_tsum_of_dominated_convergence (bound := fun l => ‖pathWeight q A s z l‖) hsm ?_ ?_
            · intro l
              refine tendsto_const_nhds.congr' ?_
              filter_upwards [Filter.eventually_gt_atTop l.length] with n hn
              rw [if_pos hn]
            · refine Filter.Eventually.of_forall (fun n l => ?_)
              split_ifs
              · exact le_refl _
              · simp
          have hT2 : Filter.Tendsto b Filter.atTop (nhds (∑' l : List S, pathWeight q A s z l)) := by
            refine hT.congr (fun n => (hb n).tsum_eq)
          have hT3 : Filter.Tendsto b Filter.atTop (nhds (g z)) := by
            rw [tendsto_iff_norm_sub_tendsto_zero]
            refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
              (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
            rw [norm_sub_rev]
            exact hgb n
          exact tendsto_nhds_unique hT2 hT3
        have C_happ : ∀ (a b : CState C T), heldToks (a ++ b) = heldToks a ++ heldToks b := by
          intro a b; simp [heldToks, List.filterMap_append]
        have C_pT1 (P : Params C T) : ∀ (t : T) (l : CState C T), t ∉ heldToks l →
            t ∉ heldToks (passToken P t l) → passToken P t l = l := by
          intro t l
          induction l with
          | nil => intro _ _; rfl
          | cons a l ih =>
            obtain ⟨g, o⟩ := a
            cases o with
            | none =>
              intro h1 h2
              by_cases hg : t ∈ P.tok g
              · exfalso; apply h2; simp [passToken, hg, heldToks]
              · simp only [passToken, hg, if_false] at h2 ⊢
                rw [ih (by simpa [heldToks] using h1) (by simpa [heldToks] using h2)]
            | some u =>
              intro h1 h2
              simp only [passToken] at h2 ⊢
              have h1' : t ≠ u ∧ t ∉ heldToks l := by simpa [heldToks] using h1
              have h2' : t ≠ u ∧ t ∉ heldToks (passToken P t l) := by simpa [heldToks] using h2
              rw [ih h1'.2 h2'.2]
        have C_papp (P : Params C T) : ∀ (t : T) (l : CState C T) (w : C × Option T), t ∉ heldToks l →
            passToken P t (l ++ [w]) = if t ∈ heldToks (passToken P t l) then passToken P t l ++ [w]
              else l ++ passToken P t [w] := by
          intro t l w
          induction l with
          | nil => intro _; simp [passToken, heldToks]
          | cons a l ih =>
            obtain ⟨g, o⟩ := a
            cases o with
            | none =>
              intro h1
              by_cases hg : t ∈ P.tok g
              · simp [passToken, hg, heldToks]
              · have ih' := ih (by simpa [heldToks] using h1)
                simp only [List.cons_append, passToken, hg, if_false, ih']
                have : heldToks ((g, none) :: passToken P t l) = heldToks (passToken P t l) := by
                  simp [heldToks]
                rw [this]; split_ifs <;> rfl
            | some u =>
              intro h1
              have h1' : t ≠ u ∧ t ∉ heldToks l := by simpa [heldToks] using h1
              have ih' := ih h1'.2
              have p1 : ∀ k : CState C T, passToken P t ((g, some u) :: k) = (g, some u) :: passToken P t k :=
                fun k => rfl
              have this : t ∈ heldToks (passToken P t ((g, some u) :: l)) ↔ t ∈ heldToks (passToken P t l) := by
                rw [p1]; simp [heldToks, h1'.1]
              by_cases hm : t ∈ heldToks (passToken P t l)
              · rw [if_pos (this.2 hm), List.cons_append, p1, ih', if_pos hm, p1]; rfl
              · rw [if_neg (fun h => hm (this.1 h)), List.cons_append, p1, ih', if_neg hm]; rfl
        have C_erase : ∀ (y : CState C T) (i : ℕ) (h : i < y.length) (t : T), (y[i]'h).2 = some t →
            (heldToks y).Nodup → t ∉ heldToks (y.eraseIdx i) := by
          intro y i h t ht hn
          have e1 : y = y.take i ++ (y[i]'h) :: y.drop (i+1) := by
            simp
          rw [List.eraseIdx_eq_take_drop_succ, C_happ]
          have e2 : heldToks y = heldToks (y.take i) ++ t :: heldToks (y.drop (i+1)) := by
            conv_lhs => rw [e1]
            rw [C_happ]
            congr 1
            rw [heldToks, List.filterMap_cons_some ht]; rfl
          rw [e2] at hn
          simp only [List.nodup_append, List.nodup_cons, List.mem_cons, List.mem_append] at hn ⊢
          rintro (h' | h')
          · exact hn.2.2 t h' t (Or.inl rfl) rfl
          · exact hn.2.1.1 h'
        have C_D (P : Params C T) (D : CState C T → (CState C T → Option T → ℂ) → ℂ)
          (hD : ∀ y f, D y f = ∑ i : Fin y.length, ((y.get i).2).elim 0 (fun t =>
            (P.s (heldToks (y.take (i.val+1))) : ℂ) * f (passToken P t (y.eraseIdx i.val))
              (if t ∈ held (passToken P t (y.eraseIdx i.val)) then none else some t))) : ∀ y f, D y f = ∑ i ∈ range y.length, ((y[i]?).bind Prod.snd).elim 0 (fun t =>
            (P.s (heldToks (y.take (i+1))) : ℂ) * f (passToken P t (y.eraseIdx i))
              (if t ∈ heldToks (passToken P t (y.eraseIdx i)) then none else some t)) := by
          intro y f
          rw [hD, Finset.sum_range]
          apply Finset.sum_congr rfl
          intro i _
          simp [held]
        have C_app (P : Params C T) (D : CState C T → (CState C T → Option T → ℂ) → ℂ)
          (hD : ∀ y f, D y f = ∑ i : Fin y.length, ((y.get i).2).elim 0 (fun t =>
            (P.s (heldToks (y.take (i.val+1))) : ℂ) * f (passToken P t (y.eraseIdx i.val))
              (if t ∈ held (passToken P t (y.eraseIdx i.val)) then none else some t))) : ∀ y w f, D (y ++ [w]) f =
            (∑ i ∈ range y.length, ((y[i]?).bind Prod.snd).elim 0 (fun t =>
              (P.s (heldToks (y.take (i+1))) : ℂ) * f (passToken P t (y.eraseIdx i ++ [w]))
              (if t ∈ heldToks (passToken P t (y.eraseIdx i ++ [w])) then none else some t))) +
            w.2.elim 0 (fun t => (P.s (heldToks (y ++ [w])) : ℂ) * f (passToken P t y)
              (if t ∈ heldToks (passToken P t y) then none else some t)) := by
          intro y w f
          rw [C_D P D hD]
          rw [List.length_append, List.length_singleton, Finset.sum_range_succ]
          congr 1
          · apply Finset.sum_congr rfl
            intro i hi
            have hi' : i < y.length := Finset.mem_range.1 hi
            rw [List.getElem?_append_left hi', List.eraseIdx_append_of_lt_length hi',
              List.take_append_of_le_length (by omega)]
          · rw [List.eraseIdx_append_of_length_le (le_refl _), List.take_of_length_le (by simp)]
            simp
        have M1a (P : Params C T) (D : CState C T → (CState C T → Option T → ℂ) → ℂ)
          (hD : ∀ y f, D y f = ∑ i : Fin y.length, ((y.get i).2).elim 0 (fun t =>
            (P.s (heldToks (y.take (i.val+1))) : ℂ) * f (passToken P t (y.eraseIdx i.val))
              (if t ∈ held (passToken P t (y.eraseIdx i.val)) then none else some t))) : ∀ y d t f, (heldToks (y ++ [(d, some t)])).Nodup →
            (∀ i (h : i < y.length), (y[i]'h).2 = none → P.tok (y[i]'h).1 ⊆ held (y.take i)) →
            D (y ++ [(d, some t)]) f = (P.s (heldToks y ++ [t]) : ℂ) * f y (some t) +
              D y (fun y0 r => f (y0 ++ [(d, some t)]) r) := by
          intro y d t f hn hin
          have e0 : heldToks (y ++ [(d, some t)]) = heldToks y ++ [t] := by
            rw [C_happ]; simp [heldToks]
          have hn' := hn
          rw [e0] at hn'
          have hny : (heldToks y).Nodup := (List.nodup_append.1 hn').1
          have hty : t ∉ heldToks y := by
            intro h; exact (List.nodup_append.1 hn').2.2 t h t (by simp) rfl
          have hp : passToken P t y = y := by
            have key : ∀ (k : CState C T), (∀ a ∈ k, a.2 = none → t ∉ P.tok a.1) → passToken P t k = k := by
              intro k
              induction k with
              | nil => intro _; rfl
              | cons a k ih =>
                intro h
                obtain ⟨g, o⟩ := a
                have ih' := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
                cases o with
                | none =>
                  have := h (g, none) (by simp) rfl
                  simp only [passToken]
                  rw [if_neg this, ih']
                | some u => simp only [passToken, ih']
            apply key
            intro a ha hnone htt
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
            have := hin i hi hnone htt
            rw [held, List.mem_toFinset, heldToks, List.mem_filterMap] at this
            obtain ⟨b, hb, hb2⟩ := this
            exact hty (List.mem_filterMap.2 ⟨b, List.mem_of_mem_take hb, hb2⟩)
          rw [C_app P D hD, add_comm]
          congr 1
          · simp only [Option.elim_some, hp, hty, if_false, e0]
          · rw [C_D P D hD]
            apply Finset.sum_congr rfl
            intro i hi
            have hi' : i < y.length := Finset.mem_range.1 hi
            rw [List.getElem?_eq_getElem hi']
            cases hu : (y[i]'hi').2 with
            | none => simp [hu]
            | some u =>
              have hue := C_erase y i hi' u hu hny
              have hut : u ≠ t := by
                rintro rfl
                exact hty (List.mem_filterMap.2 ⟨y[i]'hi', List.getElem_mem hi', hu⟩)
              simp only [Option.bind_some, hu, Option.elim_some]
              rw [C_papp P u _ _ hue]
              by_cases hm : u ∈ heldToks (passToken P u (y.eraseIdx i))
              · rw [if_pos hm, if_pos hm, if_pos (by rw [C_happ]; simp [hm])]
              · rw [if_neg hm, if_neg hm]
                have hq := C_pT1 P u _ hue hm
                have hz : passToken P u [((d, some t) : C × Option T)] = [(d, some t)] := by simp [passToken]
                rw [hz, hq, if_neg]
                rw [C_happ, List.mem_append]; rintro (h | h)
                · exact hue h
                · exact hut (by simpa [heldToks] using h)
        have M1b (P : Params C T) (D : CState C T → (CState C T → Option T → ℂ) → ℂ)
          (hD : ∀ y f, D y f = ∑ i : Fin y.length, ((y.get i).2).elim 0 (fun t =>
            (P.s (heldToks (y.take (i.val+1))) : ℂ) * f (passToken P t (y.eraseIdx i.val))
              (if t ∈ held (passToken P t (y.eraseIdx i.val)) then none else some t))) : ∀ y d f, (heldToks y).Nodup →
            D (y ++ [(d, none)]) f = D y (fun y0 r => r.elim (f (y0 ++ [(d, none)]) none)
              (fun t => if t ∈ P.tok d then f (y0 ++ [(d, some t)]) none
                else f (y0 ++ [(d, none)]) (some t))) := by
          intro y d f hny
          rw [C_app P D hD, C_D P D hD]
          simp only [Option.elim_none, add_zero]
          apply Finset.sum_congr rfl
          intro i hi
          have hi' : i < y.length := Finset.mem_range.1 hi
          rw [List.getElem?_eq_getElem hi']
          cases hu : (y[i]'hi').2 with
          | none => simp [hu]
          | some u =>
            have hue := C_erase y i hi' u hu hny
            simp only [Option.bind_some, hu, Option.elim_some]
            rw [C_papp P u _ _ hue]
            by_cases hm : u ∈ heldToks (passToken P u (y.eraseIdx i))
            · rw [if_pos hm, if_pos hm, if_pos (by rw [C_happ]; simp [hm])]
              rfl
            · rw [if_neg hm, if_neg hm]
              have hq := C_pT1 P u _ hue hm
              simp only [Option.elim_some]
              by_cases hd : u ∈ P.tok d
              · have hz : passToken P u [((d, none) : C × Option T)] = [(d, some u)] := by
                  simp [passToken, hd]
                rw [hz, hq, if_pos hd, if_pos]
                rw [C_happ]; simp [heldToks]
              · have hz : passToken P u [((d, none) : C × Option T)] = [(d, none)] := by
                  simp [passToken, hd]
                rw [hz, hq, if_neg hd, if_neg]
                rw [C_happ, List.mem_append]; rintro (h | h)
                · exact hue h
                · simp [heldToks] at h
        have M1c (P : Params C T) (D : CState C T → (CState C T → Option T → ℂ) → ℂ)
          (hD : ∀ y f, D y f = ∑ i : Fin y.length, ((y.get i).2).elim 0 (fun t =>
            (P.s (heldToks (y.take (i.val+1))) : ℂ) * f (passToken P t (y.eraseIdx i.val))
              (if t ∈ held (passToken P t (y.eraseIdx i.val)) then none else some t))) : ∀ y a, D y (fun _ _ => a) = kfun P (heldToks y) * a := by
          intro y a
          induction y using List.reverseRecOn with
          | nil => rw [hD]; simp [kfun, heldToks]
          | append_singleton y w ih =>
            rw [C_app P D hD]
            rw [C_D P D hD] at ih
            rw [ih]
            obtain ⟨g, o⟩ := w
            cases o with
            | none =>
              have e0 : heldToks (y ++ [(g, none)]) = heldToks y := by rw [C_happ]; simp [heldToks]
              rw [e0]; simp
            | some t =>
              have e0 : heldToks (y ++ [(g, some t)]) = heldToks y ++ [t] := by rw [C_happ]; simp [heldToks]
              rw [e0]
              have : kfun P (heldToks y ++ [t]) = kfun P (heldToks y) + P.s (heldToks y ++ [t]) := by
                unfold kfun
                rw [List.length_append, List.length_singleton, Finset.sum_range_succ]
                congr 1
                · apply Finset.sum_congr rfl
                  intro i hi
                  have hi' : i < (heldToks y).length := Finset.mem_range.1 hi
                  rw [List.take_append_of_le_length (by omega)]
                · congr 1
                  apply List.take_of_length_le; simp
              rw [this]
              simp only [Option.elim_some]
              push_cast
              ring
        have M1e (P : Params C T) (c : C) (D : CState C T → (CState C T → Option T → ℂ) → ℂ)
          (hD : ∀ y f, D y f = ∑ i : Fin y.length, ((y.get i).2).elim 0 (fun t =>
            (P.s (heldToks (y.take (i.val+1))) : ℂ) * f (passToken P t (y.eraseIdx i.val))
              (if t ∈ held (passToken P t (y.eraseIdx i.val)) then none else some t)))
          (rho : CState C T → CState C T)
          (hrho : ∀ y, rho y = y.map (fun p => (p.2.elim p.1 (fun _ => c), p.2))) : ∀ y f, (∀ y r, f (rho y) r = f y r) → D (rho y) f = D y f := by
          intro y f hf
          have hk : ∀ y, heldToks (rho y) = heldToks y := by
            intro y; rw [hrho, heldToks, heldToks, List.filterMap_map]; rfl
          have hp : ∀ t l, rho (passToken P t (rho l)) = rho (passToken P t l) := by
            intro t l
            induction l with
            | nil => simp [hrho, passToken]
            | cons a l ih =>
              rw [hrho, hrho, hrho] at ih
              obtain ⟨g, o⟩ := a
              cases o with
              | none =>
                rw [hrho, hrho, hrho]
                by_cases hg : t ∈ P.tok g
                · simp [passToken, hg, Function.comp_def]
                  intro a b _
                  cases b <;> rfl
                · simp only [List.map_cons, Option.elim_none, passToken, hg, if_false, ih]
              | some u =>
                rw [hrho, hrho, hrho]
                simp only [List.map_cons, Option.elim_some, passToken, ih]
          rw [C_D P D hD, C_D P D hD]
          have hl : (rho y).length = y.length := by rw [hrho, List.length_map]
          rw [hl]
          apply Finset.sum_congr rfl
          intro i hi
          have hi' : i < y.length := Finset.mem_range.1 hi
          have e1 : (rho y)[i]?.bind Prod.snd = y[i]?.bind Prod.snd := by
            rw [hrho, List.getElem?_map, List.getElem?_eq_getElem hi']; rfl
          have e2 : (rho y).take (i+1) = rho (y.take (i+1)) := by
            rw [hrho, hrho, List.map_take]
          have e3 : (rho y).eraseIdx i = rho (y.eraseIdx i) := by
            rw [hrho, hrho, List.eraseIdx_map]
          rw [e1, e2, e3, hk]
          cases hu : y[i]?.bind Prod.snd with
          | none => rfl
          | some u =>
            simp only [Option.elim_some]
            rw [← hf (passToken P u (rho (y.eraseIdx i))), hp, hf, ← hk (passToken P u (rho (y.eraseIdx i))),
              hp, hk]
        have G2 : ∀ (S : Type) (tr : S → List (S × ℝ)) (o : S) (D : S → ℝ) (B : ℝ),
            Summable D → ∑' y, D y = 0 → (∀ y, ∀ a ∈ tr y, 0 ≤ a.2) →
            (∀ y, D y ≠ 0 → ((tr y).map Prod.snd).sum ≤ B) →
            (∀ σ : S → ℝ, (∀ y, |σ y| ≤ 1) →
              ∑' y, D y * ((tr y).map fun a => a.2 * (σ a.1 - σ y)).sum = 0) →
            ∀ len : S → ℕ, (∀ y, D y ≠ 0 → y ≠ o → ∃ a ∈ tr y, 0 < a.2 ∧ len a.1 < len y) →
            ∀ y, D y = 0 := by
          intro S tr o D B hDs hD0 htr hB hw len hlen
          have key : ∀ y, D y ≠ 0 → ∀ a ∈ tr y, 0 < a.2 → SignType.sign (D a.1) = SignType.sign (D y) := by
            set σ : S → ℝ := fun y => ((SignType.sign (D y) : SignType) : ℝ) with hσ
            have hσ1 : ∀ y, |σ y| ≤ 1 := by
              intro y
              rcases lt_trichotomy (D y) 0 with h | h | h <;> simp [hσ, h]
            have hDσ : ∀ y, D y * σ y = |D y| := by
              intro y
              rcases lt_trichotomy (D y) 0 with h | h | h
              · simp [hσ, h, abs_of_neg h]
              · simp [h]
              · simp [hσ, h, abs_of_pos h]
            have hDσ' : ∀ y z, D y * σ z ≤ |D y| := by
              intro y z
              calc D y * σ z ≤ |D y * σ z| := le_abs_self _
                _ = |D y| * |σ z| := abs_mul _ _
                _ ≤ |D y| * 1 := mul_le_mul_of_nonneg_left (hσ1 z) (abs_nonneg _)
                _ = |D y| := mul_one _
            have hterm : ∀ y, ∀ l : List (S × ℝ), (∀ a ∈ l, 0 ≤ a.2) →
                0 ≤ -(D y * (l.map fun a => a.2 * (σ a.1 - σ y)).sum) ∧
                -(D y * (l.map fun a => a.2 * (σ a.1 - σ y)).sum) ≤ 2 * (l.map Prod.snd).sum * |D y| ∧
                (D y * (l.map fun a => a.2 * (σ a.1 - σ y)).sum = 0 →
                  ∀ a ∈ l, 0 < a.2 → D y * σ a.1 = |D y|) := by
              intro y l
              induction l with
              | nil => intro _; simp
              | cons a l ih =>
                intro hl
                obtain ⟨i1, i2, i3⟩ := ih (fun b hb => hl b (List.mem_cons_of_mem _ hb))
                have ha := hl a List.mem_cons_self
                have e1 : D y * ((a :: l).map fun a => a.2 * (σ a.1 - σ y)).sum =
                    a.2 * (D y * σ a.1 - |D y|) + D y * (l.map fun a => a.2 * (σ a.1 - σ y)).sum := by
                  rw [← hDσ y]; simp only [List.map_cons, List.sum_cons]; ring
                have e2 : ((a :: l).map Prod.snd).sum = a.2 + (l.map Prod.snd).sum := by simp
                have h3 := hDσ' y a.1
                have h4 : 0 ≤ a.2 * (|D y| - D y * σ a.1) := mul_nonneg ha (by linarith)
                have h5 : -|D y| ≤ D y * σ a.1 := by
                  have := abs_le.1 (show |D y * σ a.1| ≤ |D y| by
                    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hσ1 _))
                  exact this.1
                have h6 : a.2 * (|D y| - D y * σ a.1) ≤ a.2 * (2 * |D y|) :=
                  mul_le_mul_of_nonneg_left (by linarith) ha
                rw [e1, e2]
                refine ⟨by linarith, by linarith, ?_⟩
                intro h0 b hb hb0
                rcases List.mem_cons.1 hb with rfl | hb
                · have : b.2 * (|D y| - D y * σ b.1) = 0 := by linarith
                  rcases mul_eq_zero.1 this with h | h <;> linarith
                · exact i3 (by linarith) b hb hb0
            have hsm : Summable (fun y => -(D y * ((tr y).map fun a => a.2 * (σ a.1 - σ y)).sum)) := by
              refine Summable.of_nonneg_of_le (fun y => (hterm y (tr y) (htr y)).1) (g := fun y => -(D y * ((tr y).map fun a => a.2 * (σ a.1 - σ y)).sum)) (f := fun y => 2 * |B| * |D y|) ?_ (hDs.abs.mul_left _)
              intro y
              refine (hterm y (tr y) (htr y)).2.1.trans ?_
              by_cases hy : D y = 0
              · simp [hy]
              · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
                have := hB y hy
                have := le_abs_self B
                linarith
            have hz : HasSum (fun y => -(D y * ((tr y).map fun a => a.2 * (σ a.1 - σ y)).sum)) 0 := by
              have := hsm.hasSum
              rwa [tsum_neg, hw σ hσ1, neg_zero] at this
            have hz' := (hasSum_zero_iff_of_nonneg (fun y => (hterm y (tr y) (htr y)).1)).1 hz
            intro y hy a ha ha0
            have h0 := congrFun hz' y
            have h1 := (hterm y (tr y) (htr y)).2.2 (by simpa using h0) a ha ha0
            rw [← hDσ y] at h1
            have h2 := mul_left_cancel₀ hy h1
            simp only [hσ] at h2
            rcases lt_trichotomy (D y) 0 with h | h | h
            · rcases lt_trichotomy (D a.1) 0 with h' | h' | h' <;> simp [h, h'] at h2 ⊢
              norm_num at h2
            · exact absurd h hy
            · rcases lt_trichotomy (D a.1) 0 with h' | h' | h' <;> simp [h, h'] at h2 ⊢
              norm_num at h2
          have hall : ∀ n y, len y ≤ n → D y ≠ 0 → SignType.sign (D y) = SignType.sign (D o) := by
            intro n
            induction n with
            | zero =>
              intro y hy hD
              by_cases h : y = o
              · rw [h]
              · obtain ⟨a, _, _, h3⟩ := hlen y hD h
                omega
            | succ n ih =>
              intro y hy hD
              by_cases h : y = o
              · rw [h]
              · obtain ⟨a, h1, h2, h3⟩ := hlen y hD h
                have h4 := key y hD a h1 h2
                rw [← h4]
                refine ih a.1 (by omega) ?_
                intro h5
                rw [h5, sign_zero] at h4
                exact hD (sign_eq_zero_iff.1 h4.symm)
          have hall' : ∀ y, D y ≠ 0 → SignType.sign (D y) = SignType.sign (D o) :=
            fun y => hall _ y le_rfl
          rcases le_or_gt 0 (D o) with ho | ho
          · have hnn : ∀ y, 0 ≤ D y := by
              intro y
              by_contra h
              push_neg at h
              have := hall' y h.ne
              rw [sign_neg h] at this
              rcases ho.lt_or_eq with h' | h'
              · rw [sign_pos h'] at this; exact absurd this (by decide)
              · rw [← h', sign_zero] at this; exact absurd this (by decide)
            have := (hasSum_zero_iff_of_nonneg hnn).1 (hD0 ▸ hDs.hasSum)
            intro y; exact congrFun this y
          · have hnn : ∀ y, 0 ≤ -D y := by
              intro y
              by_contra h
              push_neg at h
              have h : 0 < D y := by linarith
              have := hall' y h.ne'
              rw [sign_pos h, sign_neg ho] at this
              exact absurd this (by decide)
            have hs := hDs.hasSum.neg
            rw [hD0, neg_zero] at hs
            have := (hasSum_zero_iff_of_nonneg hnn).1 hs
            intro y
            have := congrFun this y
            simpa using this
        have M3a (P : Params C T) (D : CState C T → (CState C T → Option T → ℂ) → ℂ)
          (hD : ∀ y f, D y f = ∑ i : Fin y.length, ((y.get i).2).elim 0 (fun t =>
            (P.s (heldToks (y.take (i.val+1))) : ℂ) * f (passToken P t (y.eraseIdx i.val))
              (if t ∈ held (passToken P t (y.eraseIdx i.val)) then none else some t))) : ∀ y (f : CState C T → ℂ), ((ctrans P y).map fun a => (a.2.2 : ℂ) * f a.1).sum =
           (∑ d, if P.tok d ⊆ held y then (P.lam d : ℂ) * f (y ++ [(d, none)]) else
             ∑ t ∈ P.tok d \ held y, (P.lam d : ℂ) * P.assign d (held y) t * f (y ++ [(d, some t)])) +
           P.eta y.length * D y (fun y0 _ => f y0) := by
          intro y f
          have flat : ∀ (α β : Type) (l : List α) (g : α → List β) (h : β → ℂ),
              ((l.flatMap g).map h).sum = (l.map fun a => ((g a).map h).sum).sum := by
            intro α β l g h
            induction l with
            | nil => simp
            | cons a l ih => simp [List.flatMap_cons, ih]
          unfold ctrans
          simp only [List.map_append, List.sum_append, flat]
          congr 1
          · rw [← Finset.sum_map_toList]
            congr 1
            apply List.map_congr_left
            intro d _
            by_cases h : P.tok d ⊆ held y
            · simp [h]
            · rw [if_neg h, if_neg h, ← Finset.sum_map_toList, List.map_map]
              congr 1
              apply List.map_congr_left
              intro t _
              simp
          · rw [hD, Finset.mul_sum, ← List.sum_ofFn, List.ofFn_eq_map]
            congr 1
            apply List.map_congr_left
            intro i _
            rcases hi : (y.get i).2 with _ | t
            · simp
            · have h1 : y[i.val]? = some (y.get i) := by simp
              have h2 : depRate P y i.val = P.eta y.length * P.s (heldToks (y.take (i.val + 1))) := by
                unfold depRate
                rw [h1]
                rcases hh : y.get i with ⟨a, b⟩
                rw [hh] at hi
                simp only at hi
                subst hi
                rfl
              simp [h2]
              ring
        have M3b (P : Params C T) : ∀ y, Valid P y → ∀ a ∈ ctrans P y, Valid P a.1 := by
          obtain ⟨J, hJ⟩ : ∃ J : Finset T → CState C T → Prop, ∀ S l, J S l ↔
              ∀ i (h : i < l.length), (l[i]'h).2 = none → P.tok (l[i]'h).1 ⊆ S ∪ held (l.take i) :=
            ⟨_, fun _ _ => Iff.rfl⟩
          have Jnil : ∀ S, J S [] := by
            intro S; rw [hJ]; intro i h; simp at h
          have Jn : ∀ S d l, J S ((d, none) :: l) ↔ P.tok d ⊆ S ∧ J S l := by
            intro S d l
            rw [hJ, hJ]
            constructor
            · intro h
              have h0 : P.tok d ⊆ S ∪ held (List.take 0 ((d, (none : Option T)) :: l)) := h 0 (by simp) rfl
              refine ⟨by simpa [held, heldToks] using h0, ?_⟩
              intro i hi h0
              have := h (i+1) (by simpa using hi) (by simpa using h0)
              simpa [held, heldToks] using this
            · rintro ⟨h1, h2⟩ i hi h0
              rcases i with _ | i
              · simpa [held, heldToks] using h1
              · have := h2 i (by simpa using hi) (by simpa using h0)
                simpa [held, heldToks] using this
          have Js : ∀ S d u l, J S ((d, some u) :: l) ↔ J (insert u S) l := by
            intro S d u l
            rw [hJ, hJ]
            have hh : ∀ i, S ∪ held (((d, some u) :: l).take (i+1)) = insert u S ∪ held (l.take i) := by
              intro i
              simp [held, heldToks]
            constructor
            · intro h i hi h0
              have := h (i+1) (by simpa using hi) (by simpa using h0)
              rw [hh] at this
              simpa using this
            · intro h i hi h0
              rcases i with _ | i
              · simp at h0
              · rw [hh]
                have := h i (by simpa using hi) (by simpa using h0)
                simpa using this
          have Jmono : ∀ l S S', S ⊆ S' → J S l → J S' l := by
            intro l S S' hSS h
            rw [hJ] at h ⊢
            intro i hi h0
            exact (h i hi h0).trans (Finset.union_subset_union hSS (Finset.Subset.refl _))
          have JA : ∀ (t : T) l S, J (insert t S) l → J S (passToken P t l) := by
            intro t l
            induction l with
            | nil => intro S _; exact Jnil S
            | cons p l ih =>
              obtain ⟨d, o⟩ := p
              intro S h
              rcases o with _ | u
              · rw [Jn] at h
                by_cases ht : t ∈ P.tok d
                · simp only [passToken, if_pos ht]
                  rw [Js]; exact h.2
                · simp only [passToken, if_neg ht]
                  rw [Jn]
                  exact ⟨(Finset.subset_insert_iff_of_notMem ht).1 h.1, ih S h.2⟩
              · rw [Js] at h
                simp only [passToken]
                rw [Js]
                apply ih
                rwa [Finset.insert_comm] at h
          have JB : ∀ (d : C) (t : T) l2 l1 S, J S (l1 ++ (d, some t) :: l2) → J (insert t S) (l1 ++ l2) := by
            intro d t l2 l1
            induction l1 with
            | nil => intro S h; simpa [Js] using h
            | cons p l ih =>
              obtain ⟨d', o⟩ := p
              intro S h
              rcases o with _ | u
              · simp only [List.cons_append, Jn] at h ⊢
                exact ⟨h.1.trans (Finset.subset_insert _ _), ih S h.2⟩
              · simp only [List.cons_append, Js] at h ⊢
                rw [Finset.insert_comm]
                exact ih _ h
          have hperm : ∀ (t : T) l, (heldToks (passToken P t l)).Perm (heldToks l) ∨
              (heldToks (passToken P t l)).Perm (t :: heldToks l) := by
            intro t l
            induction l with
            | nil => left; simp [passToken]
            | cons p l ih =>
              obtain ⟨d, o⟩ := p
              rcases o with _ | u
              · by_cases ht : t ∈ P.tok d
                · right; simp [passToken, ht, heldToks]
                · simpa [passToken, ht, heldToks] using ih
              · rcases ih with ih | ih
                · left
                  simpa [passToken, heldToks] using ih
                · right
                  have e1 : heldToks (passToken P t ((d, some u) :: l)) = u :: heldToks (passToken P t l) := by
                    simp [passToken, heldToks]
                  have e2 : heldToks ((d, some u) :: l) = u :: heldToks l := by
                    simp [heldToks]
                  rw [e1, e2]
                  exact (ih.cons u).trans (List.Perm.swap _ _ _)
          have hcomp : ∀ (t : T) l, (∀ p ∈ l, ∀ u, p.2 = some u → u ∈ P.tok p.1) →
              ∀ p ∈ passToken P t l, ∀ u, p.2 = some u → u ∈ P.tok p.1 := by
            intro t l
            induction l with
            | nil => intro _ p hp; simp [passToken] at hp
            | cons q l ih =>
              obtain ⟨d, o⟩ := q
              intro h p hp u hu
              have hl := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
              rcases o with _ | v
              · by_cases ht : t ∈ P.tok d
                · simp only [passToken, if_pos ht, List.mem_cons] at hp
                  rcases hp with rfl | hp
                  · simp only [Option.some.injEq] at hu; subst hu; exact ht
                  · exact h p (List.mem_cons_of_mem _ hp) u hu
                · simp only [passToken, if_neg ht, List.mem_cons] at hp
                  rcases hp with rfl | hp
                  · simp at hu
                  · exact hl p hp u hu
              · simp only [passToken, List.mem_cons] at hp
                rcases hp with rfl | hp
                · exact h _ List.mem_cons_self u hu
                · exact hl p hp u hu
          have hVal : ∀ y, Valid P y ↔ (heldToks y).Nodup ∧
              (∀ p ∈ y, ∀ u, p.2 = some u → u ∈ P.tok p.1) ∧ J ∅ y := by
            intro y
            unfold Valid
            rw [hJ]
            simp only [Finset.empty_union]
            refine and_congr_right fun _ => and_congr_left fun _ => ?_
            constructor
            · intro h p hp u hu
              obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
              exact h i hi u hu
            · intro h i hi u hu
              exact h _ (List.getElem_mem hi) u hu
          have Jsnoc : ∀ l S p, J S l → (p.2 = none → P.tok p.1 ⊆ S ∪ held l) → J S (l ++ [p]) := by
            intro l S p h h'
            rw [hJ] at h ⊢
            intro i hi h0
            rw [List.length_append, List.length_singleton] at hi
            rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | hi'
            · rw [List.getElem_append_left hi'] at h0 ⊢
              rw [List.take_append_of_le_length hi'.le]
              exact h i hi' h0
            · subst hi'
              simp only [List.getElem_concat_length] at h0 ⊢
              rw [List.take_left]
              exact h' h0
          intro y hy a ha
          rw [hVal] at hy
          obtain ⟨y1, y2, y3⟩ := hy
          unfold ctrans at ha
          rcases List.mem_append.1 ha with ha | ha
          · obtain ⟨d, _, hd⟩ := List.mem_flatMap.1 ha
            rw [hVal]
            by_cases hsub : P.tok d ⊆ held y
            · rw [if_pos hsub, List.mem_singleton] at hd
              subst hd
              refine ⟨by simpa [heldToks] using y1, ?_, Jsnoc _ _ _ y3 (by simpa using hsub)⟩
              intro p hp u hu
              rcases List.mem_append.1 hp with hp | hp
              · exact y2 p hp u hu
              · rw [List.mem_singleton] at hp; subst hp; simp at hu
            · rw [if_neg hsub] at hd
              obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hd
              rw [Finset.mem_toList, Finset.mem_sdiff] at ht
              refine ⟨?_, ?_, Jsnoc _ _ _ y3 (by simp)⟩
              · have e1 : heldToks (y ++ [(d, some t)]) = heldToks y ++ [t] := by simp [heldToks]
                rw [e1]
                refine List.Nodup.append y1 (List.nodup_singleton t) ?_
                intro x hx hx'
                rw [List.mem_singleton] at hx'
                subst hx'
                exact ht.2 (List.mem_toFinset.2 hx)
              · intro p hp u hu
                rcases List.mem_append.1 hp with hp | hp
                · exact y2 p hp u hu
                · rw [List.mem_singleton] at hp; subst hp
                  simp only [Option.some.injEq] at hu
                  subst hu; exact ht.1
          · obtain ⟨i, _, hi⟩ := List.mem_flatMap.1 ha
            rcases hyi : y.get i with ⟨d, o⟩
            rw [hyi] at hi
            rcases o with _ | t
            · simp at hi
            · simp only [List.mem_singleton] at hi
              subst hi
              have hdec : y = y.take i.val ++ (d, some t) :: y.drop (i.val + 1) := by
                conv_lhs => rw [← List.take_append_drop i.val y]
                rw [List.drop_eq_getElem_cons i.isLt]
                congr 2
              have her : y.eraseIdx i.val = y.take i.val ++ y.drop (i.val + 1) :=
                List.eraseIdx_eq_take_drop_succ y i.val
              rw [hVal]
              simp only
              refine ⟨?_, ?_, ?_⟩
              · have hp : (heldToks y).Perm (t :: heldToks (y.eraseIdx i.val)) := by
                  rw [her]
                  conv_lhs => rw [hdec]
                  simp only [heldToks, List.filterMap_append, List.filterMap_cons]
                  exact List.perm_middle
                have hn := hp.nodup_iff.1 y1
                rcases hperm t (y.eraseIdx i.val) with h | h
                · exact h.nodup_iff.2 (List.nodup_cons.1 hn).2
                · exact h.nodup_iff.2 hn
              · apply hcomp
                intro p hp
                exact y2 p (List.mem_of_mem_eraseIdx hp)
              · apply JA
                rw [her]
                apply JB d
                rw [← hdec]
                exact y3
        have E1 : ∀ (α : Type) [Fintype α] (n : ℕ) (f : List α → ℂ),
            ∑ y : Fin (n+1) → α, f (List.ofFn y) = ∑ y : Fin n → α, ∑ w, f (List.ofFn y ++ [w]) := by

          intro α _ n f
          rw [← (Fin.snocEquiv (fun _ : Fin (n+1) => α)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun w _ => ?_
          congr 1
          rw [List.ofFn_succ']
          simp [Fin.snocEquiv]
        have M0 (P : Params C T) (c : C) (hS : P.Standing) (V : CState C T → ℝ) (hV0 : V [] = 1)
          (hVn : ∀ y d, V (y ++ [(d, none)]) =
            if P.tok d ⊆ held y then V y * P.lam d / kfun P (heldToks y) else 0)
          (hVs : ∀ y d t, V (y ++ [(d, some t)]) =
            if d = c then V y * lamTok P (held y) t / kfun P (heldToks y ++ [t]) else 0) : ∀ y, V y ≠ 0 → (heldToks y).Nodup ∧
          (∀ i (h : i < y.length), (y[i]'h).2 = none → P.tok (y[i]'h).1 ⊆ held (y.take i)) ∧
          (∀ i (h : i < y.length), ∀ t, (y[i]'h).2 = some t → (y[i]'h).1 = c) := by
          have hlt : ∀ (S : Finset T) t, t ∈ S → lamTok P S t = 0 := by
            intro S t ht
            unfold lamTok
            refine Finset.sum_eq_zero fun d _ => ?_
            rw [hS.2.2.2.1 d S t (by simp [ht]), mul_zero]
          intro y
          induction y using List.reverseRecOn with
          | nil => intro _; simp [heldToks]
          | append_singleton y w ih =>
            obtain ⟨d, o⟩ := w
            intro hV
            have hnz : V y ≠ 0 := by
              intro h0
              apply hV
              cases o with
              | none => rw [hVn, h0]; simp
              | some t => rw [hVs, h0]; simp
            obtain ⟨i1, i2, i3⟩ := ih hnz
            cases o with
            | none =>
              rw [hVn] at hV
              have hd : P.tok d ⊆ held y := by
                by_contra h; rw [if_neg h] at hV; exact hV rfl
              refine ⟨by simpa [heldToks] using i1, ?_, ?_⟩
              · intro i h hn
                by_cases hi : i < y.length
                · rw [List.getElem_append_left hi] at hn ⊢
                  rw [List.take_append_of_le_length hi.le]
                  exact i2 i hi hn
                · have : i = y.length := by simp at h; omega
                  subst this
                  simpa using hd
              · intro i h t hn
                by_cases hi : i < y.length
                · rw [List.getElem_append_left hi] at hn ⊢
                  exact i3 i hi t hn
                · have : i = y.length := by simp at h; omega
                  subst this
                  simp at hn
            | some t =>
              rw [hVs] at hV
              have hd : d = c := by
                by_contra h; rw [if_neg h] at hV; exact hV rfl
              rw [if_pos hd] at hV
              have ht : t ∉ held y := by
                intro h; rw [hlt _ _ h] at hV; simp at hV
              refine ⟨?_, ?_, ?_⟩
              · have : heldToks (y ++ [(d, some t)]) = heldToks y ++ [t] := by simp [heldToks]
                rw [this, List.nodup_append]
                refine ⟨i1, List.nodup_singleton _, ?_⟩
                intro a ha b hb hab
                simp at hb
                apply ht
                simp [held, ← hb, ← hab, ha]
              · intro i h hn
                by_cases hi : i < y.length
                · rw [List.getElem_append_left hi] at hn ⊢
                  rw [List.take_append_of_le_length hi.le]
                  exact i2 i hi hn
                · have : i = y.length := by simp at h; omega
                  subst this
                  simp at hn
              · intro i h t' hn
                by_cases hi : i < y.length
                · rw [List.getElem_append_left hi] at hn ⊢
                  exact i3 i hi t' hn
                · have : i = y.length := by simp at h; omega
                  subst this
                  simpa using hd
        have M0n (P : Params C T) (c : C) (hS : P.Standing) (hk : KPos P) (V : CState C T → ℝ) (hV0 : V [] = 1)
          (hVn : ∀ y d, V (y ++ [(d, none)]) =
            if P.tok d ⊆ held y then V y * P.lam d / kfun P (heldToks y) else 0)
          (hVs : ∀ y d t, V (y ++ [(d, some t)]) =
            if d = c then V y * lamTok P (held y) t / kfun P (heldToks y ++ [t]) else 0) : ∀ y, 0 ≤ V y := by
          have hkn : ∀ l, 0 ≤ kfun P l := fun l => Finset.sum_nonneg fun j _ => hS.2.2.2.2.2.1 _
          have hln : ∀ S t, 0 ≤ lamTok P S t := fun S t =>
            Finset.sum_nonneg fun d _ => mul_nonneg (hS.1 d).le (hS.2.2.1 d S t)
          intro y
          induction y using List.reverseRecOn with
          | nil => rw [hV0]; norm_num
          | append_singleton y w ih =>
            obtain ⟨d, o⟩ := w
            cases o with
            | none =>
              rw [hVn]; split_ifs
              · exact div_nonneg (mul_nonneg ih (hS.1 d).le) (hkn _)
              · exact le_rfl
            | some t =>
              rw [hVs]; split_ifs
              · exact div_nonneg (mul_nonneg ih (hln _ _)) (hkn _)
              · exact le_rfl
        have D_pass (P : Params C T) (t : T) : ∀ y : CState C T,
            heldToks (passToken P t y) = heldToks y ∨ (heldToks (passToken P t y)).Perm (t :: heldToks y) := by
          intro y
          induction y with
          | nil => left; rfl
          | cons p l ih =>
            obtain ⟨d, o⟩ := p
            cases o with
            | none =>
              by_cases h : t ∈ P.tok d
              · right; simp [passToken, h, heldToks]
              · have e1 : heldToks ((d, (none : Option T)) :: l) = heldToks l := by simp [heldToks]
                have e2 : heldToks (passToken P t ((d, (none : Option T)) :: l)) = heldToks (passToken P t l) := by
                  simp [passToken, h, heldToks]
                rw [e1, e2]; exact ih
            | some u =>
              have e1 : heldToks ((d, some u) :: l) = u :: heldToks l := by simp [heldToks]
              have e2 : heldToks (passToken P t ((d, some u) :: l)) = u :: heldToks (passToken P t l) := by
                simp [passToken, heldToks]
              rw [e1, e2]
              rcases ih with h | h
              · left; rw [h]
              · right; exact (h.cons u).trans (List.Perm.swap _ _ _)
        have D_perm (P : Params C T) : ∀ (y : CState C T) (i : ℕ) (hi : i < y.length) (t : T),
            (heldToks y).Nodup → (y[i]'hi).2 = some t →
            (heldToks (passToken P t (y.eraseIdx i)) ++
              (if t ∈ held (passToken P t (y.eraseIdx i)) then (none : Option T) else some t).toList).Perm
              (heldToks y) := by
          intro y i hi t hn ht
          have hp : (heldToks y).Perm (t :: heldToks (y.eraseIdx i)) := by
            have h := (List.getElem_cons_eraseIdx_perm hi).symm
            have h2 := h.filterMap Prod.snd
            have : List.filterMap Prod.snd (y[i] :: y.eraseIdx i) = t :: heldToks (y.eraseIdx i) := by
              rw [List.filterMap_cons, ht]; rfl
            rw [this] at h2
            exact h2
          have hn2 := hp.nodup_iff.mp hn
          have htn : t ∉ heldToks (y.eraseIdx i) := (List.nodup_cons.mp hn2).1
          rcases D_pass P t (y.eraseIdx i) with h | h
          · have : t ∉ held (passToken P t (y.eraseIdx i)) := by simp [held, h, htn]
            rw [if_neg this, h]
            exact (List.perm_append_singleton _ _).trans hp.symm
          · have : t ∈ held (passToken P t (y.eraseIdx i)) := by
              simp [held, h.mem_iff]
            rw [if_pos this]
            simpa using h.trans hp.symm
        have D_lt0 (P : Params C T) (hS : P.Standing) : ∀ (S : Finset T) t, t ∈ S → lamTok P S t = 0 := by
          intro S t ht
          unfold lamTok
          refine Finset.sum_eq_zero fun d _ => ?_
          rw [hS.2.2.2.1 d S t (by simp [ht]), mul_zero]
        have D_congr (P : Params C T) (D : CState C T → (CState C T → Option T → ℂ) → ℂ)
          (hD : ∀ y f, D y f = ∑ i : Fin y.length, ((y.get i).2).elim 0 (fun t =>
            (P.s (heldToks (y.take (i.val+1))) : ℂ) * f (passToken P t (y.eraseIdx i.val))
              (if t ∈ held (passToken P t (y.eraseIdx i.val)) then none else some t))) : ∀ (y : CState C T) f g, (heldToks y).Nodup →
            (∀ y0 r, (heldToks y0 ++ r.toList).Perm (heldToks y) → f y0 r = g y0 r) → D y f = D y g := by
          intro y f g hn hfg
          rw [hD, hD]
          refine Finset.sum_congr rfl fun i _ => ?_
          cases h : (y.get i).2 with
          | none => rfl
          | some t =>
            simp only [Option.elim]
            rw [hfg _ _ (D_perm P y i.val i.isLt t hn (by simpa using h))]
        have D_add (P : Params C T) (D : CState C T → (CState C T → Option T → ℂ) → ℂ)
          (hD : ∀ y f, D y f = ∑ i : Fin y.length, ((y.get i).2).elim 0 (fun t =>
            (P.s (heldToks (y.take (i.val+1))) : ℂ) * f (passToken P t (y.eraseIdx i.val))
              (if t ∈ held (passToken P t (y.eraseIdx i.val)) then none else some t))) : ∀ (y : CState C T) f g, D y (fun a r => f a r + g a r) = D y f + D y g := by
          intro y f g
          rw [hD, hD, hD, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          cases h : (y.get i).2 with
          | none => simp
          | some t => simp only [Option.elim]; ring
        have D_smul (P : Params C T) (D : CState C T → (CState C T → Option T → ℂ) → ℂ)
          (hD : ∀ y f, D y f = ∑ i : Fin y.length, ((y.get i).2).elim 0 (fun t =>
            (P.s (heldToks (y.take (i.val+1))) : ℂ) * f (passToken P t (y.eraseIdx i.val))
              (if t ∈ held (passToken P t (y.eraseIdx i.val)) then none else some t))) : ∀ (y : CState C T) (a : ℂ) f, D y (fun y0 r => a * f y0 r) = a * D y f := by
          intro y a f
          rw [hD, hD, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          cases h : (y.get i).2 with
          | none => simp
          | some t => simp only [Option.elim]; ring
        have D_sum (P : Params C T) (D : CState C T → (CState C T → Option T → ℂ) → ℂ)
          (hD : ∀ y f, D y f = ∑ i : Fin y.length, ((y.get i).2).elim 0 (fun t =>
            (P.s (heldToks (y.take (i.val+1))) : ℂ) * f (passToken P t (y.eraseIdx i.val))
              (if t ∈ held (passToken P t (y.eraseIdx i.val)) then none else some t))) : ∀ (y : CState C T) (ι : Type) (K : Finset ι) (f : ι → CState C T → Option T → ℂ),
            D y (fun y0 r => ∑ k ∈ K, f k y0 r) = ∑ k ∈ K, D y (f k) := by
          intro y ι K f
          classical
          induction K using Finset.induction_on with
          | empty => simp [hD, Option.elim]; refine Finset.sum_eq_zero fun i _ => ?_; split <;> rfl
          | insert a K ha ih =>
            rw [Finset.sum_insert ha, ← ih, ← D_add P D hD]
            congr 1
            funext y0 r
            rw [Finset.sum_insert ha]
        have D_kapp (P : Params C T) : ∀ l t, kfun P (l ++ [t]) = kfun P l + P.s (l ++ [t]) := by
          intro l t
          unfold kfun
          rw [List.length_append, List.length_singleton, Finset.sum_range_succ]
          congr 1
          · refine Finset.sum_congr rfl fun j hj => ?_
            rw [List.take_append_of_le_length (by simp at hj; omega)]
          · rw [List.take_of_length_le (by simp)]
        have D_papp (P : Params C T) : ∀ l t, piLam P (l ++ [t]) = piLam P l * lamTok P l.toFinset t := by
          intro l t
          have key : ∀ l' : List T, piLam P l' =
              ∏ j ∈ range l'.length, lamTok P (l'.take j).toFinset (l'.getD j t) := by
            intro l'
            unfold piLam
            rw [Finset.prod_range]
            refine Finset.prod_congr rfl fun j _ => ?_
            simp
          rw [key, key, List.length_append, List.length_singleton, Finset.prod_range_succ]
          congr 1
          · refine Finset.prod_congr rfl fun j hj => ?_
            have hj' : j < l.length := by simpa using hj
            rw [List.take_append_of_le_length hj'.le, List.getD_append _ _ _ _ hj']
          · simp
        have D_ne (P : Params C T) (c : C) (V : CState C T → ℝ) (hV0 : V [] = 1)
          (hVn : ∀ y d, V (y ++ [(d, none)]) =
            if P.tok d ⊆ held y then V y * P.lam d / kfun P (heldToks y) else 0)
          (hVs : ∀ y d t, V (y ++ [(d, some t)]) =
            if d = c then V y * lamTok P (held y) t / kfun P (heldToks y ++ [t]) else 0) : ∀ y, V y ≠ 0 → piLam P (heldToks y) ≠ 0 := by
          intro y
          induction y using List.reverseRecOn with
          | nil => intro _; show piLam P ([] : List T) ≠ 0; simp [piLam]
          | append_singleton y w ih =>
            obtain ⟨d, o⟩ := w
            intro hV
            cases o with
            | none =>
              have : heldToks (y ++ [(d, (none : Option T))]) = heldToks y := by simp [heldToks]
              rw [this]
              apply ih
              intro h0; apply hV; rw [hVn, h0]; simp
            | some t =>
              have : heldToks (y ++ [(d, some t)]) = heldToks y ++ [t] := by simp [heldToks]
              rw [this, D_papp]
              rw [hVs] at hV
              split_ifs at hV
              · refine mul_ne_zero (ih ?_) ?_
                · intro h0; apply hV; rw [h0]; simp
                · intro h0; apply hV; unfold held; rw [h0]; simp
              · exact absurd rfl hV
        have D_c1 (P : Params C T) (hS : P.Standing) (h1 : Condition1 P) : ∀ (l : List T) (u t : T),
            l.Nodup → piLam P l ≠ 0 → lamTok P l.toFinset u * lamTok P (insert u l.toFinset) t =
              lamTok P l.toFinset t * lamTok P (insert t l.toFinset) u := by
          intro l u t hn hp
          by_cases hut : u = t
          · rw [hut]
          by_cases hu : u ∈ l
          · rw [D_lt0 P hS l.toFinset u (by simpa using hu),
              D_lt0 P hS (insert t l.toFinset) u (by simp [hu])]; simp
          by_cases ht : t ∈ l
          · rw [D_lt0 P hS l.toFinset t (by simpa using ht),
              D_lt0 P hS (insert u l.toFinset) t (by simp [ht])]; simp
          have hnd : (l ++ [u] ++ [t]).Nodup := by
            simp [List.nodup_append, hn, hu, ht, hut]
            intro a ha; exact ⟨fun h => hu (h ▸ ha), fun h => ht (h ▸ ha)⟩
          have hperm : (l ++ [u] ++ [t]).Perm (l ++ [t] ++ [u]) := by
            simp only [List.append_assoc]
            exact (List.Perm.swap _ _ _).append_left l
          have := h1 _ _ hnd hperm
          rw [D_papp, D_papp, D_papp, D_papp] at this
          have e1 : ∀ a, (l ++ [a]).toFinset = insert a l.toFinset := by
            intro a; ext x; simp [or_comm]
          rw [e1, e1, mul_assoc, mul_assoc] at this
          exact mul_left_cancel₀ hp this
        have D_sw (c : C) : ∀ X : C × Option T → ℂ, (∀ d t, d ≠ c → X (d, some t) = 0) →
            ∑ w, X w = ∑ d, X (d, none) + ∑ t, X (c, some t) := by
          intro X hX
          rw [Fintype.sum_prod_type]
          simp only [Fintype.sum_option]
          rw [Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_eq_single c]
          · intro d _ hd
            exact Finset.sum_eq_zero fun t _ => hX d t hd
          · simp
        have D_S1 (P : Params C T) (c : C) (hS : P.Standing) (h2 : Condition2 P) (hk : KPos P) (D : CState C T → (CState C T → Option T → ℂ) → ℂ)
          (hD : ∀ y f, D y f = ∑ i : Fin y.length, ((y.get i).2).elim 0 (fun t =>
            (P.s (heldToks (y.take (i.val+1))) : ℂ) * f (passToken P t (y.eraseIdx i.val))
              (if t ∈ held (passToken P t (y.eraseIdx i.val)) then none else some t)))
          (V : CState C T → ℝ) (hV0 : V [] = 1)
          (hVn : ∀ y d, V (y ++ [(d, none)]) =
            if P.tok d ⊆ held y then V y * P.lam d / kfun P (heldToks y) else 0)
          (hVs : ∀ y d t, V (y ++ [(d, some t)]) =
            if d = c then V y * lamTok P (held y) t / kfun P (heldToks y ++ [t]) else 0) : ∀ (y : CState C T) (f : CState C T → Option T → ℂ), V y ≠ 0 →
            ∑ w, (V (y ++ [w]) : ℂ) * D (y ++ [w]) f =
              (V y : ℂ) * (∑ t, ((lamTok P (held y) t * P.s (heldToks y ++ [t]) /
                kfun P (heldToks y ++ [t]) : ℝ) : ℂ) * f y (some t)) +
              (V y : ℂ) * D y (fun y0 r =>
              (∑ d, ((if P.tok d ⊆ (heldToks y0 ++ r.toList).toFinset then
                  P.lam d / kfun P (heldToks y0 ++ r.toList) else 0 : ℝ) : ℂ) *
                r.elim (f (y0 ++ [(d, none)]) none)
                  (fun t => if t ∈ P.tok d then f (y0 ++ [(d, some t)]) none
                    else f (y0 ++ [(d, none)]) (some t))) +
              ∑ t, ((lamTok P (heldToks y0 ++ r.toList).toFinset t /
                  kfun P (heldToks y0 ++ r.toList ++ [t]) : ℝ) : ℂ) * f (y0 ++ [(c, some t)]) r) := by
          intro y f hVy
          obtain ⟨hn, hin, hcc⟩ := M0 P c hS V hV0 hVn hVs y hVy
          have hfs : ∀ (y0 : CState C T) (r : Option T), (heldToks y0 ++ r.toList).Perm (heldToks y) →
              (heldToks y0 ++ r.toList).toFinset = held y := by
            intro y0 r hp
            unfold held
            exact List.toFinset_eq_of_perm _ _ hp
          have hkk : ∀ (y0 : CState C T) (r : Option T), (heldToks y0 ++ r.toList).Perm (heldToks y) →
              kfun P (heldToks y0 ++ r.toList) = kfun P (heldToks y) := by
            intro y0 r hp
            exact h2 _ _ (hp.nodup_iff.mpr hn) hp
          have hkt : ∀ (y0 : CState C T) (r : Option T) t, (heldToks y0 ++ r.toList).Perm (heldToks y) →
              lamTok P (held y) t / kfun P (heldToks y0 ++ r.toList ++ [t]) =
                lamTok P (held y) t / kfun P (heldToks y ++ [t]) := by
            intro y0 r t hp
            by_cases ht : t ∈ held y
            · rw [D_lt0 P hS _ _ ht]; simp
            · have hp2 := hp.append_right [t]
              rw [h2 _ _ (hp2.nodup_iff.mpr ?_) hp2]
              have : t ∉ heldToks y := by simpa [held] using ht
              rw [List.nodup_append]
              refine ⟨hn, List.nodup_singleton _, ?_⟩
              intro a ha b hb hab
              simp at hb
              exact this (by rw [← hb, ← hab]; exact ha)
          rw [D_sw c]
          swap
          · intro d t hd; rw [hVs, if_neg hd]; simp
          have hnone : ∀ d, (V (y ++ [(d, none)]) : ℂ) * D (y ++ [(d, none)]) f =
              (V y : ℂ) * D y (fun (y0 : CState C T) (r : Option T) => ((if P.tok d ⊆ (heldToks y0 ++ r.toList).toFinset then
                  P.lam d / kfun P (heldToks y0 ++ r.toList) else 0 : ℝ) : ℂ) *
                r.elim (f (y0 ++ [(d, none)]) none)
                  (fun t => if t ∈ P.tok d then f (y0 ++ [(d, some t)]) none
                    else f (y0 ++ [(d, none)]) (some t))) := by
            intro d
            rw [M1b P D hD y d f hn, hVn]
            rw [D_congr P D hD y (fun (y0 : CState C T) (r : Option T) => ((if P.tok d ⊆ (heldToks y0 ++ r.toList).toFinset then
                  P.lam d / kfun P (heldToks y0 ++ r.toList) else 0 : ℝ) : ℂ) *
                r.elim (f (y0 ++ [(d, none)]) none)
                  (fun t => if t ∈ P.tok d then f (y0 ++ [(d, some t)]) none
                    else f (y0 ++ [(d, none)]) (some t)))
                (fun y0 r => ((if P.tok d ⊆ held y then
                  P.lam d / kfun P (heldToks y) else 0 : ℝ) : ℂ) *
                r.elim (f (y0 ++ [(d, none)]) none)
                  (fun t => if t ∈ P.tok d then f (y0 ++ [(d, some t)]) none
                    else f (y0 ++ [(d, none)]) (some t))) hn ?_, D_smul P D hD, ← mul_assoc]
            · congr 1
              split_ifs
              · push_cast; ring
              · simp
            · intro y0 r hp
              rw [hfs y0 r hp, hkk y0 r hp]
          have hsome : ∀ t, (V (y ++ [(c, some t)]) : ℂ) * D (y ++ [(c, some t)]) f =
              (V y : ℂ) * (((lamTok P (held y) t * P.s (heldToks y ++ [t]) /
                kfun P (heldToks y ++ [t]) : ℝ) : ℂ) * f y (some t)) +
              (V y : ℂ) * D y (fun (y0 : CState C T) (r : Option T) => ((lamTok P (heldToks y0 ++ r.toList).toFinset t /
                  kfun P (heldToks y0 ++ r.toList ++ [t]) : ℝ) : ℂ) * f (y0 ++ [(c, some t)]) r) := by
            intro t
            rw [hVs, if_pos rfl]
            rw [D_congr P D hD y (fun (y0 : CState C T) (r : Option T) => ((lamTok P (heldToks y0 ++ r.toList).toFinset t /
                  kfun P (heldToks y0 ++ r.toList ++ [t]) : ℝ) : ℂ) * f (y0 ++ [(c, some t)]) r)
                (fun y0 r => ((lamTok P (held y) t /
                  kfun P (heldToks y ++ [t]) : ℝ) : ℂ) * f (y0 ++ [(c, some t)]) r) hn ?_, D_smul P D hD]
            · by_cases ht : t ∈ held y
              · rw [D_lt0 P hS _ _ ht]; simp
              · have hnd : (heldToks (y ++ [(c, some t)])).Nodup := by
                  have e : heldToks (y ++ [(c, some t)]) = heldToks y ++ [t] := by simp [heldToks]
                  have : t ∉ heldToks y := by simpa [held] using ht
                  rw [e, List.nodup_append]
                  refine ⟨hn, List.nodup_singleton _, ?_⟩
                  intro a ha b hb hab
                  simp at hb
                  exact this (by rw [← hb, ← hab]; exact ha)
                rw [M1a P D hD y c t f hnd hin]
                push_cast; ring
            · intro y0 r hp
              rw [hfs y0 r hp, hkt y0 r t hp]
          rw [Finset.sum_congr rfl (fun d _ => hnone d), Finset.sum_congr rfl (fun t _ => hsome t),
            D_add P D hD, D_sum P D hD, D_sum P D hD, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
          ring
        have D_alg (a : C → ℂ) (b lu x1 : T → ℂ) (LU v : ℂ) (LUt : T → ℂ) (lut : T → T → ℂ) (fdn : C → ℂ)
            (ftn : T → ℂ) (fd : C → T → ℂ) (ft : T → T → ℂ) (G : T → ℂ) (K : T → T → ℂ) (sg : T → ℂ)
            (sg2 : T → T → ℂ)
            (c1 : ∀ u, lu u * G u = x1 u * ftn u + ∑ d, a d * (lu u * (1 - sg u)) * fd d u)
            (hx : ∀ t, x1 t = b t * LUt t - LU * b t)
            (c2 : ∀ u t, lu u * K u t = b t * lut t u * (1 - sg2 t u)) :
            v * (LU * (∑ d, a d * fdn d + ∑ t, b t * ftn t) + ∑ u, lu u * (G u + ∑ t, K u t * ft t u)) +
              (∑ d, v * a d * (∑ u, lu u * sg u * fd d u) +
                ∑ t, v * b t * ∑ u, lut t u * sg2 t u * ft t u) =
            ∑ d, v * a d * (LU * fdn d + ∑ u, lu u * fd d u) +
              ∑ t, v * b t * (LUt t * ftn t + ∑ u, lut t u * ft t u) := by
          have e1 : ∑ u, lu u * (G u + ∑ t, K u t * ft t u) =
              ∑ t, x1 t * ftn t + ∑ d, ∑ u, a d * (lu u * (1 - sg u)) * fd d u +
              ∑ t, ∑ u, b t * lut t u * (1 - sg2 t u) * ft t u := by
            rw [Finset.sum_comm (s := (univ : Finset C)), Finset.sum_comm (f := fun t u =>
              b t * lut t u * (1 - sg2 t u) * ft t u), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [mul_add, c1, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [← mul_assoc, c2]
          have e2 : ∀ d, ∑ u, a d * (lu u * (1 - sg u)) * fd d u =
              a d * (∑ u, lu u * fd d u) - a d * ∑ u, lu u * sg u * fd d u := by
            intro d
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun u _ => by ring
          have e3 : ∀ t, ∑ u, b t * lut t u * (1 - sg2 t u) * ft t u =
              b t * (∑ u, lut t u * ft t u) - b t * ∑ u, lut t u * sg2 t u * ft t u := by
            intro t
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun u _ => by ring
          rw [e1]
          simp only [e2, e3, hx]
          simp only [mul_add, mul_sub, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            Finset.mul_sum, mul_assoc, mul_left_comm]
          have e4 : ∑ t, LU * (v * (b t * ftn t)) = ∑ t, v * (LU * (b t * ftn t)) :=
            Finset.sum_congr rfl fun t _ => by ring
          ring_nf
        have D_S2 (P : Params C T) (c : C) (hS : P.Standing) (h1 : Condition1 P) (h2 : Condition2 P) (hk : KPos P)
          (rho : CState C T → CState C T)
          (hrho : ∀ y, rho y = y.map (fun p => (p.2.elim p.1 (fun _ => c), p.2)))
          (V : CState C T → ℝ) (hV0 : V [] = 1)
          (hVn : ∀ y d, V (y ++ [(d, none)]) =
            if P.tok d ⊆ held y then V y * P.lam d / kfun P (heldToks y) else 0)
          (hVs : ∀ y d t, V (y ++ [(d, some t)]) =
            if d = c then V y * lamTok P (held y) t / kfun P (heldToks y ++ [t]) else 0) : ∀ (z : CState C T) (f : CState C T → Option T → ℂ), (∀ y r, f (rho y) r = f y r) → V z ≠ 0 →
            (V z : ℂ) * ((lamU P (held z) : ℂ) * ((fun y0 r =>
              (∑ d, ((if P.tok d ⊆ (heldToks y0 ++ r.toList).toFinset then
                  P.lam d / kfun P (heldToks y0 ++ r.toList) else 0 : ℝ) : ℂ) *
                r.elim (f (y0 ++ [(d, none)]) none)
                  (fun t => if t ∈ P.tok d then f (y0 ++ [(d, some t)]) none
                    else f (y0 ++ [(d, none)]) (some t))) +
              ∑ t, ((lamTok P (heldToks y0 ++ r.toList).toFinset t /
                  kfun P (heldToks y0 ++ r.toList ++ [t]) : ℝ) : ℂ) * f (y0 ++ [(c, some t)]) r) z none) + ∑ u, (lamTok P (held z) u : ℂ) * ((fun y0 r =>
              (∑ d, ((if P.tok d ⊆ (heldToks y0 ++ r.toList).toFinset then
                  P.lam d / kfun P (heldToks y0 ++ r.toList) else 0 : ℝ) : ℂ) *
                r.elim (f (y0 ++ [(d, none)]) none)
                  (fun t => if t ∈ P.tok d then f (y0 ++ [(d, some t)]) none
                    else f (y0 ++ [(d, none)]) (some t))) +
              ∑ t, ((lamTok P (heldToks y0 ++ r.toList).toFinset t /
                  kfun P (heldToks y0 ++ r.toList ++ [t]) : ℝ) : ℂ) * f (y0 ++ [(c, some t)]) r) z (some u))) +
             ∑ w, (V (z ++ [w]) : ℂ) * (∑ t, ((lamTok P (held (z ++ [w])) t * P.s (heldToks (z ++ [w]) ++ [t]) /
                kfun P (heldToks (z ++ [w]) ++ [t]) : ℝ) : ℂ) * f (z ++ [w]) (some t)) =
             ∑ w, (V (z ++ [w]) : ℂ) * ((lamU P (held (z ++ [w])) : ℂ) * f (z ++ [w]) none +
                ∑ t, (lamTok P (held (z ++ [w])) t : ℂ) * f (z ++ [w]) (some t)) := by
          intro z f hf hVz
          obtain ⟨hn, hin, hcc⟩ := M0 P c hS V hV0 hVn hVs z hVz
          have hpi := D_ne P c V hV0 hVn hVs z hVz
          have hins : ∀ a, (heldToks z ++ [a]).toFinset = insert a (held z) := by
            intro a; ext x; simp [held, or_comm]
          have hh1 : ∀ d, heldToks (z ++ [(d, (none : Option T))]) = heldToks z := by
            intro d; simp [heldToks]
          have hh2 : ∀ d t, heldToks (z ++ [(d, some t)]) = heldToks z ++ [t] := by
            intro d t; simp [heldToks]
          have hH1 : ∀ d, held (z ++ [(d, (none : Option T))]) = held z := by
            intro d; unfold held; rw [hh1]
          have hH2 : ∀ d t, held (z ++ [(d, some t)]) = insert t (held z) := by
            intro d t; rw [← hins]; unfold held; rw [hh2]
          have hfc : ∀ d t r, f (z ++ [(d, some t)]) r = f (z ++ [(c, some t)]) r := by
            intro d t r
            rw [← hf (z ++ [(d, some t)]), ← hf (z ++ [(c, some t)]), hrho, hrho]
            simp
          have hnd : ∀ t, t ∉ held z → (heldToks z ++ [t]).Nodup := by
            intro t ht
            have : t ∉ heldToks z := by simpa [held] using ht
            rw [List.nodup_append]
            refine ⟨hn, List.nodup_singleton _, ?_⟩
            intro a ha b hb hab
            simp at hb
            exact this (by rw [← hb, ← hab]; exact ha)
          have hkpos : ∀ t, t ∉ held z → kfun P (heldToks z ++ [t]) ≠ 0 := fun t ht =>
            (hk _ (hnd t ht) (by simp)).ne'
          have hk0 : ∀ d, P.tok d ⊆ held z → kfun P (heldToks z) ≠ 0 := by
            intro d hd
            refine (hk _ hn ?_).ne'
            intro h0
            obtain ⟨t, ht⟩ := hS.2.1 d
            have := hd ht
            simp [held, h0] at this
          rw [D_sw c, D_sw c]
          rotate_left
          · intro d t hd; rw [hVs, if_neg hd]; simp
          · intro d t hd; rw [hVs, if_neg hd]; simp
          have hVd : ∀ d, (V (z ++ [(d, none)]) : ℂ) = (V z : ℂ) *
              ((if P.tok d ⊆ held z then P.lam d / kfun P (heldToks z) else 0 : ℝ) : ℂ) := by
            intro d; rw [hVn]; split_ifs
            · push_cast; ring
            · simp
          have hVt : ∀ t, (V (z ++ [(c, some t)]) : ℂ) = (V z : ℂ) *
              ((lamTok P (held z) t / kfun P (heldToks z ++ [t]) : ℝ) : ℂ) := by
            intro t; rw [hVs, if_pos rfl]; push_cast; ring
          have hLU : ∀ u, u ∉ held z → lamU P (insert u (held z)) - lamU P (held z) =
              ∑ d, if u ∈ P.tok d ∧ P.tok d ⊆ insert u (held z) then P.lam d else 0 := by
            intro u hu
            unfold lamU
            rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun d _ => ?_
            by_cases hud : u ∈ P.tok d
            · have : ¬ P.tok d ⊆ held z := fun h => hu (h hud)
              simp [hud, this]
            · have : P.tok d ⊆ insert u (held z) ↔ P.tok d ⊆ held z := by
                rw [Finset.subset_insert_iff_of_notMem hud]
              simp [hud, this]
          simp only [hVd, hVt, hH1, hH2, hh1, hh2, Option.toList, Option.elim, List.append_nil, hins]
          have hheld : (heldToks z).toFinset = held z := rfl
          simp only [hheld]
          simp only [mul_div_assoc, Complex.ofReal_mul]
          refine D_alg _ _ _ (fun t => ((lamTok P (held z) t * (lamU P (insert t (held z)) - lamU P (held z)) /
            kfun P (heldToks z ++ [t]) : ℝ) : ℂ)) _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_
          · intro u
            by_cases hu : u ∈ held z
            · simp [D_lt0 P hS _ _ hu]
            · rw [hLU u hu]
              push_cast
              rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun d _ => ?_
              have hk1 : (kfun P (heldToks z ++ [u]) : ℂ) ≠ 0 := by exact_mod_cast hkpos u hu
              by_cases hud : u ∈ P.tok d
              · have h3 : ¬ P.tok d ⊆ held z := fun h => hu (h hud)
                rw [hfc d u]
                by_cases h4 : P.tok d ⊆ insert u (held z)
                · simp [hud, h3, h4]; ring
                · simp [hud, h3, h4]
              · have h5 : P.tok d ⊆ insert u (held z) ↔ P.tok d ⊆ held z := by
                  rw [Finset.subset_insert_iff_of_notMem hud]
                by_cases h3 : P.tok d ⊆ held z
                · have hk2 : (kfun P (heldToks z) : ℂ) ≠ 0 := by exact_mod_cast hk0 d h3
                  have h6 := D_kapp P (heldToks z) u
                  have h7 : (P.s (heldToks z ++ [u]) : ℂ) = kfun P (heldToks z ++ [u]) - kfun P (heldToks z) := by
                    rw [h6]; push_cast; ring
                  simp only [hud, h5, h3, if_true, if_false, false_and]
                  rw [h7]
                  push_cast
                  field_simp
                  ring
                · simp [hud, h5, h3]
          · intro t
            push_cast; ring
          · intro u t
            by_cases hu : u ∈ held z
            · rw [D_lt0 P hS _ _ hu, D_lt0 P hS (insert t (held z)) u (by simp [hu])]; simp
            by_cases ht : t ∈ held z
            · rw [D_lt0 P hS _ _ ht, D_lt0 P hS (insert u (held z)) t (by simp [ht])]; simp
            by_cases hut : u = t
            · subst hut
              rw [D_lt0 P hS (insert u (held z)) u (by simp)]; simp
            have hc1 := D_c1 P hS h1 (heldToks z) u t hn hpi
            rw [hheld] at hc1
            have hnt : t ∉ heldToks z := by simpa [held] using ht
            have hnd2 : (heldToks z ++ [t] ++ [u]).Nodup := by
              rw [List.nodup_append]
              refine ⟨hnd t ht, List.nodup_singleton _, ?_⟩
              intro a ha b hb hab
              simp at hb
              have hu' : u ∉ heldToks z := by simpa [held] using hu
              rw [hab, hb] at ha
              simp at ha
              rcases ha with h | h
              · exact hu' h
              · exact hut h
            have hperm : (heldToks z ++ [t] ++ [u]).Perm (heldToks z ++ [u] ++ [t]) := by
              simp only [List.append_assoc]
              exact (List.Perm.swap _ _ _).append_left _
            have hk3 := h2 _ _ hnd2 hperm
            have hk4 : (kfun P (heldToks z ++ [t] ++ [u]) : ℂ) ≠ 0 := by
              exact_mod_cast (hk _ hnd2 (by simp)).ne'
            have hk5 : (kfun P (heldToks z ++ [t]) : ℂ) ≠ 0 := by exact_mod_cast hkpos t ht
            have h7 : (P.s (heldToks z ++ [t] ++ [u]) : ℂ) =
                kfun P (heldToks z ++ [t] ++ [u]) - kfun P (heldToks z ++ [t]) := by
              rw [D_kapp P (heldToks z ++ [t]) u]; push_cast; ring
            have hc1' : (lamTok P (held z) u : ℂ) * (lamTok P (insert u (held z)) t : ℂ) =
              (lamTok P (held z) t : ℂ) * (lamTok P (insert t (held z)) u : ℂ) := by exact_mod_cast hc1
            rw [← hk3]
            push_cast
            rw [h7, ← mul_div_assoc, hc1']
            field_simp
            ring
        have M2 (P : Params C T) (c : C) (hS : P.Standing) (h1 : Condition1 P) (h2 : Condition2 P) (hk : KPos P)
          (D : CState C T → (CState C T → Option T → ℂ) → ℂ)
          (hD : ∀ y f, D y f = ∑ i : Fin y.length, ((y.get i).2).elim 0 (fun t =>
            (P.s (heldToks (y.take (i.val+1))) : ℂ) * f (passToken P t (y.eraseIdx i.val))
              (if t ∈ held (passToken P t (y.eraseIdx i.val)) then none else some t)))
          (rho : CState C T → CState C T)
          (hrho : ∀ y, rho y = y.map (fun p => (p.2.elim p.1 (fun _ => c), p.2)))
          (V : CState C T → ℝ) (hV0 : V [] = 1)
          (hVn : ∀ y d, V (y ++ [(d, none)]) =
            if P.tok d ⊆ held y then V y * P.lam d / kfun P (heldToks y) else 0)
          (hVs : ∀ y d t, V (y ++ [(d, some t)]) =
            if d = c then V y * lamTok P (held y) t / kfun P (heldToks y ++ [t]) else 0) :
          ∀ n (f : CState C T → Option T → ℂ), (∀ y r, f (rho y) r = f y r) →
            ∑ y : Fin (n+1) → C × Option T, (V (List.ofFn y) : ℂ) * D (List.ofFn y) f =
            ∑ y : Fin n → C × Option T, (V (List.ofFn y) : ℂ) *
              ((lamU P (held (List.ofFn y)) : ℂ) * f (List.ofFn y) none +
                ∑ t, (lamTok P (held (List.ofFn y)) t : ℂ) * f (List.ofFn y) (some t)) := by
          have hD0 : ∀ f, D [] f = 0 := by
            intro f; rw [hD]; exact Finset.sum_eq_zero fun i _ => i.elim0
          have hVz : ∀ z w, V z = 0 → V (z ++ [w]) = 0 := by
            rintro z ⟨d, o⟩ h0
            cases o with
            | none => rw [hVn, h0]; simp
            | some t => rw [hVs, h0]; simp
          intro n
          induction n with
          | zero =>
            intro f hf
            rw [E1 (C × Option T) 0 (fun y => (V y : ℂ) * D y f)]
            simp only [Finset.univ_unique, Finset.sum_singleton, List.ofFn_zero]
            rw [D_S1 P c hS h2 hk D hD V hV0 hVn hVs [] f (by rw [hV0]; norm_num), hD0]
            have hhe : held ([] : CState C T) = ∅ := rfl
            have hhk : heldToks ([] : CState C T) = [] := rfl
            have hLU : lamU P (∅ : Finset T) = 0 := by
              unfold lamU
              refine Finset.sum_eq_zero fun d hd => ?_
              simp at hd
              exact absurd hd (hS.2.1 d).ne_empty
            rw [hhe, hhk, hLU]
            simp only [mul_zero, add_zero, Complex.ofReal_zero, zero_mul, zero_add]
            congr 1
            refine Finset.sum_congr rfl fun t _ => ?_
            have h8 : kfun P [t] = P.s [t] := by simp [kfun]
            have h9 : kfun P [t] ≠ 0 := (hk [t] (by simp) (by simp)).ne'
            congr 2
            rw [List.nil_append, ← h8, mul_div_assoc, div_self h9, mul_one]
          | succ n ih =>
            intro f hf
            rw [E1 (C × Option T) (n+1) (fun y => (V y : ℂ) * D y f)]
            have hstep : ∀ y : CState C T, ∑ w, (V (y ++ [w]) : ℂ) * D (y ++ [w]) f =
              (V y : ℂ) * (∑ t, ((lamTok P (held y) t * P.s (heldToks y ++ [t]) /
                kfun P (heldToks y ++ [t]) : ℝ) : ℂ) * f y (some t)) +
              (V y : ℂ) * D y (fun y0 r =>
              (∑ d, ((if P.tok d ⊆ (heldToks y0 ++ r.toList).toFinset then
                  P.lam d / kfun P (heldToks y0 ++ r.toList) else 0 : ℝ) : ℂ) *
                r.elim (f (y0 ++ [(d, none)]) none)
                  (fun t => if t ∈ P.tok d then f (y0 ++ [(d, some t)]) none
                    else f (y0 ++ [(d, none)]) (some t))) +
              ∑ t, ((lamTok P (heldToks y0 ++ r.toList).toFinset t /
                  kfun P (heldToks y0 ++ r.toList ++ [t]) : ℝ) : ℂ) * f (y0 ++ [(c, some t)]) r) := by
              intro y
              by_cases hy : V y = 0
              · rw [Finset.sum_eq_zero fun w _ => by rw [hVz y w hy]; simp]
                rw [hy]; simp
              · exact D_S1 P c hS h2 hk D hD V hV0 hVn hVs y f hy
            rw [Finset.sum_congr rfl (fun y _ => hstep (List.ofFn y)), Finset.sum_add_distrib]
            have hFi : ∀ y r, (fun y0 r =>
              (∑ d, ((if P.tok d ⊆ (heldToks y0 ++ r.toList).toFinset then
                  P.lam d / kfun P (heldToks y0 ++ r.toList) else 0 : ℝ) : ℂ) *
                r.elim (f (y0 ++ [(d, none)]) none)
                  (fun t => if t ∈ P.tok d then f (y0 ++ [(d, some t)]) none
                    else f (y0 ++ [(d, none)]) (some t))) +
              ∑ t, ((lamTok P (heldToks y0 ++ r.toList).toFinset t /
                  kfun P (heldToks y0 ++ r.toList ++ [t]) : ℝ) : ℂ) * f (y0 ++ [(c, some t)]) r) (rho y) r = (fun y0 r =>
              (∑ d, ((if P.tok d ⊆ (heldToks y0 ++ r.toList).toFinset then
                  P.lam d / kfun P (heldToks y0 ++ r.toList) else 0 : ℝ) : ℂ) *
                r.elim (f (y0 ++ [(d, none)]) none)
                  (fun t => if t ∈ P.tok d then f (y0 ++ [(d, some t)]) none
                    else f (y0 ++ [(d, none)]) (some t))) +
              ∑ t, ((lamTok P (heldToks y0 ++ r.toList).toFinset t /
                  kfun P (heldToks y0 ++ r.toList ++ [t]) : ℝ) : ℂ) * f (y0 ++ [(c, some t)]) r) y r := by
              intro y r
              have hht : heldToks (rho y) = heldToks y := by
                rw [hrho]
                unfold heldToks
                rw [List.filterMap_map]
                rfl
              have happ : ∀ w q, f (rho y ++ [w]) q = f (y ++ [w]) q := by
                intro w q
                rw [← hf (rho y ++ [w]), ← hf (y ++ [w]), hrho, hrho, hrho]
                congr 1
                simp
                intro a b _
                cases b <;> simp
              simp only [hht, happ]
            rw [ih _ hFi]
            rw [E1 (C × Option T) n (fun y => (V y : ℂ) *
              (∑ t, ((lamTok P (held y) t * P.s (heldToks y ++ [t]) /
                kfun P (heldToks y ++ [t]) : ℝ) : ℂ) * f y (some t)))]
            rw [E1 (C × Option T) n (fun y => (V y : ℂ) * ((lamU P (held y) : ℂ) * f y none +
                ∑ t, (lamTok P (held y) t : ℂ) * f y (some t)))]
            rw [add_comm, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun y _ => ?_
            by_cases hy : V (List.ofFn y) = 0
            · have h0 : ∀ w, V (List.ofFn y ++ [w]) = 0 := fun w => hVz _ w hy
              simp only [h0, hy, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, add_zero]
            · exact D_S2 P c hS h1 h2 hk rho hrho V hV0 hVn hVs (List.ofFn y) f hf hy
        have FA {α : Type} (l : List α) (a : α) (Φ : Fin (l ++ [a]).length → ℂ) :
            ∏ j, Φ j = (∏ j : Fin l.length, Φ ⟨j.val, by have := j.2; rw [List.length_append]; omega⟩) * Φ ⟨l.length, by simp⟩ := by
          have h : l.length + 1 = (l ++ [a]).length := by simp
          rw [← (finCongr h).prod_comp, Fin.prod_univ_castSucc]
          rfl
        have FAr {α : Type} (l : List α) (a : α) (Φ : Fin (l ++ [a]).length → ℝ) :
            ∏ j, Φ j = (∏ j : Fin l.length, Φ ⟨j.val, by have := j.2; rw [List.length_append]; omega⟩) * Φ ⟨l.length, by simp⟩ := by
          have h : l.length + 1 = (l ++ [a]).length := by simp
          rw [← (finCongr h).prod_comp, Fin.prod_univ_castSucc]
          rfl
        have FpiLam (P : Params C T) (l : List T) (t : T) :
            piLam P (l ++ [t]) = piLam P l * lamTok P l.toFinset t := by
          unfold piLam
          rw [FAr]
          congr 1
          · refine Finset.prod_congr rfl fun j _ => ?_
            have := j.2
            simp [List.take_append_of_le_length, this.le, List.getElem_append_left]
          · simp
        have FpiK (P : Params C T) (l : List T) (t : T) :
            piK P (l ++ [t]) = piK P l * kfun P (l ++ [t]) := by
          unfold piK
          rw [FAr]
          congr 1
          · refine Finset.prod_congr rfl fun j _ => ?_
            have := j.2
            rw [List.take_append_of_le_length (by show j.val + 1 ≤ _; omega)]
          · rw [List.take_of_length_le (by simp)]
        have FrL (ρ : List T → ℂ) (x : List (T × ℕ)) (t : T) (n : ℕ) :
            ∏ j : Fin (x ++ [(t,n)]).length, ρ ((toks (x ++ [(t,n)])).take (j + 1)) ^ ((x ++ [(t,n)]).get j).2
            = (∏ j : Fin x.length, ρ ((toks x).take (j + 1)) ^ (x.get j).2) * ρ (toks x ++ [t]) ^ n := by
          rw [FA]
          congr 1
          · refine Finset.prod_congr rfl fun j _ => ?_
            have := j.2
            have e : toks (x ++ [(t,n)]) = toks x ++ [t] := by simp [toks]
            rw [e, List.take_append_of_le_length (by simp only [toks, List.length_map]; omega)]
            simp [List.getElem_append_left]
          · have e : toks (x ++ [(t,n)]) = toks x ++ [t] := by simp [toks]
            rw [e, List.take_of_length_le (by simp [toks])]
            simp
        have FmodLast (f : ℕ → ℕ) (x : List (T × ℕ)) (t : T) (n : ℕ) :
            modLast f (x ++ [(t,n)]) = x ++ [(t, f n)] := by
          induction x with
          | nil => rfl
          | cons p x ih =>
            cases x with
            | nil => rfl
            | cons q x => simp only [List.cons_append] at ih ⊢; simp [modLast, ih]
        have FkE (P : Params C T) (hS : P.Standing) (hk : KPos P) (c : C) (s : ℂ) (S : Finset T) (k : ℝ) :
            ∑ d : C, (if P.tok d ⊆ S then (P.lam d / k : ℂ) * (if d = c then (1 - s / (P.lam c : ℂ)) else 1) else 0)
             = ((lamU P S / k : ℝ) : ℂ) * (1 - s * (if P.tok c ⊆ S then 1 else 0) / (lamU P S : ℂ)) := by
          have hl : (P.lam c : ℂ) ≠ 0 := by exact_mod_cast (hS.1 c).ne'
          have h1 : ∀ d : C, (if P.tok d ⊆ S then (P.lam d / k : ℂ) * (if d = c then (1 - s / (P.lam c : ℂ)) else 1) else 0)
             = (if P.tok d ⊆ S then (P.lam d : ℂ) else 0) / k - (if d = c then (if P.tok c ⊆ S then s / k else 0) else 0) := by
            intro d
            by_cases hd : d = c
            · subst hd
              by_cases h : P.tok d ⊆ S
              · simp [h]; field_simp
              · simp [h]
            · by_cases h : P.tok d ⊆ S <;> simp [h, hd]
          simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
          rw [← Finset.sum_div]
          have h2 : ∑ d : C, (if P.tok d ⊆ S then (P.lam d : ℂ) else 0) = (lamU P S : ℂ) := by
            unfold lamU; rw [Finset.sum_filter]; push_cast [apply_ite]; rfl
          rw [h2]
          by_cases h : P.tok c ⊆ S
          · have hU : (lamU P S : ℂ) ≠ 0 := by
              have : P.lam c ≤ lamU P S := by
                unfold lamU
                exact Finset.single_le_sum (f := fun c => P.lam c) (fun i _ => (hS.1 i).le) (by simp [h])
              have := hS.1 c
              exact_mod_cast (by linarith : (0:ℝ) < lamU P S).ne'
            simp [h]; field_simp
          · simp [h]
        have FheldG (g : CState C T → List (T × ℕ)) (g0 : g [] = [])
           (gn : ∀ y d, g (y ++ [(d, none)]) = modLast (· + 1) (g y))
           (gs : ∀ y d t, g (y ++ [(d, some t)]) = g y ++ [(t, 0)]) : ∀ y, toks (g y) = heldToks y := by
          intro y
          induction y using List.reverseRecOn with
          | nil => simp [g0, toks, heldToks]
          | append_singleton y w ih =>
            obtain ⟨d, o⟩ := w
            cases o with
            | none =>
              rw [gn]
              have : toks (modLast (· + 1) (g y)) = toks (g y) := by
                rcases List.eq_nil_or_concat (g y) with h | ⟨l, ⟨t, n⟩, h⟩
                · rw [h]; rfl
                · rw [h, List.concat_eq_append, FmodLast]; simp [toks]
              rw [this, ih]; simp [heldToks]
            | some t => rw [gs]; simp [heldToks, toks] at ih ⊢; exact ih
        have Fmain (P : Params C T) (c : C) (hS : P.Standing) (hk : KPos P) (V : CState C T → ℝ) (hV0 : V [] = 1)
          (hVn : ∀ y d, V (y ++ [(d, none)]) =
            if P.tok d ⊆ held y then V y * P.lam d / kfun P (heldToks y) else 0)
          (hVs : ∀ y d t, V (y ++ [(d, some t)]) =
            if d = c then V y * lamTok P (held y) t / kfun P (heldToks y ++ [t]) else 0)
           (g : CState C T → List (T × ℕ)) (g0 : g [] = [])
           (gn : ∀ y d, g (y ++ [(d, none)]) = modLast (· + 1) (g y))
           (gs : ∀ y d t, g (y ++ [(d, some t)]) = g y ++ [(t, 0)]) (s : ℂ) (ρ : List T → ℂ)
           (hρ : ∀ l, ρ l = ((alpha P l : ℂ) *
                    (1 - s * (if P.tok c ⊆ l.toFinset then 1 else 0) /
                      (lamU P l.toFinset : ℂ)))) : ∀ (n : ℕ) (x : List (T × ℕ)),
             (∑ y : Fin n → C × Option T, if g (List.ofFn y) = x then (V (List.ofFn y) : ℂ) *
              (1 - s / (P.lam c : ℂ)) ^ ((List.ofFn y).count (c, none)) else 0) =
             if phi x = n then ((piLam P (toks x) : ℂ) / (piK P (toks x) : ℂ)) *
               ∏ j : Fin x.length, ρ ((toks x).take (j + 1)) ^ (x.get j).2 else 0 := by
          have hT := FheldG g g0 gn gs
          intro n
          induction n with
          | zero =>
            intro x
            rcases List.eq_nil_or_concat x with h | ⟨l, ⟨t, m⟩, h⟩
            · subst h
              have e : toks ([] : List (T × ℕ)) = [] := rfl
              rw [e]; simp [g0, hV0, phi, piLam, piK]
            · rw [h, List.concat_eq_append]
              have : ¬ phi (l ++ [(t,m)]) = 0 := by simp [phi]
              simp [g0, phi]
          | succ n ih =>
            intro x
            rw [E1 (C × Option T) n (fun y => if g y = x then (V y : ℂ) *
              (1 - s / (P.lam c : ℂ)) ^ (y.count (c, none)) else 0)]
            simp only [Fintype.sum_prod_type, Fintype.sum_option]
            rcases List.eq_nil_or_concat x with h | ⟨l, ⟨t, m⟩, h⟩
            · subst h
              have : ¬ phi ([] : List (T × ℕ)) = n + 1 := by simp [phi]
              rw [if_neg this]
              refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun d _ => ?_
              simp only [gs]
              rw [gn, hVn]
              have hh : g (List.ofFn y) = [] → held (List.ofFn y) = ∅ := by
                intro h; have := hT (List.ofFn y); rw [h] at this; unfold held; rw [← this]; rfl
              have hm : modLast (· + 1) (g (List.ofFn y)) = [] → g (List.ofFn y) = [] := by
                intro h
                rcases List.eq_nil_or_concat (g (List.ofFn y)) with h' | ⟨l, ⟨t, n⟩, h'⟩
                · exact h'
                · rw [h', List.concat_eq_append, FmodLast] at h; simp at h
              have hne : ¬ P.tok d ⊆ ∅ := by
                intro h; have := hS.2.1 d; rw [Finset.subset_empty.mp h] at this; simp at this
              by_cases h : modLast (· + 1) (g (List.ofFn y)) = []
              · simp [hh (hm h), hne]
              · simp [h]
            · rw [List.concat_eq_append] at h; subst h
              have htk : toks (l ++ [(t,m)]) = toks l ++ [t] := by simp [toks]
              have hph : phi (l ++ [(t,m)]) = phi l + 1 + m := by simp [phi]; ring
              rw [FrL, htk, FpiLam, FpiK, hph]
              cases m with
              | zero =>
                have key : ∀ y : CState C T, (∑ d : C, ((if g (y ++ [(d, none)]) = l ++ [(t, 0)] then
                      (V (y ++ [(d, none)]) : ℂ) * (1 - s / (P.lam c : ℂ)) ^ ((y ++ [(d, none)]).count (c, none)) else 0) +
                    ∑ u : T, if g (y ++ [(d, some u)]) = l ++ [(t, 0)] then
                      (V (y ++ [(d, some u)]) : ℂ) * (1 - s / (P.lam c : ℂ)) ^ ((y ++ [(d, some u)]).count (c, none)) else 0)) =
                    ((lamTok P (toks l).toFinset t : ℂ) / (kfun P (toks l ++ [t]) : ℂ)) *
                      (if g y = l then (V y : ℂ) * (1 - s / (P.lam c : ℂ)) ^ (y.count (c, none)) else 0) := by
                  intro y
                  have a1 : ∀ d, ¬ g (y ++ [(d, none)]) = l ++ [(t, 0)] := by
                    intro d h
                    rw [gn] at h
                    rcases List.eq_nil_or_concat (g y) with h' | ⟨l, ⟨t, n⟩, h'⟩
                    · rw [h'] at h; simp [modLast] at h
                    · rw [h', List.concat_eq_append, FmodLast] at h
                      have := List.append_inj_right' h rfl
                      simp at this
                  simp only [a1, if_false, zero_add, gs]
                  have a2 : ∀ u, (g y ++ [(u, 0)] = l ++ [(t, 0)]) ↔ (u = t ∧ g y = l) := by
                    intro u
                    constructor
                    · intro h
                      exact ⟨by simpa using List.append_inj_right' h rfl, List.append_inj_left' h rfl⟩
                    · rintro ⟨rfl, h⟩; rw [h]
                  simp only [a2]
                  by_cases hy : g y = l
                  · have hy' : heldToks y = toks l := by rw [← hT y, hy]
                    simp only [hy, and_true, Finset.sum_ite_eq', Finset.mem_univ, if_true, hVs, List.count_append]
                    simp only [held, hy']
                    rw [Finset.sum_eq_single c]
                    · simp; ring
                    · intro d _ hd; simp [hd]
                    · simp
                  · simp [hy]
                rw [Finset.sum_congr rfl (fun y _ => key (List.ofFn y)), ← Finset.mul_sum, ih l]
                by_cases hp : phi l = n
                · simp [hp]; ring
                · simp [hp]
              | succ m =>
                have key : ∀ y : CState C T, (∑ d : C, ((if g (y ++ [(d, none)]) = l ++ [(t, m+1)] then
                      (V (y ++ [(d, none)]) : ℂ) * (1 - s / (P.lam c : ℂ)) ^ ((y ++ [(d, none)]).count (c, none)) else 0) +
                    ∑ u : T, if g (y ++ [(d, some u)]) = l ++ [(t, m+1)] then
                      (V (y ++ [(d, some u)]) : ℂ) * (1 - s / (P.lam c : ℂ)) ^ ((y ++ [(d, some u)]).count (c, none)) else 0)) =
                    ρ (toks l ++ [t]) *
                      (if g y = l ++ [(t,m)] then (V y : ℂ) * (1 - s / (P.lam c : ℂ)) ^ (y.count (c, none)) else 0) := by
                  intro y
                  have a1 : ∀ d u, ¬ g (y ++ [(d, some u)]) = l ++ [(t, m+1)] := by
                    intro d u h
                    rw [gs] at h
                    have := List.append_inj_right' h rfl
                    simp at this
                  simp only [a1, if_false, Finset.sum_const_zero, add_zero, gn]
                  have a2 : (modLast (· + 1) (g y) = l ++ [(t, m+1)]) ↔ (g y = l ++ [(t,m)]) := by
                    constructor
                    · intro h
                      rcases List.eq_nil_or_concat (g y) with h' | ⟨l', ⟨t', n'⟩, h'⟩
                      · rw [h'] at h; simp [modLast] at h
                      · rw [List.concat_eq_append] at h'
                        rw [h', FmodLast] at h
                        have b1 := List.append_inj_right' h rfl
                        have b2 := List.append_inj_left' h rfl
                        simp at b1
                        rw [h', b2, b1.1, b1.2]
                    · intro h; rw [h, FmodLast]
                  simp only [a2]
                  by_cases hy : g y = l ++ [(t,m)]
                  · have hy' : heldToks y = toks l ++ [t] := by rw [← hT y, hy, ]; simp [toks]
                    simp only [hy, if_true, hVn, List.count_append]
                    simp only [held, hy']
                    rw [hρ, alpha, ← FkE P hS hk c s, Finset.sum_mul]
                    refine Finset.sum_congr rfl fun d _ => ?_
                    by_cases hd : d = c
                    · subst hd
                      by_cases h : P.tok d ⊆ (toks l ++ [t]).toFinset
                      · simp only [h, if_true]; simp [pow_succ]; ring
                      · simp only [h, if_false]; simp
                    · by_cases h : P.tok d ⊆ (toks l ++ [t]).toFinset
                      · simp only [h, if_true]; simp [hd]; ring
                      · simp only [h, if_false]; simp
                  · simp [hy]
                rw [Finset.sum_congr rfl (fun y _ => key (List.ofFn y)), ← Finset.mul_sum, ih (l ++ [(t,m)])]
                rw [FrL, show toks (l ++ [(t,m)]) = toks l ++ [t] by simp [toks], FpiLam, FpiK,
                  show phi (l ++ [(t,m)]) = phi l + 1 + m by simp [phi]; ring]
                by_cases hp : phi l + 1 + m = n
                · rw [if_pos hp, if_pos (by omega)]; ring
                · rw [if_neg hp, if_neg (by omega)]; ring
        have M6 (P : Params C T) (c : C) (hS : P.Standing) (hk : KPos P)
          (V : CState C T → ℝ) (hV0 : V [] = 1)
          (hVn : ∀ y d, V (y ++ [(d, none)]) =
            if P.tok d ⊆ held y then V y * P.lam d / kfun P (heldToks y) else 0)
          (hVs : ∀ y d t, V (y ++ [(d, some t)]) =
            if d = c then V y * lamTok P (held y) t / kfun P (heldToks y ++ [t]) else 0) :
          ∀ (s : ℂ) (n : ℕ), HasSum (fun x : State T => if phi x.1 = n then
              ((piLam P (toks x.1) : ℂ) / (piK P (toks x.1) : ℂ)) * ∏ j : Fin x.1.length,
                  ((alpha P ((toks x.1).take (j + 1)) : ℂ) *
                    (1 - s * (if P.tok c ⊆ ((toks x.1).take (j + 1)).toFinset then 1 else 0) /
                      (lamU P ((toks x.1).take (j + 1)).toFinset : ℂ))) ^ (x.1.get j).2 else 0)
            (∑ y : Fin n → C × Option T, (V (List.ofFn y) : ℂ) *
              (1 - s / (P.lam c : ℂ)) ^ ((List.ofFn y).count (c, none))) := by

          intro s n
          obtain ⟨g, g0, gn, gs⟩ : ∃ g : CState C T → List (T × ℕ), g [] = [] ∧
              (∀ y d, g (y ++ [(d, none)]) = modLast (· + 1) (g y)) ∧
              (∀ y d t, g (y ++ [(d, some t)]) = g y ++ [(t, 0)]) :=
            ⟨fun y => y.foldl (fun acc p => p.2.elim (modLast (· + 1) acc) (fun t => acc ++ [(t, 0)])) [],
              rfl, fun y d => by simp [List.foldl_append], fun y d t => by simp [List.foldl_append]⟩
          have hT := FheldG g g0 gn gs
          have hm := Fmain P c hS hk V hV0 hVn hVs g g0 gn gs s _ (fun l => rfl) n
          simp only [← hm]
          refine hasSum_sum fun y _ => ?_
          by_cases hV : V (List.ofFn y) = 0
          · simp only [hV]; simp
          · have hnd := (M0 P c hS V hV0 hVn hVs _ hV).1
            rw [← hT] at hnd
            have := hasSum_ite_eq (⟨g (List.ofFn y), hnd⟩ : State T) ((V (List.ofFn y) : ℂ) *
              (1 - s / (P.lam c : ℂ)) ^ ((List.ofFn y).count (c, none)))
            convert this using 2 with x
            have e : (x = (⟨g (List.ofFn y), hnd⟩ : State T)) ↔ (g (List.ofFn y) = x.1) := by
              rw [Subtype.ext_iff]; exact eq_comm
            simp only [e]
        have BT1 : ∀ (S : Type) [DecidableEq S] (L : List (S × ℝ)) (φ : S → ℂ),
            HasSum (fun b => ((((L.filter (fun a => a.1 = b)).map Prod.snd).sum : ℝ) : ℂ) * φ b)
              ((L.map fun a => (a.2 : ℂ) * φ a.1).sum) := by
          intro S _ L φ
          induction L with
          | nil => simpa using (hasSum_zero : HasSum (fun _ : S => (0:ℂ)) 0)
          | cons a L ih =>
            have h1 : HasSum (fun b => if b = a.1 then (a.2 : ℂ) * φ a.1 else 0) ((a.2 : ℂ) * φ a.1) :=
              hasSum_ite_eq a.1 _
            have := h1.add ih
            simp only [List.map_cons, List.sum_cons]
            refine this.congr_fun ?_ |> fun h => h
            intro b
            by_cases hb : a.1 = b
            · subst hb; simp [add_mul]
            · have hb' : ¬ b = a.1 := fun h => hb h.symm
              simp [hb, hb']
        have BT2 (P : Params C T) : ∀ (t : T) (l : CState C T), (passToken P t l).map Prod.fst = l.map Prod.fst := by
          intro t l
          induction l with
          | nil => rfl
          | cons a l ih =>
            obtain ⟨d, o⟩ := a
            cases o with
            | none =>
              by_cases h : t ∈ P.tok d <;> simp [passToken, h, ih]
            | some u => simp [passToken, ih]
        have BT3 (P : Params C T) : ∀ (t : T) (a b : CState C T), (∀ d, (d, none) ∈ a → t ∉ P.tok d) →
            passToken P t (a ++ b) = a ++ passToken P t b := by
          intro t a b
          induction a with
          | nil => intro _; rfl
          | cons x a ih =>
            intro h
            obtain ⟨d, o⟩ := x
            have ih' := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
            cases o with
            | none =>
              have h' : t ∉ P.tok d := h d (by simp)
              simp [passToken, h', ih']
            | some u => simp [passToken, ih']
        have BT4 (P : Params C T) : ∀ (t : T) (a b : CState C T), (∃ d, (d, none) ∈ a ∧ t ∈ P.tok d) →
            passToken P t (a ++ b) = passToken P t a ++ b := by
          intro t a b
          induction a with
          | nil => rintro ⟨d, hd, _⟩; simp at hd
          | cons x a ih =>
            rintro ⟨d', hd', ht'⟩
            obtain ⟨d, o⟩ := x
            cases o with
            | none =>
              by_cases h : t ∈ P.tok d
              · simp [passToken, h]
              · have : (d', (none : Option T)) ∈ a := by
                  rcases List.mem_cons.1 hd' with h2 | h2
                  · simp at h2; subst h2; exact absurd ht' h
                  · exact h2
                simp [passToken, h, ih ⟨d', this, ht'⟩]
            | some u =>
              have : (d', (none : Option T)) ∈ a := by
                  rcases List.mem_cons.1 hd' with h2 | h2
                  · simp at h2
                  · exact h2
              simp [passToken, ih ⟨d', this, ht'⟩]
        have BT5 (P : Params C T) : ∀ (y : CState C T) (a : CState C T × Option ℕ × ℝ), a ∈ ctrans P y →
            (∃ w, a.1 = y ++ [w] ∧ a.2.1 = none) ∨
            (∃ i, ∃ h : i < y.length, ∃ t, (y[i]'h).2 = some t ∧ a.1 = passToken P t (y.eraseIdx i) ∧
              a.2.1 = some i) := by
          intro y a ha
          unfold ctrans at ha
          simp only [List.mem_append, List.mem_flatMap] at ha
          rcases ha with ⟨d, _, hd⟩ | ⟨i, _, hi⟩
          · left
            split_ifs at hd with h
            · simp at hd; subst hd; exact ⟨_, rfl, rfl⟩
            · simp only [List.mem_map] at hd
              obtain ⟨t, _, rfl⟩ := hd
              exact ⟨_, rfl, rfl⟩
          · right
            cases ho : (y.get i).2 with
            | none => rw [ho] at hi; simp at hi
            | some t =>
              rw [ho] at hi
              simp at hi
              subst hi
              exact ⟨i, i.2, t, by simpa using ho, rfl, rfl⟩
        have BT6 (P : Params C T) : ∀ (y : CState C T) (φ : CState C T → Option ℕ → ℂ) (b : ℂ),
            (∀ w, φ (y ++ [w]) none = b) →
            ((ctrans P y).map fun a => (a.2.2 : ℂ) * (φ a.1 a.2.1 - b)).sum =
            ∑ i ∈ range y.length, ((y[i]?).bind Prod.snd).elim 0 (fun t =>
              ((P.eta y.length * P.s (heldToks (y.take (i+1))) : ℝ) : ℂ) *
                (φ (passToken P t (y.eraseIdx i)) (some i) - b)) := by
          intro y φ b hb
          unfold ctrans
          simp only [List.map_append, List.sum_append, List.map_flatMap]
          have hz : ((univ : Finset C).toList.flatMap fun d => List.map (fun a : CState C T × Option ℕ × ℝ => (a.2.2 : ℂ) * (φ a.1 a.2.1 - b))
              (if P.tok d ⊆ held y then [(y ++ [(d, none)], none, P.lam d)]
                else (P.tok d \ held y).toList.map fun t => (y ++ [(d, some t)], none, P.lam d * P.assign d (held y) t))).sum = 0 := by
            apply List.sum_eq_zero
            intro x hx
            simp only [List.mem_flatMap] at hx
            obtain ⟨d, _, hd⟩ := hx
            split_ifs at hd with h
            · simp [hb] at hd; exact hd
            · simp only [List.map_map, List.mem_map] at hd
              obtain ⟨t, _, rfl⟩ := hd
              simp [hb]
          rw [hz, zero_add, Finset.sum_range]
          have hfm : ∀ (l : List (Fin y.length)) (f : Fin y.length → List ℂ),
              (l.flatMap f).sum = (l.map fun i => (f i).sum).sum := by
            intro l f
            induction l with
            | nil => rfl
            | cons x l ih => simp [List.flatMap_cons, ih]
          rw [hfm, Fin.sum_univ_def]
          congr 1
          apply List.map_congr_left
          intro i _
          have hgi : y[i.val]? = some (y.get i) := by simp
          rw [hgi]
          rcases hy : y.get i with ⟨d, o⟩
          cases o with
          | none => simp
          | some t =>
            have hdr : depRate P y i.val = P.eta y.length * P.s (heldToks (y.take (i.val+1))) := by
              unfold depRate; rw [hgi, hy]
            simp [hdr]
        have BT8 (P : Params C T) : ∃ K : ℝ, ∀ l : List T, l.Nodup → kfun P l ≤ K := by
          have hfin : {l : List T | l.Nodup}.Finite := by
            apply (List.finite_length_le T (Fintype.card T)).subset
            intro l hl
            exact List.Nodup.length_le_card hl
          obtain ⟨K, hK⟩ := (hfin.image (kfun P)).bddAbove
          exact ⟨K, fun l hl => hK ⟨l, hl, rfl⟩⟩
        have BT9 (P : Params C T) (hS : P.Standing) : ∀ y : CState C T,
            ((ctrans P y).map fun a => ((a.2.2 : ℝ) : ℂ)).sum = ((∑ d, P.lam d + P.eta y.length * kfun P (heldToks y) : ℝ) : ℂ) := by
          intro y
          obtain ⟨D, hD⟩ : ∃ D : CState C T → (CState C T → Option T → ℂ) → ℂ, ∀ y f, D y f = ∑ i : Fin y.length, ((y.get i).2).elim 0 (fun t =>
            (P.s (heldToks (y.take (i.val+1))) : ℂ) * f (passToken P t (y.eraseIdx i.val))
              (if t ∈ held (passToken P t (y.eraseIdx i.val)) then none else some t)) := ⟨_, fun _ _ => rfl⟩
          have h := M3a P D hD y (fun _ => 1)
          simp only [mul_one] at h
          rw [h, M1c P D hD]
          push_cast
          rw [mul_one]
          congr 1
          apply Finset.sum_congr rfl
          intro d _
          split_ifs with hd
          · rfl
          · rw [← Finset.mul_sum]
            have hne : (P.tok d \ held y).Nonempty := Finset.sdiff_nonempty.2 hd
            have := hS.2.2.2.2.1 d (held y) hne
            rw [← Complex.ofReal_sum, this]; simp
        have BT10 (P : Params C T) : ∀ (u : CState C T) (w : CState C T) i, i < u.length →
            heldToks ((u ++ w).take (i+1)) = heldToks (u.take (i+1)) := by
          intro u w i hi
          rw [List.take_append_of_le_length (by omega)]
        have BT11 (P : Params C T) (c : C) : ∀ (u v : CState C T) (j : ℕ) (hj : j < v.length) (t : T),
            Valid P (u ++ (c, none) :: v) → (v[j]'hj).2 = some t →
            passToken P t ((u ++ (c, none) :: v).eraseIdx (u.length + 1 + j)) =
              u ++ (c, none) :: passToken P t (v.eraseIdx j) := by
          intro u v j hj t hV ht
          have e1 : (u ++ (c, none) :: v).eraseIdx (u.length + 1 + j) = (u ++ [(c, none)]) ++ v.eraseIdx j := by
            rw [List.eraseIdx_append_of_length_le (by omega)]
            have : u.length + 1 + j - u.length = j + 1 := by omega
            rw [this]; simp
          have hlast : u ++ (c, none) :: v = (u ++ [(c, none)]) ++ v := by simp
          have hnd : (heldToks (u ++ [(c, none)]) ++ heldToks v).Nodup := by
            have := hV.1
            rw [hlast] at this
            simpa [heldToks, List.filterMap_append] using this
          have htv : t ∈ heldToks v := by
            simp only [heldToks, List.mem_filterMap]
            exact ⟨v[j], List.getElem_mem hj, ht⟩
          have htu : t ∉ heldToks (u ++ [(c, none)]) := by
            intro h
            exact (List.disjoint_of_nodup_append hnd) h htv
          rw [e1, BT3]
          · simp
          · intro d hd htd
            obtain ⟨k, hk, hke⟩ := List.getElem_of_mem hd
            have hk2 : k < (u ++ (c, none) :: v).length := by simp at hk ⊢; omega
            have e2 : (u ++ (c, none) :: v)[k]'hk2 = (d, none) := by
              rw [← hke]
              simp only [hlast]
              rw [List.getElem_append_left hk]
            have h3 := hV.2.2 k hk2 (by rw [e2])
            rw [e2] at h3
            have h4 := h3 htd
            rw [hlast, List.take_append_of_le_length (by omega)] at h4
            apply htu
            simp only [held, heldToks, List.mem_toFinset, List.mem_filterMap] at h4 ⊢
            obtain ⟨a, ha, ha2⟩ := h4
            exact ⟨a, List.mem_of_mem_take ha, ha2⟩
        have BT12 (P : Params C T) (c : C) (F : CState C T → ℂ) (hF1 : ∀ y, ¬ P.tok c ⊆ held y → F y = 1)
           (g : TState C T → ℂ)
           (hg : ∀ u x v, g (u ++ x :: v, some u.length) = if x.2.isSome then 1 else F u) :
           ∀ (u v : CState C T) (i : ℕ) (hi : i < u.length) (t : T),
            Valid P (u ++ (c, none) :: v) → (u[i]'hi).2 = some t →
            g (passToken P t ((u ++ (c, none) :: v).eraseIdx i), some (u.length - 1)) =
              F (passToken P t (u.eraseIdx i)) := by
          intro u v i hi t hV ht
          have e1 : (u ++ (c, none) :: v).eraseIdx i = u.eraseIdx i ++ (c, none) :: v := by
            rw [List.eraseIdx_append_of_lt_length hi]
          have hlen : (u.eraseIdx i).length = u.length - 1 := List.length_eraseIdx_of_lt hi
          rw [e1]
          by_cases hacc : ∃ d, (d, (none : Option T)) ∈ u.eraseIdx i ∧ t ∈ P.tok d
          · rw [BT4 P t _ _ hacc]
            have hl : (passToken P t (u.eraseIdx i)).length = u.length - 1 := by
              rw [← hlen, ← List.length_map (f := Prod.fst), BT2, List.length_map]
            rw [← hl, hg]; simp
          · push_neg at hacc
            rw [BT3 P t _ _ hacc]
            have h0 : passToken P t (u.eraseIdx i) = u.eraseIdx i := by
              have := BT3 P t (u.eraseIdx i) [] hacc
              simpa [passToken] using this
            rw [h0, ← hlen]
            by_cases htc : t ∈ P.tok c
            · simp only [passToken, htc, if_true]
              rw [hg, hF1]
              · simp
              · intro hsub
                have hmem := hsub htc
                have hnd : (heldToks u).Nodup := by
                  have := hV.1
                  rw [heldToks, List.filterMap_append] at this
                  exact (List.nodup_append.1 this).1
                have hsplit : u = u.take i ++ u[i] :: u.drop (i+1) := by
                  simp
                have her : u.eraseIdx i = u.take i ++ u.drop (i+1) := List.eraseIdx_eq_take_drop_succ u i
                rw [her] at hmem
                rw [hsplit] at hnd
                simp only [held, heldToks, List.filterMap_append, List.mem_toFinset, List.mem_append] at hmem
                simp only [heldToks, List.filterMap_append, List.filterMap_cons, ht] at hnd
                rw [List.nodup_middle] at hnd
                have := (List.nodup_cons.1 hnd).1
                simp only [List.mem_append] at this
                exact this hmem
            · simp only [passToken, htc, if_false]
              rw [hg]; simp
        have BT13 (P : Params C T) (c : C) : ∀ z : TState C T, (Valid P z.1 ∧ ∀ p, z.2 = some p → ∃ h : p < z.1.length, (z.1[p]'h).1 = c) →
            tokenTaken z = false → ∃ u v, z = (u ++ (c, none) :: v, some u.length) := by
          rintro ⟨y, o⟩ ⟨hV, hp⟩ hA
          cases o with
          | none => simp [tokenTaken] at hA
          | some p =>
            obtain ⟨h, hc⟩ := hp p rfl
            simp only at h hc
            have hn : (y[p]'h).2 = none := by
              simp [tokenTaken, List.getElem?_eq_getElem h] at hA
              exact hA
            have hx : y[p]'h = (c, none) := Prod.ext hc hn
            refine ⟨y.take p, y.drop (p+1), ?_⟩
            rw [← hx]
            have : (y.take p).length = p := by simp; omega
            rw [this]
            simp
        have BT14 (P : Params C T) (c : C) (hS : P.Standing) (hk : KPos P) (D : CState C T → (CState C T → Option T → ℂ) → ℂ)
          (hD : ∀ y f, D y f = ∑ i : Fin y.length, ((y.get i).2).elim 0 (fun t =>
            (P.s (heldToks (y.take (i.val+1))) : ℂ) * f (passToken P t (y.eraseIdx i.val))
              (if t ∈ held (passToken P t (y.eraseIdx i.val)) then none else some t)))
          (s : ℂ) (e : ℝ)
          (he : ∀ j, (P.tok c).card + 1 ≤ j → P.eta j = e)
          (F : CState C T → ℂ) (hF1 : ∀ y, ¬ P.tok c ⊆ held y → F y = 1)
          (hF2 : ∀ y, P.tok c ⊆ held y → (s + e * (kfun P (heldToks y) : ℂ)) * F y =
            e * D y (fun y0 _ => F y0))
          (g : TState C T → ℂ)
          (hg : ∀ u x v, g (u ++ x :: v, some u.length) = if x.2.isSome then 1 else F u)
          (lab : ℕ → Option ℕ → Option ℕ) (hl0 : ∀ p, lab p none = some p)
          (hl1 : ∀ p i, lab p (some i) = if i = p then none else if i < p then some (p - 1) else some p) :
          ∀ u v, Valid P (u ++ (c, none) :: v) →
           ((ctrans P (u ++ (c, none) :: v)).map fun a => (a.2.2 : ℂ) * (g (a.1, lab u.length a.2.1) - F u)).sum = s * F u := by
          intro u v hV
          have hsub : P.tok c ⊆ held u := by
            have := hV.2.2 u.length (by simp) (by simp)
            simpa using this
          have hcard : (P.tok c).card ≤ u.length := by
            calc (P.tok c).card ≤ (held u).card := Finset.card_le_card hsub
              _ ≤ (heldToks u).length := List.toFinset_card_le _
              _ ≤ u.length := List.length_filterMap_le _ _
          rw [BT6 P (u ++ (c, none) :: v) (fun x l => g (x, lab u.length l)) (F u)]
          swap
          · intro w
            simp only [hl0]
            rw [List.append_assoc, List.cons_append, hg]; simp
          have hlen : (u ++ (c, none) :: v).length = u.length + (1 + v.length) := by simp; omega
          have heta : P.eta (u ++ (c, none) :: v).length = e := by
            apply he; rw [hlen]; omega
          rw [heta, hlen, Finset.sum_range_add, Finset.sum_range_add]
          have hz2 : ∑ x ∈ range v.length, (((u ++ (c, none) :: v)[u.length + (1 + x)]?).bind Prod.snd).elim 0 (fun t =>
              ((e * P.s (heldToks ((u ++ (c, none) :: v).take (u.length + (1 + x)+1))) : ℝ) : ℂ) *
                (g (passToken P t ((u ++ (c, none) :: v).eraseIdx (u.length + (1 + x))), lab u.length (some (u.length + (1 + x)))) - F u)) = 0 := by
            apply Finset.sum_eq_zero
            intro j hj
            rw [Finset.mem_range] at hj
            have hgj : (u ++ (c, none) :: v)[u.length + (1 + j)]? = some v[j] := by
              rw [List.getElem?_append_right (by omega)]
              have : u.length + (1 + j) - u.length = j + 1 := by omega
              rw [this]; simp [hj]
            rw [hgj]
            simp only [Option.bind_some]
            cases ht : (v[j]).2 with
            | none => rfl
            | some t =>
              simp only [Option.elim_some]
              have h11 := BT11 P c u v j hj t hV ht
              rw [← add_assoc, h11, hl1, if_neg (by omega), if_neg (by omega), hg]
              simp
          rw [hz2]
          have hz1 : ∑ x ∈ range 1, (((u ++ (c, none) :: v)[u.length + x]?).bind Prod.snd).elim 0 (fun t =>
              ((e * P.s (heldToks ((u ++ (c, none) :: v).take (u.length + x+1))) : ℝ) : ℂ) *
                (g (passToken P t ((u ++ (c, none) :: v).eraseIdx (u.length + x)), lab u.length (some (u.length + x))) - F u)) = 0 := by
            simp
          rw [hz1, add_zero, add_zero]
          have h2 := hF2 u hsub
          have h3 := M1c P D hD u (F u)
          have h4 : s * F u = e * (D u (fun y0 _ => F y0) - D u (fun _ _ => F u)) := by
            rw [h3, mul_sub, ← h2]; ring
          rw [h4, hD, hD, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_range]
          apply Finset.sum_congr rfl
          intro i _
          have hgi : (u ++ (c, none) :: v)[i.val]? = some (u.get i) := by
            rw [List.getElem?_append_left i.2]; simp
          rw [hgi]
          simp only [Option.bind_some]
          cases ht : (u.get i).2 with
          | none => simp
          | some t =>
            simp only [Option.elim_some]
            have h12 := BT12 P c F hF1 g hg u v i.val i.2 t hV (by simpa using ht)
            rw [hl1, if_neg (by omega), if_pos i.2, h12, BT10 P u _ _ i.2]
            push_cast; ring
        have M4 (P : Params C T) (c : C) (hS : P.Standing) (hk : KPos P) (D : CState C T → (CState C T → Option T → ℂ) → ℂ)
          (hD : ∀ y f, D y f = ∑ i : Fin y.length, ((y.get i).2).elim 0 (fun t =>
            (P.s (heldToks (y.take (i.val+1))) : ℂ) * f (passToken P t (y.eraseIdx i.val))
              (if t ∈ held (passToken P t (y.eraseIdx i.val)) then none else some t)))
          (s : ℂ) (hs : 0 < s.re) (e : ℝ) (he0 : 0 < e)
          (he : ∀ j, (P.tok c).card + 1 ≤ j → P.eta j = e)
          (F : CState C T → ℂ) (hF1 : ∀ y, ¬ P.tok c ⊆ held y → F y = 1)
          (hF2 : ∀ y, P.tok c ⊆ held y → (s + e * (kfun P (heldToks y) : ℂ)) * F y =
            e * D y (fun y0 _ => F y0))
          (hFb : ∀ y, ‖F y‖ ≤ 1) :
          ∀ y, Valid P y → ((arrivalStarts P c y).map fun a =>
            (a.2 : ℂ) * hitLST (trate P) tokenTaken s a.1).sum = F y := by
          obtain ⟨lab, hl0, hl1⟩ : ∃ lab : ℕ → Option ℕ → Option ℕ, (∀ p, lab p none = some p) ∧
            (∀ p i, lab p (some i) = if i = p then none else if i < p then some (p - 1) else some p) :=
            ⟨fun p l => l.elim (some p) (fun i => if i = p then none else if i < p then some (p - 1) else some p),
              fun _ => rfl, fun _ _ => rfl⟩
          obtain ⟨g, hgd⟩ : ∃ g : TState C T → ℂ, ∀ z, g z = if tokenTaken z = true then 1 else z.2.elim 1 (fun p => F (z.1.take p)) :=
            ⟨_, fun _ => rfl⟩
          have hg : ∀ u x v, g (u ++ x :: v, some u.length) = if x.2.isSome then 1 else F u := by
            intro u x v
            rw [hgd]
            simp [tokenTaken]
          have htt : ∀ y p, ttrans P (y, some p) = (ctrans P y).map (fun a => ((a.1, lab p a.2.1), a.2.2)) := by
            intro y p
            simp only [ttrans]
            apply List.map_congr_left
            intro a _
            rcases a with ⟨a1, a2 | i, a3⟩
            · simp [hl0]
            · simp [hl1]
          have hsumT : ∀ y p (φ : TState C T → ℂ), HasSum (fun b => (trate P (y, some p) b : ℂ) * φ b)
              (((ctrans P y).map fun a => (a.2.2 : ℂ) * φ (a.1, lab p a.2.1)).sum) := by
            intro y p φ
            have h1 := BT1 (TState C T) (ttrans P (y, some p)) φ
            have h2 : ((ttrans P (y, some p)).map fun a => (a.2 : ℂ) * φ a.1).sum =
                ((ctrans P y).map fun a => (a.2.2 : ℂ) * φ (a.1, lab p a.2.1)).sum := by
              rw [htt, List.map_map]; rfl
            rw [h2] at h1
            exact h1
          have htot : ∀ y p, ∑' b, trate P (y, some p) b = ∑ d, P.lam d + P.eta y.length * kfun P (heldToks y) := by
            intro y p
            have h := hsumT y p (fun _ => 1)
            simp only [mul_one] at h
            rw [BT9 P hS] at h
            have h' := h
            rw [Complex.hasSum_ofReal] at h'
            exact h'.tsum_eq
          have hmemT : ∀ y p b, trate P (y, some p) b ≠ 0 → ∃ a ∈ ctrans P y, (a.1, lab p a.2.1) = b := by
            intro y p b hb
            by_contra hcon
            push_neg at hcon
            apply hb
            unfold trate
            rw [htt]
            have : (List.map (fun a : CState C T × Option ℕ × ℝ => ((a.1, lab p a.2.1), a.2.2)) (ctrans P y)).filter (fun a => a.1 = b) = [] := by
              rw [List.filter_eq_nil_iff]
              intro a ha
              obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha
              simpa using hcon a' ha'
            rw [this]; rfl
          have hctnn : ∀ y, ∀ a ∈ ctrans P y, 0 ≤ a.2.2 := by
            intro y a ha
            unfold ctrans at ha
            simp only [List.mem_append, List.mem_flatMap] at ha
            rcases ha with ⟨d, _, hd⟩ | ⟨i, _, hi⟩
            · split_ifs at hd with h
              · simp at hd; subst hd; exact (hS.1 d).le
              · simp only [List.mem_map] at hd
                obtain ⟨t, _, rfl⟩ := hd
                exact mul_nonneg (hS.1 d).le (hS.2.2.1 _ _ _)
            · cases ho : (y.get i).2 with
              | none => rw [ho] at hi; simp at hi
              | some t =>
                rw [ho] at hi
                simp at hi
                subst hi
                have hgi : y[i.val]? = some (y.get i) := by simp
                have hyi : y.get i = ((y.get i).1, some t) := Prod.ext rfl ho
                have hdr : depRate P y i.val = P.eta y.length * P.s (heldToks (y.take (i.val+1))) := by
                  unfold depRate; rw [hgi, hyi]
                simp only [hdr]
                exact mul_nonneg (hS.2.2.2.2.2.2 _ (by have := i.2; omega)).le (hS.2.2.2.2.2.1 _)
          have hnn : ∀ z z', 0 ≤ trate P z z' := by
            rintro ⟨y, o⟩ z'
            cases o with
            | none => simp [trate, ttrans]
            | some p =>
              unfold trate
              rw [htt]
              apply List.sum_nonneg
              intro x hx
              simp only [List.mem_map, List.mem_filter] at hx
              obtain ⟨a, ⟨⟨a', ha', rfl⟩, _⟩, rfl⟩ := hx
              exact hctnn y a' ha'
          obtain ⟨K, hK⟩ := BT8 P
          have key := G1 (TState C T) (trate P) tokenTaken s g
            (fun z => Valid P z.1 ∧ ∀ p, z.2 = some p → ∃ h : p < z.1.length, (z.1[p]'h).1 = c)
            (∑ d, P.lam d + e * K) hs hnn
            (by intro z _ hA; rw [hgd, if_pos hA])
            (by
              intro z; rw [hgd]
              split_ifs
              · simp
              · cases z.2 with
                | none => simp
                | some p => simpa using hFb _)
            (by
              intro z hI hA
              obtain ⟨u, v, rfl⟩ := BT13 P c z hI hA
              apply ((ctrans P (u ++ (c, none) :: v)).map (fun a => (a.1, lab u.length a.2.1))).finite_toSet.subset
              intro b hb
              obtain ⟨a, ha, hab⟩ := hmemT _ _ b hb
              exact List.mem_map.2 ⟨a, ha, hab⟩)
            (by
              intro z hI hA
              obtain ⟨u, v, rfl⟩ := BT13 P c z hI hA
              rw [htot]
              have hsub : P.tok c ⊆ held u := by
                have := hI.1.2.2 u.length (by simp) (by simp)
                simpa using this
              have hcard : (P.tok c).card ≤ u.length := by
                calc (P.tok c).card ≤ (held u).card := Finset.card_le_card hsub
                  _ ≤ (heldToks u).length := List.toFinset_card_le _
                  _ ≤ u.length := List.length_filterMap_le _ _
              rw [he _ (by simp; omega)]
              have := hK _ hI.1.1
              gcongr)
            (by
              intro z hI hA z' hz'
              obtain ⟨u, v, rfl⟩ := BT13 P c z hI hA
              obtain ⟨a, ha, rfl⟩ := hmemT _ _ z' hz'
              refine ⟨M3b P _ hI.1 a ha, ?_⟩
              intro p hp
              simp only at hp ⊢
              have hgetc : ∀ (l : CState C T) k (hk : k < l.length), l.map Prod.fst = l.map Prod.fst →
                  (l[k]'hk).1 = (l.map Prod.fst)[k]'(by simpa using hk) := by intros; simp
              rcases BT5 P _ a ha with ⟨w, hw, hn⟩ | ⟨i, hi, t, hit, hpt, hlb⟩
              · rw [hn, hl0] at hp
                obtain rfl := Option.some.inj hp
                refine ⟨by rw [hw]; simp, ?_⟩
                have : a.1[u.length]? = some (c, none) := by rw [hw]; simp
                rw [List.getElem?_eq_some_iff] at this
                obtain ⟨_, h⟩ := this
                rw [h]
              · have hmap : a.1.map Prod.fst = ((u ++ (c, none) :: v).map Prod.fst).eraseIdx i := by
                  rw [hpt, BT2, List.eraseIdx_map]
                have hmc : ((u ++ (c, (none : Option T)) :: v).map Prod.fst)[u.length]? = some c := by simp
                have hgoal : (a.1.map Prod.fst)[p]? = some c := by
                  rw [hmap, List.getElem?_eraseIdx]
                  rw [hlb, hl1] at hp
                  split_ifs at hp with h1 h2
                  · obtain rfl := Option.some.inj hp
                    rw [if_neg (by omega)]
                    have : u.length - 1 + 1 = u.length := by omega
                    rw [this]; exact hmc
                  · obtain rfl := Option.some.inj hp
                    rw [if_pos (by omega)]; exact hmc
                rw [List.getElem?_map, Option.map_eq_some_iff] at hgoal
                obtain ⟨x, hx, hxc⟩ := hgoal
                rw [List.getElem?_eq_some_iff] at hx
                obtain ⟨h, hx⟩ := hx
                exact ⟨h, by rw [hx]; exact hxc⟩)
            (by
              intro z hI hA
              obtain ⟨u, v, rfl⟩ := BT13 P c z hI hA
              rw [(hsumT _ _ g).tsum_eq, htot]
              have h14 := BT14 P c hS hk D hD s e he F hF1 hF2 g hg lab hl0 hl1 u v hI.1
              have h9 := BT9 P hS (u ++ (c, none) :: v)
              rw [← h9, hg]
              have hsplit : ∀ L : List (CState C T × Option ℕ × ℝ), (L.map fun a => (a.2.2 : ℂ) * (g (a.1, lab u.length a.2.1) - F u)).sum =
                (L.map fun a => (a.2.2 : ℂ) * g (a.1, lab u.length a.2.1)).sum - (L.map fun a => (a.2.2 : ℂ)).sum * F u := by
                intro L
                induction L with
                | nil => simp
                | cons x L ih => simp only [List.map_cons, List.sum_cons, ih]; ring
              rw [hsplit] at h14
              simp only [Option.isSome_none, Bool.false_eq_true, if_false]
              linear_combination -h14)
          intro y hV
          have hit : ∀ o, Valid P (y ++ [(c, o)]) → hitLST (trate P) tokenTaken s (y ++ [(c, o)], some y.length) = if o.isSome then 1 else F y := by
            intro o ho
            rw [key _ ⟨ho, ?_⟩]
            · exact hg y (c, o) []
            · intro p hp
              obtain rfl := Option.some.inj hp
              exact ⟨by simp, by simp⟩
          have has : arrivalStarts P c y = if P.tok c ⊆ held y then [((y ++ [(c, none)], some y.length), 1)]
              else (P.tok c \ held y).toList.map fun t => ((y ++ [(c, some t)], some y.length), P.assign c (held y) t) := rfl
          rw [has]
          by_cases hsub : P.tok c ⊆ held y
          · have hVn : Valid P (y ++ [(c, none)]) := by
              apply M3b P y hV (y ++ [(c, none)], none, P.lam c)
              unfold ctrans
              simp only [List.mem_append, List.mem_flatMap]
              left
              exact ⟨c, by simp, by simp [hsub]⟩
            rw [if_pos hsub]
            simp [hit none hVn]
          · have hVs : ∀ t ∈ P.tok c \ held y, Valid P (y ++ [(c, some t)]) := by
              intro t ht
              apply M3b P y hV (y ++ [(c, some t)], none, P.lam c * P.assign c (held y) t)
              unfold ctrans
              simp only [List.mem_append, List.mem_flatMap]
              left
              refine ⟨c, by simp, ?_⟩
              rw [if_neg hsub, List.mem_map]
              exact ⟨t, by simpa using ht, rfl⟩
            rw [if_neg hsub, hF1 y hsub, List.map_map]
            have : ∀ t ∈ (P.tok c \ held y).toList, ((fun a : TState C T × ℝ => (a.2 : ℂ) * hitLST (trate P) tokenTaken s a.1) ∘
                fun t => ((y ++ [(c, some t)], some y.length), P.assign c (held y) t)) t = ((P.assign c (held y) t : ℝ) : ℂ) := by
              intro t ht
              simp only [Function.comp]
              rw [hit (some t) (hVs t (by simpa using ht))]
              simp
            rw [List.map_congr_left this, Finset.sum_map_toList]
            have hne : (P.tok c \ held y).Nonempty := Finset.sdiff_nonempty.2 hsub
            rw [← Complex.ofReal_sum, hS.2.2.2.2.1 c (held y) hne]; simp
        have ELev (α : Type) [Fintype α] (φ ψ : List α → ℂ) (hφ : Summable φ) (hψ : Summable ψ)
            (h0 : φ [] = 0)
            (h : ∀ n, ∑ y : Fin (n+1) → α, φ (List.ofFn y) = ∑ y : Fin n → α, ψ (List.ofFn y)) :
            ∑' y, φ y = ∑' y, ψ y := by
          have key : ∀ φ : List α → ℂ, Summable φ → HasSum (fun n => ∑ y : Fin n → α, φ (List.ofFn y)) (∑' y, φ y) := by
            intro φ hφ
            have h1 : HasSum (fun x : Σ n, Fin n → α => φ (List.ofFn x.2)) (∑' y, φ y) := by
              have := (List.equivSigmaTuple (α := α)).symm.hasSum_iff (f := φ) (a := ∑' y, φ y)
              exact this.2 hφ.hasSum
            exact h1.sigma (fun n => hasSum_fintype _)
          have k1 := key φ hφ
          have k2 := key ψ hψ
          rw [← hasSum_nat_add_iff' 1] at k1
          have h00 : ∑ i ∈ range 1, ∑ y : Fin i → α, φ (List.ofFn y) = 0 := by
            simp [h0]
          rw [h00, sub_zero] at k1
          simp only [h] at k1
          exact k1.unique k2
        have EPF (α : Type) [DecidableEq α] (r : α → α) (Q : α → ℂ) (g : α → ℂ)
            (hQ : Summable (fun y => Q y * g (r y))) :
            Summable (fun y' => (∑' y, if r y = y' then Q y else 0) * g y') ∧
            ∑' y', (∑' y, if r y = y' then Q y else 0) * g y' = ∑' y, Q y * g (r y) := by
          have e : ∀ y', (∑' y, if r y = y' then Q y else 0) * g y' = ∑' y, if r y = y' then Q y * g y' else 0 := by
            intro y'
            rw [← tsum_mul_right]
            congr 1; ext y; split_ifs <;> simp
          simp only [e]
          have hinj : Function.Injective (fun y : α => ((r y, y) : α × α)) := by
            intro a b hab; simpa using (Prod.ext_iff.1 hab).2
          have hs : HasSum (fun p : α × α => if r p.2 = p.1 then Q p.2 * g p.1 else 0) (∑' y, Q y * g (r y)) := by
            rw [← hinj.hasSum_iff]
            · convert hQ.hasSum using 2 with y
              simp
            · intro p hp
              rw [if_neg]
              intro h
              exact hp ⟨p.2, by simp [h]⟩
          refine ⟨hs.summable.prod, hs.summable.tsum_prod.symm.trans hs.tsum_eq⟩
        have EL (S X : Type) [DecidableEq S] (g : S → ℂ) (L : List (S × X × ℝ)) :
            HasSum (fun y' => (((((L.filter (fun e => e.1 = y')).map fun e => e.2.2).sum : ℝ)) : ℂ) * g y')
              (L.map fun a => (a.2.2 : ℂ) * g a.1).sum := by
          induction L with
          | nil => simpa using (hasSum_zero (f := fun _ : S => (0:ℂ)) )
          | cons a L ih =>
            have h1 : HasSum (fun y' => if y' = a.1 then (a.2.2 : ℂ) * g a.1 else 0) ((a.2.2 : ℂ) * g a.1) :=
              hasSum_ite_eq a.1 _
            have := h1.add ih
            simp only [List.map_cons, List.sum_cons]
            convert this using 2 with y'
            by_cases h : a.1 = y'
            · subst h; simp [add_mul]
            · simp [h, Ne.symm h]
        have EQW (S : Type) (Q : S → ℝ) (q : S → S → ℝ) (g : S → ℂ) (B : ℝ)
            (hQ0 : ∀ y, 0 ≤ Q y) (hQs : Summable Q) (hq0 : ∀ y y', 0 ≤ q y y')
            (hB : ∀ y, Q y ≠ 0 → ∑' y', q y y' ≤ B) (hrow : ∀ y, Summable (q y))
            (hbal : ∀ j, Q j * ∑' k, q j k = ∑' k, Q k * q k j) (hg : ∀ y, ‖g y‖ ≤ 1) :
            ∑' y, (Q y : ℂ) * ∑' y', (q y y' : ℂ) * g y' =
              ∑' y, (Q y : ℂ) * (((∑' y', q y y' : ℝ) : ℂ) * g y) := by
          have hp : Summable (fun p : S × S => Q p.1 * q p.1 p.2) := by
            have hnn : ∀ p : S × S, 0 ≤ Q p.1 * q p.1 p.2 := fun p => mul_nonneg (hQ0 p.1) (hq0 p.1 p.2)
            have hnn2 : (0 : S × S → ℝ) ≤ fun p : S × S => Q p.1 * q p.1 p.2 := by
              intro p; exact hnn p
            refine (summable_prod_of_nonneg hnn2).2 ⟨fun y => ?_, ?_⟩
            · have h := Summable.mul_left (f := q y) (Q y) (hrow y)
              exact h
            refine Summable.of_nonneg_of_le (fun y => tsum_nonneg fun y' => mul_nonneg (hQ0 y) (hq0 y y'))
              (fun y => ?_) (hQs.mul_right B)
            show ∑' y', Q y * q y y' ≤ _
            rw [tsum_mul_left]
            by_cases h : Q y = 0
            · simp [h]
            · exact mul_le_mul_of_nonneg_left (hB y h) (hQ0 y)
          have hpc : Summable (fun p : S × S => (Q p.1 : ℂ) * ((q p.1 p.2 : ℂ) * g p.2)) := by
            refine Summable.of_norm_bounded hp (fun p => ?_)
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hQ0 _),
              Real.norm_of_nonneg (hq0 _ _)]
            have := hg p.2
            have h2 := mul_nonneg (hQ0 p.1) (hq0 p.1 p.2)
            nlinarith
          have h1 : ∑' y, (Q y : ℂ) * ∑' y', (q y y' : ℂ) * g y' =
              ∑' y, ∑' y', (Q y : ℂ) * ((q y y' : ℂ) * g y') := by
            congr 1; ext y; rw [tsum_mul_left]
          have h3 := Summable.tsum_comm (f := fun y y' => (Q y : ℂ) * ((q y y' : ℂ) * g y')) hpc
          rw [h1, ← h3]
          congr 1; ext y
          have h2 : ∀ y', ((Q y' : ℂ) * ((q y' y : ℂ) * g y)) = ((Q y' * q y' y : ℝ) : ℂ) * g y := by
            intro y'; push_cast; ring
          simp only [h2]
          rw [tsum_mul_right, ← Complex.ofReal_tsum, ← hbal]
          push_cast; ring
        have EKB (P : Params C T) : ∃ K : ℝ, 0 ≤ K ∧ ∀ l : List T, l.Nodup → kfun P l ≤ K := by
          have hf : Set.Finite {l : List T | l.length ≤ Fintype.card T} := List.finite_length_le T _
          obtain ⟨K, hK⟩ := (hf.image (kfun P)).bddAbove
          refine ⟨max K 0, le_max_right _ _, fun l hl => le_max_of_le_left (hK ⟨l, ?_, rfl⟩)⟩
          exact hl.length_le_card
        have EEB (P : Params C T) (N : ℕ) (e : ℝ) (he : ∀ j, N + 1 ≤ j → P.eta j = e) :
            ∃ E : ℝ, 0 ≤ E ∧ ∀ j, |P.eta j| ≤ E := by
          refine ⟨(∑ j ∈ range (N+1), |P.eta j|) + |e|, by positivity, fun j => ?_⟩
          by_cases h : N + 1 ≤ j
          · rw [he j h]; have : 0 ≤ ∑ j ∈ range (N+1), |P.eta j| := by positivity
            linarith
          · have : |P.eta j| ≤ ∑ j ∈ range (N+1), |P.eta j| :=
              Finset.single_le_sum (f := fun j => |P.eta j|) (fun _ _ => abs_nonneg _) (by simp; omega)
            have := abs_nonneg e
            linarith
        have ERN (P : Params C T) (hS : P.Standing) : ∀ y, ∀ a ∈ ctrans P y, 0 ≤ a.2.2 := by
          obtain ⟨hl, -, ha, -, -, hs, he⟩ := hS
          intro y a h
          simp only [ctrans, List.mem_append, List.mem_flatMap] at h
          rcases h with ⟨d, -, h⟩ | ⟨i, -, h⟩
          · split_ifs at h
            · simp at h; rw [h]; exact (hl d).le
            · simp only [List.mem_map] at h
              obtain ⟨t, -, rfl⟩ := h
              exact mul_nonneg (hl d).le (ha _ _ _)
          · split at h
            · simp at h
            · simp at h
              rw [h]
              simp only [depRate]
              split
              · refine mul_nonneg (he _ ?_).le (hs _)
                have := i.2; omega
              · exact le_rfl
        have ECN (P : Params C T) (hS : P.Standing) (y y' : CState C T) : 0 ≤ crate P y y' := by
          unfold crate
          refine List.sum_nonneg ?_
          intro x hx
          simp only [List.mem_map, List.mem_filter] at hx
          obtain ⟨a, ⟨ha, -⟩, rfl⟩ := hx
          exact ERN P hS y a ha
        have EArr (P : Params C T) (c : C) (hS : P.Standing)
          (rho : CState C T → CState C T)
          (hrho : ∀ y, rho y = y.map (fun p => (p.2.elim p.1 (fun _ => c), p.2)))
          (g : CState C T → ℂ) (hg : ∀ y, g (rho y) = g y) (y : CState C T) :
           (∑ d, if P.tok d ⊆ held y then (P.lam d : ℂ) * g (y ++ [(d, none)]) else
             ∑ t ∈ P.tok d \ held y, (P.lam d : ℂ) * P.assign d (held y) t * g (y ++ [(d, some t)])) =
           (∑ d, if P.tok d ⊆ held y then (P.lam d : ℂ) * g (y ++ [(d, none)]) else 0) +
             ∑ t, (lamTok P (held y) t : ℂ) * g (y ++ [(c, some t)]) := by
          obtain ⟨-, -, -, ha, -, -, -⟩ := hS
          have h1 : ∀ t, (lamTok P (held y) t : ℂ) * g (y ++ [(c, some t)]) =
              ∑ d, (P.lam d : ℂ) * P.assign d (held y) t * g (y ++ [(c, some t)]) := by
            intro t; unfold lamTok; push_cast; rw [sum_mul]
          simp only [h1]
          rw [sum_comm, ← sum_add_distrib]
          refine sum_congr rfl fun d _ => ?_
          have hgd : ∀ t, g (y ++ [(d, some t)]) = g (y ++ [(c, some t)]) := by
            intro t
            rw [← hg (y ++ [(d, some t)]), ← hg (y ++ [(c, some t)])]
            simp [hrho]
          simp only [hgd]
          split_ifs with h
          · rw [sum_eq_zero (f := fun t => (P.lam d : ℂ) * P.assign d (held y) t * g (y ++ [(c, some t)])),
              add_zero]
            intro t _
            rw [ha d _ t (by simp [Finset.sdiff_eq_empty_iff_subset.2 h])]
            simp
          · rw [zero_add]
            refine sum_subset (subset_univ _) fun t _ ht => ?_
            rw [ha d _ t ht]; simp
        have EArrN (P : Params C T) (hS : P.Standing) (g : CState C T → ℂ) (hg : ∀ y, ‖g y‖ ≤ 1)
           (y : CState C T) :
           ‖(∑ d, if P.tok d ⊆ held y then (P.lam d : ℂ) * g (y ++ [(d, none)]) else
             ∑ t ∈ P.tok d \ held y, (P.lam d : ℂ) * P.assign d (held y) t * g (y ++ [(d, some t)]))‖
             ≤ lamTot P := by
          obtain ⟨hl, -, ha0, -, ha1, -, -⟩ := hS
          refine (norm_sum_le _ _).trans (sum_le_sum fun d _ => ?_)
          split_ifs with h
          · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hl d).le]
            exact mul_le_of_le_one_right (hl d).le (hg _)
          · refine (norm_sum_le _ _).trans ?_
            have hne : (P.tok d \ held y).Nonempty := by
              rw [Finset.nonempty_iff_ne_empty]; intro h0
              exact h (Finset.sdiff_eq_empty_iff_subset.1 h0)
            calc _ ≤ ∑ t ∈ P.tok d \ held y, P.lam d * P.assign d (held y) t := by
                  refine sum_le_sum fun t _ => ?_
                  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                    Real.norm_of_nonneg (hl d).le, Real.norm_of_nonneg (ha0 _ _ _)]
                  exact mul_le_of_le_one_right (mul_nonneg (hl d).le (ha0 _ _ _)) (hg _)
              _ = P.lam d := by rw [← mul_sum, ha1 d _ hne, mul_one]
        have EDN (P : Params C T) (hS : P.Standing) (D : CState C T → (CState C T → Option T → ℂ) → ℂ)
          (hD : ∀ y f, D y f = ∑ i : Fin y.length, ((y.get i).2).elim 0 (fun t =>
            (P.s (heldToks (y.take (i.val+1))) : ℂ) * f (passToken P t (y.eraseIdx i.val))
              (if t ∈ held (passToken P t (y.eraseIdx i.val)) then none else some t)))
          (g : CState C T → ℂ) (hg : ∀ y, ‖g y‖ ≤ 1) (y : CState C T) :
          ‖D y (fun y0 _ => g y0)‖ ≤ kfun P (heldToks y) := by
          obtain ⟨-, -, -, -, -, hs, -⟩ := hS
          have h1 := M1c P D hD y 1
          have h2 : (∑ i : Fin y.length, ((y.get i).2).elim (0:ℝ) (fun _ =>
            P.s (heldToks (y.take (i.val+1))))) = kfun P (heldToks y) := by
            rw [hD] at h1
            apply Complex.ofReal_injective
            rw [mul_one] at h1
            rw [← h1]
            push_cast
            refine sum_congr rfl fun i _ => ?_
            cases (y.get i).2 <;> simp
          rw [hD, ← h2]
          refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
          cases (y.get i).2 with
          | none => simp
          | some t =>
            simp only [Option.elim]
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hs _)]
            exact mul_le_of_le_one_right (hs _) (hg _)
        have EHk (P : Params C T) (y : CState C T) (d : C) :
            heldToks (y ++ [(d, none)]) = heldToks y ∧ 
            ∀ t, heldToks (y ++ [(d, some t)]) = heldToks y ++ [t] := by
          simp [heldToks]
        have EA (P : Params C T) (c : C) (hS : P.Standing) (hk : KPos P)
          (V : CState C T → ℝ) (hV0 : V [] = 1)
          (hVn : ∀ y d, V (y ++ [(d, none)]) =
            if P.tok d ⊆ held y then V y * P.lam d / kfun P (heldToks y) else 0)
          (hVs : ∀ y d t, V (y ++ [(d, some t)]) =
            if d = c then V y * lamTok P (held y) t / kfun P (heldToks y ++ [t]) else 0)
          (g : CState C T → ℂ) (y : CState C T) :
          ∑ w : C × Option T, (V (y ++ [w]) : ℂ) * ((kfun P (heldToks (y ++ [w])) : ℂ) * g (y ++ [w])) =
           (V y : ℂ) * ((∑ d, if P.tok d ⊆ held y then (P.lam d : ℂ) * g (y ++ [(d, none)]) else 0) +
             ∑ t, (lamTok P (held y) t : ℂ) * g (y ++ [(c, some t)])) := by
          by_cases hVy : V y = 0
          · rw [hVy]
            simp only [Complex.ofReal_zero, zero_mul]
            refine sum_eq_zero fun w _ => ?_
            rcases w with ⟨d, _ | t⟩
            · rw [hVn, hVy]; simp
            · rw [hVs, hVy]; simp
          obtain ⟨hnd, -, -⟩ := M0 P c hS V hV0 hVn hVs y hVy
          rw [Fintype.sum_prod_type]
          simp only [Fintype.sum_option]
          rw [sum_add_distrib, mul_add, mul_sum, mul_sum]
          congr 1
          · refine sum_congr rfl fun d _ => ?_
            rw [hVn, (EHk P y d).1]
            split_ifs with h
            · have hne : heldToks y ≠ [] := by
                intro h0
                obtain ⟨t, ht⟩ := hS.2.1 d
                have := h ht
                simp [held, h0] at this
              have hkp := (hk _ hnd hne).ne'
              have hkc : (kfun P (heldToks y) : ℂ) ≠ 0 := by exact_mod_cast hkp
              push_cast
              field_simp
            · simp
          · rw [sum_comm]
            refine sum_congr rfl fun t _ => ?_
            rw [Finset.sum_eq_single c]
            · rw [hVs, if_pos rfl, (EHk P y c).2]
              by_cases ht : t ∈ heldToks y
              · have h0 : lamTok P (held y) t = 0 := by
                  unfold lamTok
                  refine sum_eq_zero fun d _ => ?_
                  rw [hS.2.2.2.1 d (held y) t (by simp [held, ht]), mul_zero]
                rw [h0]; simp
              · have hkp := (hk (heldToks y ++ [t]) (by
                    rw [List.nodup_append]; refine ⟨hnd, by simp, ?_⟩
                    intro a ha b hb; simp at hb; subst hb; rintro rfl; exact ht ha) (by simp)).ne'
                have hkc : (kfun P (heldToks y ++ [t]) : ℂ) ≠ 0 := by exact_mod_cast hkp
                push_cast
                field_simp
            · intro d _ hd
              rw [hVs, if_neg hd]; simp
            · simp
        have EWW (P : Params C T) (c : C) (hS : P.Standing) (hk : KPos P) (D : CState C T → (CState C T → Option T → ℂ) → ℂ)
          (hD : ∀ y f, D y f = ∑ i : Fin y.length, ((y.get i).2).elim 0 (fun t =>
            (P.s (heldToks (y.take (i.val+1))) : ℂ) * f (passToken P t (y.eraseIdx i.val))
              (if t ∈ held (passToken P t (y.eraseIdx i.val)) then none else some t)))
          (e : ℝ) (he : ∀ j, (P.tok c).card + 1 ≤ j → P.eta j = e)
          (rho : CState C T → CState C T)
          (hrho : ∀ y, rho y = y.map (fun p => (p.2.elim p.1 (fun _ => c), p.2)))
          (V : CState C T → ℝ) (hV0 : V [] = 1)
          (hVn : ∀ y d, V (y ++ [(d, none)]) =
            if P.tok d ⊆ held y then V y * P.lam d / kfun P (heldToks y) else 0)
          (hVs : ∀ y d t, V (y ++ [(d, some t)]) =
            if d = c then V y * lamTok P (held y) t / kfun P (heldToks y ++ [t]) else 0)
          (hM2 : ∀ n (f : CState C T → Option T → ℂ), (∀ y r, f (rho y) r = f y r) →
            ∑ y : Fin (n+1) → C × Option T, (V (List.ofFn y) : ℂ) * D (List.ofFn y) f =
            ∑ y : Fin n → C × Option T, (V (List.ofFn y) : ℂ) *
              ((lamU P (held (List.ofFn y)) : ℂ) * f (List.ofFn y) none +
                ∑ t, (lamTok P (held (List.ofFn y)) t : ℂ) * f (List.ofFn y) (some t)))
          (W : CState C T → ℝ) (hW : ∀ y, W y = V y * ∏ j ∈ Icc 1 y.length, (P.eta j)⁻¹)
          (hWs : Summable W)  (g : CState C T → ℂ) (hg : ∀ y, ‖g y‖ ≤ 1) (hgr : ∀ y, g (rho y) = g y) :
          Summable (fun y => (W y : ℂ) * ((ctrans P y).map fun a => (a.2.2 : ℂ) * g a.1).sum) ∧
          Summable (fun y => (W y : ℂ) * (((ctrans P y).map fun a => (a.2.2 : ℂ) * 1).sum * g y)) ∧
          ∑' y, (W y : ℂ) * ((ctrans P y).map fun a => (a.2.2 : ℂ) * g a.1).sum =
          ∑' y, (W y : ℂ) * (((ctrans P y).map fun a => (a.2.2 : ℂ) * 1).sum * g y) := by
          obtain ⟨K, hK0, hK⟩ := EKB P
          obtain ⟨E, hE0, hE⟩ := EEB P _ e he
          have hl0 : 0 ≤ lamTot P := sum_nonneg fun d _ => (hS.1 d).le
          have hWg : ∀ y, W y ≠ 0 → (heldToks y).Nodup := by
            intro y hy
            refine (M0 P c hS V hV0 hVn hVs y ?_).1
            rintro h; exact hy (by rw [hW, h, zero_mul])
          have hSm : ∀ (u : CState C T → ℂ) (B : ℝ), (∀ y, W y ≠ 0 → ‖u y‖ ≤ B) →
              Summable (fun y => (W y : ℂ) * u y) := by
            intro u B hu
            refine Summable.of_norm_bounded (hWs.abs.mul_right B) (fun y => ?_)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            by_cases h : W y = 0
            · simp [h]
            · exact mul_le_mul_of_nonneg_left (hu y h) (abs_nonneg _)
          set Arr : (CState C T → ℂ) → CState C T → ℂ := fun g y =>
            (∑ d, if P.tok d ⊆ held y then (P.lam d : ℂ) * g (y ++ [(d, none)]) else
             ∑ t ∈ P.tok d \ held y, (P.lam d : ℂ) * P.assign d (held y) t * g (y ++ [(d, some t)])) with hArr
          have hone : ∀ y : CState C T, ‖(fun _ : CState C T => (1:ℂ)) y‖ ≤ 1 := by simp
          have hArrN : ∀ g : CState C T → ℂ, (∀ y, ‖g y‖ ≤ 1) → ∀ y, ‖Arr g y‖ ≤ lamTot P :=
            fun g hg y => EArrN P hS g hg y
          have hkN : ∀ y, W y ≠ 0 → ‖(kfun P (heldToks y) : ℂ)‖ ≤ K := by
            intro y hy
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
            · exact hK _ (hWg y hy)
            · exact sum_nonneg fun _ _ => hS.2.2.2.2.2.1 _
          have hDN : ∀ y, W y ≠ 0 → ‖D y (fun y0 _ => g y0)‖ ≤ K := fun y hy =>
            (EDN P hS D hD g hg y).trans (hK _ (hWg y hy))
          have hEN : ∀ j, ‖(P.eta j : ℂ)‖ ≤ E := by
            intro j; rw [Complex.norm_real, Real.norm_eq_abs]; exact hE j
          -- four summable functions
          have s1 : Summable (fun y => (W y : ℂ) * Arr g y) := hSm _ _ (fun y _ => hArrN g hg y)
          have s2 : Summable (fun y => (W y : ℂ) * (P.eta y.length * ((kfun P (heldToks y) : ℂ) * g y))) := by
            refine hSm _ (E * (K * 1)) (fun y hy => ?_)
            rw [norm_mul, norm_mul]
            exact mul_le_mul (hEN _) (mul_le_mul (hkN y hy) (hg y) (norm_nonneg _) hK0) (by positivity) hE0
          have s3 : Summable (fun y => (W y : ℂ) * (P.eta y.length * D y (fun y0 _ => g y0))) := by
            refine hSm _ (E * K) (fun y hy => ?_)
            rw [norm_mul]
            exact mul_le_mul (hEN _) (hDN y hy) (norm_nonneg _) hE0
          have s4 : Summable (fun y => (W y : ℂ) * (Arr (fun _ => 1) y * g y)) := by
            refine hSm _ (lamTot P * 1) (fun y hy => ?_)
            rw [norm_mul]
            exact mul_le_mul (hArrN _ hone y) (hg y) (norm_nonneg _) hl0
          have hWy : ∀ y : CState C T, 1 ≤ y.length → (W y : ℂ) * P.eta y.length =
              V y * ((∏ j ∈ Icc 1 (y.length - 1), (P.eta j)⁻¹ : ℝ) : ℂ) := by
            intro y hy
            obtain ⟨m, hm⟩ : ∃ m, y.length = m + 1 := ⟨y.length - 1, by omega⟩
            have hη : P.eta (m+1) ≠ 0 := (hS.2.2.2.2.2.2 _ (by omega)).ne'
            rw [hW, hm, Finset.prod_Icc_succ_top (by omega)]
            have : V y * ((∏ k ∈ Icc 1 m, (P.eta k)⁻¹) * (P.eta (m + 1))⁻¹) * P.eta (m+1) =
              V y * (∏ k ∈ Icc 1 m, (P.eta k)⁻¹) := by field_simp
            rw [Nat.add_sub_cancel]
            exact_mod_cast this
          have hE2 : ∀ (g : CState C T → ℂ), (∀ y, g (rho y) = g y) → ∀ y, Arr g y =
             (∑ d, if P.tok d ⊆ held y then (P.lam d : ℂ) * g (y ++ [(d, none)]) else 0) +
             ∑ t, (lamTok P (held y) t : ℂ) * g (y ++ [(c, some t)]) :=
            fun g hg y => EArr P c hS rho hrho g hg y
          have e1 := ELev (C × Option T) _ _ s2 s1 (by simp [kfun, heldToks]) (by
            intro n
            rw [E1 (C × Option T) n (fun y => (W y : ℂ) * (P.eta y.length * ((kfun P (heldToks y) : ℂ) * g y)))]
            refine sum_congr rfl fun y _ => ?_
            have hA := EA P c hS hk V hV0 hVn hVs g (List.ofFn y)
            rw [← hE2 g hgr] at hA
            have : ∀ w, (W (List.ofFn y ++ [w]) : ℂ) * (P.eta (List.ofFn y ++ [w]).length *
                ((kfun P (heldToks (List.ofFn y ++ [w])) : ℂ) * g (List.ofFn y ++ [w]))) =
                ((∏ j ∈ Icc 1 n, (P.eta j)⁻¹ : ℝ) : ℂ) * ((V (List.ofFn y ++ [w]) : ℂ) *
                ((kfun P (heldToks (List.ofFn y ++ [w])) : ℂ) * g (List.ofFn y ++ [w]))) := by
              intro w
              rw [← mul_assoc, hWy _ (by simp)]
              simp only [List.length_append, List.length_ofFn, List.length_singleton, Nat.add_sub_cancel]
              ring
            simp only [this]
            rw [← mul_sum, hA, hW]
            simp only [List.length_ofFn]
            push_cast
            ring)
          have e2 := ELev (C × Option T) _ _ s3 s4 (by rw [hD, Finset.sum_eq_zero (fun i _ => absurd i.2 (by simp))]; simp) (by
            intro n
            have hM := hM2 n (fun y _ => g y) (fun y r => hgr y)
            have t1 : ∀ y : Fin (n+1) → C × Option T, (W (List.ofFn y) : ℂ) * (P.eta (List.ofFn y).length *
                D (List.ofFn y) (fun y0 _ => g y0)) = ((∏ j ∈ Icc 1 n, (P.eta j)⁻¹ : ℝ) : ℂ) *
                ((V (List.ofFn y) : ℂ) * D (List.ofFn y) (fun y0 _ => g y0)) := by
              intro y
              rw [← mul_assoc, hWy _ (by rw [List.length_ofFn]; omega)]
              rw [List.length_ofFn, Nat.add_sub_cancel]
              ring
            have t2 : ∀ y : Fin n → C × Option T, (W (List.ofFn y) : ℂ) * (Arr (fun _ => 1) (List.ofFn y) *
                g (List.ofFn y)) = ((∏ j ∈ Icc 1 n, (P.eta j)⁻¹ : ℝ) : ℂ) *
                ((V (List.ofFn y) : ℂ) *
              ((lamU P (held (List.ofFn y)) : ℂ) * g (List.ofFn y) +
                ∑ t, (lamTok P (held (List.ofFn y)) t : ℂ) * g (List.ofFn y))) := by
              intro y
              rw [hE2 (fun _ => 1) (fun _ => rfl), hW, List.length_ofFn, ← sum_mul]
              have : (lamU P (held (List.ofFn y)) : ℂ) =
                ∑ d, if P.tok d ⊆ held (List.ofFn y) then (P.lam d : ℂ) * 1 else 0 := by
                unfold lamU; push_cast; rw [sum_filter]; simp
              rw [this]
              push_cast
              simp only [mul_one, ← sum_mul]
              ring
            simp only [t1, t2]
            rw [← mul_sum, ← mul_sum, hM])
          have f1 : ∀ y, (W y : ℂ) * ((ctrans P y).map fun a => (a.2.2 : ℂ) * g a.1).sum =
              (W y : ℂ) * Arr g y + (W y : ℂ) * (P.eta y.length * D y (fun y0 _ => g y0)) := by
            intro y; rw [M3a P D hD]; simp only [hArr]; ring
          have f2 : ∀ y, (W y : ℂ) * (((ctrans P y).map fun a => (a.2.2 : ℂ) * 1).sum * g y) =
              (W y : ℂ) * (Arr (fun _ => 1) y * g y) +
              (W y : ℂ) * (P.eta y.length * ((kfun P (heldToks y) : ℂ) * g y)) := by
            intro y
            have := M3a P D hD y (fun _ => 1)
            rw [this, M1c P D hD]; simp only [hArr]; ring
          simp only [f1, f2]
          refine ⟨s1.add s3, s4.add s2, ?_⟩
          rw [s1.tsum_add s3, s4.tsum_add s2, e1, e2, add_comm]
        have ERH (P : Params C T) (c : C) (rho : CState C T → CState C T)
          (hrho : ∀ y, rho y = y.map (fun p => (p.2.elim p.1 (fun _ => c), p.2))) :
          (∀ y, heldToks (rho y) = heldToks y) ∧ (∀ y, rho (rho y) = rho y) ∧
          (∀ y w, rho (rho y ++ [w]) = rho (y ++ [w])) := by
          have h1 : ∀ p : C × Option T, (fun p : C × Option T => (p.2.elim p.1 (fun _ => c), p.2))
              ((fun p : C × Option T => (p.2.elim p.1 (fun _ => c), p.2)) p) = (p.2.elim p.1 (fun _ => c), p.2) := by
            rintro ⟨d, _ | t⟩ <;> rfl
          have h2 : ∀ y, rho (rho y) = rho y := by
            intro y
            rw [hrho (rho y), hrho y, List.map_map]
            refine List.map_congr_left fun p _ => h1 p
          refine ⟨?_, h2, ?_⟩
          · intro y
            rw [hrho]; unfold heldToks
            rw [List.filterMap_map]; rfl
          · intro y w
            have h3 : ∀ a b, rho (a ++ b) = rho a ++ rho b := by intro a b; simp [hrho]
            rw [h3, h3, h2]
        have EGV (P : Params C T) (c : C) (rho : CState C T → CState C T)
          (hrho : ∀ y, rho y = y.map (fun p => (p.2.elim p.1 (fun _ => c), p.2)))
          (y : CState C T) (hy : Valid P y) : (heldToks (rho y)).Nodup ∧
          (∀ i (h : i < (rho y).length), ((rho y)[i]'h).2 = none → P.tok ((rho y)[i]'h).1 ⊆ held ((rho y).take i)) := by
          obtain ⟨hh, -, -⟩ := ERH P c rho hrho
          refine ⟨by rw [hh]; exact hy.1, ?_⟩
          intro i h hi
          have hl : i < y.length := by simpa [hrho] using h
          have e1 : (rho y)[i]'h = ((y[i]'hl).2.elim (y[i]'hl).1 (fun _ => c), (y[i]'hl).2) := by
            simp [hrho]
          have e2 : (rho y).take i = rho (y.take i) := by simp [hrho, List.map_take]
          rw [e1] at hi ⊢
          simp only at hi
          rw [e2]
          unfold held
          rw [hh]
          simp only [hi, Option.elim]
          exact hy.2.2 i hl hi
        have EEX (P : Params C T) (hS : P.Standing) (hk : KPos P) (y : CState C T) (hne : y ≠ [])
           (hi : ∀ i (h : i < y.length), (y[i]'h).2 = none → P.tok (y[i]'h).1 ⊆ held (y.take i)) :
           ∃ a ∈ ctrans P y, 0 < a.2.2 ∧ a.1.length < y.length := by
          have hpl : ∀ (t : T) (l : CState C T), (passToken P t l).length = l.length := by
            intro t l
            induction l with
            | nil => rfl
            | cons a l ih =>
              rcases a with ⟨d, _ | u⟩
              · simp only [passToken]; split_ifs <;> simp [ih]
              · simp [passToken, ih]
          match y, hne, hi with
          | (d, none) :: l, _, hi =>
            exfalso
            obtain ⟨t, ht⟩ := hS.2.1 d
            have := hi 0 (by simp) rfl ht
            simp [held, heldToks] at this
          | (d, some t) :: l, _, hi =>
            refine ⟨(passToken P t l, some 0, depRate P ((d, some t) :: l) 0), ?_, ?_, ?_⟩
            · simp only [ctrans, List.mem_append, List.mem_flatMap]
              right
              refine ⟨⟨0, by simp⟩, List.mem_finRange _, ?_⟩
              simp
            · have h1 := hk [t] (by simp) (by simp)
              simp only [kfun, List.length_singleton, range_one, sum_singleton, zero_add] at h1
              have h2 := hS.2.2.2.2.2.2 ((d, some t) :: l).length (by simp)
              simp only [depRate, List.getElem?_cons_zero]
              have h3 : heldToks (((d, some t) :: l).take (0+1)) = [t] := by simp [heldToks]
              rw [h3]
              have h4 : List.take 1 [t] = [t] := by simp
              rw [h4] at h1
              exact mul_pos h2 h1
            · rw [hpl]; simp
        have M5 (P : Params C T) (c : C) (hS : P.Standing) (hk : KPos P) (Q : CState C T → ℝ) (hQ : IsStationaryLaw P Q) (D : CState C T → (CState C T → Option T → ℂ) → ℂ)
          (hD : ∀ y f, D y f = ∑ i : Fin y.length, ((y.get i).2).elim 0 (fun t =>
            (P.s (heldToks (y.take (i.val+1))) : ℂ) * f (passToken P t (y.eraseIdx i.val))
              (if t ∈ held (passToken P t (y.eraseIdx i.val)) then none else some t)))
          (e : ℝ) (he : ∀ j, (P.tok c).card + 1 ≤ j → P.eta j = e)
          (rho : CState C T → CState C T)
          (hrho : ∀ y, rho y = y.map (fun p => (p.2.elim p.1 (fun _ => c), p.2)))
          (V : CState C T → ℝ) (hV0 : V [] = 1)
          (hVn : ∀ y d, V (y ++ [(d, none)]) =
            if P.tok d ⊆ held y then V y * P.lam d / kfun P (heldToks y) else 0)
          (hVs : ∀ y d t, V (y ++ [(d, some t)]) =
            if d = c then V y * lamTok P (held y) t / kfun P (heldToks y ++ [t]) else 0)
          (hM2 : ∀ n (f : CState C T → Option T → ℂ), (∀ y r, f (rho y) r = f y r) →
            ∑ y : Fin (n+1) → C × Option T, (V (List.ofFn y) : ℂ) * D (List.ofFn y) f =
            ∑ y : Fin n → C × Option T, (V (List.ofFn y) : ℂ) *
              ((lamU P (held (List.ofFn y)) : ℂ) * f (List.ofFn y) none +
                ∑ t, (lamTok P (held (List.ofFn y)) t : ℂ) * f (List.ofFn y) (some t)))
          (W : CState C T → ℝ) (hW : ∀ y, W y = V y * ∏ j ∈ Icc 1 y.length, (P.eta j)⁻¹)
          (hWs : Summable W) :
          ∀ f : CState C T → ℂ, (∀ y, ‖f y‖ ≤ 1) → (∀ y, f (rho y) = f y) →
            ∑' y, (Q y : ℂ) * f y = ((∑' y, W y : ℝ) : ℂ)⁻¹ * ∑' y, (W y : ℂ) * f y := by
          intro f hf hfr
          obtain ⟨hQ0, hQ1, hQv, hQrow, hQin, hQbal⟩ := hQ
          obtain ⟨hh, hrr, hra⟩ := ERH P c rho hrho
          obtain ⟨K, hK0, hK⟩ := EKB P
          obtain ⟨E, hE0, hE⟩ := EEB P _ e he
          have hl0 : 0 ≤ lamTot P := sum_nonneg fun d _ => (hS.1 d).le
          have hV0n := M0n P c hS hk V hV0 hVn hVs
          have hW0 : ∀ y, 0 ≤ W y := by
            intro y; rw [hW]
            refine mul_nonneg (hV0n y) (prod_nonneg fun j hj => ?_)
            exact inv_nonneg.2 (hS.2.2.2.2.2.2 j (Finset.mem_Icc.1 hj).1).le
          have hZ : 0 < ∑' y, W y := by
            have : W [] = 1 := by rw [hW, hV0]; simp
            have h2 := hWs.le_tsum [] (fun j _ => hW0 j)
            linarith
          set Z := ∑' y, W y with hZd
          set L : CState C T → (CState C T → ℂ) → ℂ := fun y g =>
            ((ctrans P y).map fun a => (a.2.2 : ℂ) * g a.1).sum with hL
          set R : CState C T → ℝ := fun y => ((ctrans P y).map fun a => a.2.2).sum with hR
          have hRL : ∀ y, (R y : ℂ) = L y (fun _ => 1) := by
            intro y; simp only [hR, hL, mul_one]
            induction ctrans P y with
            | nil => simp
            | cons a l ih => simp only [List.map_cons, List.sum_cons]; push_cast; rw [ih]
          set B : ℝ := lamTot P + E * K with hB
          have hLB : ∀ g : CState C T → ℂ, (∀ y, ‖g y‖ ≤ 1) → ∀ y, (heldToks y).Nodup → ‖L y g‖ ≤ B := by
            intro g hg y hy
            simp only [hL]
            rw [M3a P D hD]
            refine (norm_add_le _ _).trans (add_le_add (EArrN P hS g hg y) ?_)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul (hE _) ((EDN P hS D hD g hg y).trans (hK _ hy)) (norm_nonneg _) hE0
          have hone : ∀ y : CState C T, ‖(fun _ : CState C T => (1:ℂ)) y‖ ≤ 1 := by simp
          have hRB : ∀ y, (heldToks y).Nodup → R y ≤ B := by
            intro y hy
            have h1 := hLB (fun _ => 1) (by simp) y hy
            rw [← hRL, Complex.norm_real] at h1
            exact (le_abs_self _).trans h1
          have hLc : ∀ y g, L y g = ∑' y', (crate P y y' : ℂ) * g y' := by
            intro y g
            exact (EL (CState C T) (Option ℕ) g (ctrans P y)).tsum_eq.symm
          have hRc : ∀ y, R y = ∑' y', crate P y y' := by
            intro y
            apply Complex.ofReal_injective
            have h1 := hLc y (fun _ => 1)
            have h2 := hRL y
            rw [h1] at h2
            rw [h2, Complex.ofReal_tsum]
            simp
          have hQN : ∀ y, Q y ≠ 0 → Valid P y := fun y hy => by
            by_contra h; exact hy (hQv y h)
          have hLinv : ∀ g : CState C T → ℂ, (∀ y, g (rho y) = g y) → ∀ y, L (rho y) g = L y g := by
            intro g hg y
            have hel : held (rho y) = held y := by unfold held; rw [hh]
            have hlen : (rho y).length = y.length := by simp [hrho]
            simp only [hL]
            rw [M3a P D hD, M3a P D hD, EArr P c hS rho hrho g hg, EArr P c hS rho hrho g hg, hel, hlen,
              M1e P c D hD rho hrho y (fun y0 _ => g y0) (fun y r => hg y)]
            have hgw : ∀ w, g (rho y ++ [w]) = g (y ++ [w]) := by
              intro w; rw [← hg (rho y ++ [w]), hra, hg]
            simp only [hgw]
          -- weak equation for Q
          have hQw : ∀ g : CState C T → ℂ, (∀ y, ‖g y‖ ≤ 1) →
              Summable (fun y => (Q y : ℂ) * (L y g - L y (fun _ => 1) * g y)) ∧
              ∑' y, (Q y : ℂ) * (L y g - L y (fun _ => 1) * g y) = 0 := by
            intro g hg
            have hSm : ∀ (u : CState C T → ℂ), (∀ y, Q y ≠ 0 → ‖u y‖ ≤ B) →
                Summable (fun y => (Q y : ℂ) * u y) := by
              intro u hu
              refine Summable.of_norm_bounded (hQ1.summable.mul_right B) (fun y => ?_)
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hQ0 y)]
              by_cases h : Q y = 0
              · simp [h]
              · exact mul_le_mul_of_nonneg_left (hu y h) (hQ0 _)
            have s1 := hSm (fun y => L y g) (fun y hy => hLB g hg y (hQN y hy).1)
            have s2 := hSm (fun y => L y (fun _ => 1) * g y) (fun y hy => by
              have h1 := hLB (fun _ => 1) hone y (hQN y hy).1
              have h2 := hg y
              have h3 : ‖L y (fun _ => 1)‖ * ‖g y‖ ≤ ‖L y (fun _ => 1)‖ * 1 :=
                mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
              calc ‖L y (fun _ => 1) * g y‖ = ‖L y (fun _ => 1)‖ * ‖g y‖ := norm_mul _ _
                _ ≤ B := by linarith)
            simp only [mul_sub]
            refine ⟨s1.sub s2, ?_⟩
            rw [s1.tsum_sub s2, sub_eq_zero]
            have := EQW (CState C T) Q (crate P) g B hQ0 hQ1.summable (ECN P hS)
              (fun y hy => by rw [← hRc]; exact hRB y (hQN y hy).1) hQrow hQbal hg
            simp only [← hLc, ← hRc, hRL] at this
            exact this
          have hWw : ∀ g : CState C T → ℂ, (∀ y, ‖g y‖ ≤ 1) → (∀ y, g (rho y) = g y) →
              Summable (fun y => (W y : ℂ) * (L y g - L y (fun _ => 1) * g y)) ∧
              ∑' y, (W y : ℂ) * (L y g - L y (fun _ => 1) * g y) = 0 := by
            intro g hg hgr
            obtain ⟨s1, s2, h3⟩ := EWW P c hS hk D hD e he rho hrho V hV0 hVn hVs hM2 W hW hWs g hg hgr
            simp only [mul_sub]
            refine ⟨s1.sub s2, ?_⟩
            rw [s1.tsum_sub s2, sub_eq_zero]
            exact h3
          -- pushforward
          set q1 : CState C T → ℝ := fun y' => ∑' y, if rho y = y' then Q y else 0 with hq1
          have hq1c : ∀ y', (q1 y' : ℂ) = ∑' y, if rho y = y' then (Q y : ℂ) else 0 := by
            intro y'
            simp only [hq1]
            rw [Complex.ofReal_tsum]
            congr 1; ext y; split_ifs <;> simp
          have hPF : ∀ u : CState C T → ℂ, Summable (fun y => (Q y : ℂ) * u (rho y)) →
              Summable (fun y' => (q1 y' : ℂ) * u y') ∧
              ∑' y', (q1 y' : ℂ) * u y' = ∑' y, (Q y : ℂ) * u (rho y) := by
            intro u hu
            simp only [hq1c]
            exact EPF (CState C T) rho (fun y => (Q y : ℂ)) u hu
          have hQsc : Summable (fun y => (Q y : ℂ)) := Complex.summable_ofReal.2 hQ1.summable
          have hWsc : Summable (fun y => (W y : ℂ)) := Complex.summable_ofReal.2 hWs
          have hq1s := hPF (fun _ => 1) (by simpa using hQsc)
          simp only [mul_one] at hq1s
          have hq1S : Summable q1 := Complex.summable_ofReal.1 hq1s.1
          have hq1T : ∑' y, q1 y = 1 := by
            apply Complex.ofReal_injective
            rw [Complex.ofReal_tsum, hq1s.2, ← Complex.ofReal_tsum, hQ1.tsum_eq]
          have hq1G : ∀ y, q1 y ≠ 0 → ∃ y0, rho y0 = y ∧ Valid P y0 := by
            intro y hy
            by_contra hcon
            apply hy
            simp only [hq1]
            have : ∀ y0, (if rho y0 = y then Q y0 else 0) = 0 := by
              intro y0
              split_ifs with h
              · by_contra h2
                exact hcon ⟨y0, h, hQN y0 h2⟩
              · rfl
            simp [this]
          have hGood : ∀ y, q1 y - W y / Z ≠ 0 → (heldToks y).Nodup ∧
              (∀ i (h : i < y.length), (y[i]'h).2 = none → P.tok (y[i]'h).1 ⊆ held (y.take i)) ∧
              rho y = y := by
            intro y hy
            by_cases h : q1 y = 0
            · have hWy : V y ≠ 0 := by
                intro h2
                apply hy
                rw [h, hW, h2]; simp
              obtain ⟨g1, g2, g3⟩ := M0 P c hS V hV0 hVn hVs y hWy
              refine ⟨g1, g2, ?_⟩
              rw [hrho]
              refine List.ext_getElem (by simp) (fun i h1 h2 => ?_)
              rw [List.getElem_map]
              have g4 := g3 i h2
              rcases hp : y[i] with ⟨d, _ | t⟩
              · rfl
              · rw [hp] at g4
                have := g4 t rfl
                simp only at this
                simp [this]
            · obtain ⟨y0, rfl, hy0⟩ := hq1G y h
              obtain ⟨g1, g2⟩ := EGV P c rho hrho y0 hy0
              exact ⟨g1, g2, hrr y0⟩
          have hfin := G2 (CState C T) (fun y => (ctrans P y).map (fun a => (rho a.1, a.2.2))) []
            (fun y => q1 y - W y / Z) B (hq1S.sub (hWs.div_const Z)) (by
              rw [hq1S.tsum_sub (hWs.div_const Z), hq1T, tsum_div_const, ← hZd, div_self hZ.ne', sub_self])
            (by
              intro y a ha
              simp only [List.mem_map] at ha
              obtain ⟨b, hb, rfl⟩ := ha
              exact ERN P hS y b hb)
            (by
              intro y hy
              rw [List.map_map]
              exact hRB y (hGood y hy).1)
            (by
              intro σ hσ
              set g : CState C T → ℂ := fun y => (σ (rho y) : ℂ) with hg
              have hg1 : ∀ y, ‖g y‖ ≤ 1 := by
                intro y; simp only [hg]; rw [Complex.norm_real]; exact hσ _
              have hgr : ∀ y, g (rho y) = g y := by intro y; simp only [hg, hrr]
              apply Complex.ofReal_injective
              rw [Complex.ofReal_tsum, Complex.ofReal_zero]
              obtain ⟨sq, tq⟩ := hQw g hg1
              obtain ⟨sw, tw⟩ := hWw g hg1 hgr
              have hUr : ∀ y, (L (rho y) g - L (rho y) (fun _ => 1) * g (rho y)) =
                  L y g - L y (fun _ => 1) * g y := by
                intro y; rw [hLinv g hgr, hLinv (fun _ => 1) (fun _ => rfl), hgr]
              obtain ⟨sp, tp⟩ := hPF (fun y => L y g - L y (fun _ => 1) * g y) (by simpa only [hUr] using sq)
              simp only [hUr] at tp
              rw [tq] at tp
              have hterm : ∀ y, ((((q1 y - W y / Z) * (((ctrans P y).map (fun a => (rho a.1, a.2.2))).map
                  fun a => a.2 * (σ a.1 - σ y)).sum : ℝ)) : ℂ) =
                  (q1 y : ℂ) * (L y g - L y (fun _ => 1) * g y) -
                  (Z : ℂ)⁻¹ * ((W y : ℂ) * (L y g - L y (fun _ => 1) * g y)) := by
                intro y
                by_cases h : q1 y - W y / Z = 0
                · have h2 : (q1 y : ℂ) - (W y : ℂ) / Z = 0 := by exact_mod_cast h
                  rw [h, zero_mul, Complex.ofReal_zero]
                  linear_combination (-(L y g - L y (fun _ => 1) * g y)) * h2
                · obtain ⟨-, -, hr⟩ := hGood y h
                  have hlist : ((((ctrans P y).map (fun a => (rho a.1, a.2.2))).map
                    fun a => a.2 * (σ a.1 - σ y)).sum : ℂ) = L y g - L y (fun _ => 1) * g y := by
                    have hgy : g y = σ y := by simp only [hg, hr]
                    rw [hgy]
                    simp only [hL]
                    induction ctrans P y with
                    | nil => simp
                    | cons a l ih =>
                      simp only [List.map_cons, List.sum_cons]
                      push_cast
                      rw [ih]; simp only [hg]; ring
                  rw [Complex.ofReal_mul, hlist]
                  push_cast
                  ring
              simp only [hterm]
              rw [sp.tsum_sub (sw.mul_left _), tp, tsum_mul_left, tw]
              simp)
            List.length (by
              intro y hy hne
              obtain ⟨a, ha, h1, h2⟩ := EEX P hS hk y hne (hGood y hy).2.1
              refine ⟨(rho a.1, a.2.2), List.mem_map.2 ⟨a, ha, rfl⟩, h1, ?_⟩
              simp only [hrho, List.length_map]; exact h2)
          have hfs : Summable (fun y => (Q y : ℂ) * f (rho y)) := by
            refine Summable.of_norm_bounded hQ1.summable (fun y => ?_)
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hQ0 y)]
            exact mul_le_of_le_one_right (hQ0 y) (hf _)
          have hlast := (hPF f hfs).2
          simp only [hfr] at hlast
          rw [← hlast, ← tsum_mul_left]
          congr 1; ext y
          have := sub_eq_zero.1 (hfin y)
          rw [this]
          push_cast
          ring
        have G3 : ∀ (x b : ℕ → ℂ) (r : ℂ) (N : ℕ), ‖r‖ < 1 →
            (∀ n, N ≤ n → x (n+1) = r * x n + b n) → Filter.Tendsto b Filter.atTop (nhds 0) →
            Filter.Tendsto x Filter.atTop (nhds 0) := by
          intro x b r N hr hx hb
          rw [Metric.tendsto_atTop] at hb ⊢
          intro ε hε
          have hr1 : 0 < 1 - ‖r‖ := by linarith
          obtain ⟨N1, hN1⟩ := hb (ε/2*(1-‖r‖)) (by positivity)
          set M := max N N1 with hM
          have key : ∀ k, ‖x (M+k)‖ ≤ ‖r‖^k * ‖x M‖ + ε/2 := by
            intro k
            induction k with
            | zero => simp; linarith
            | succ k ih =>
              have e1 : x (M + (k+1)) = r * x (M+k) + b (M+k) := hx (M+k) (by omega)
              have e2 : ‖b (M+k)‖ < ε/2*(1-‖r‖) := by
                have := hN1 (M+k) (by omega)
                simpa [dist_zero_right] using this
              rw [e1]
              calc ‖r * x (M+k) + b (M+k)‖ ≤ ‖r‖ * ‖x (M+k)‖ + ‖b (M+k)‖ := by
                    refine (norm_add_le _ _).trans ?_
                    rw [norm_mul]
                _ ≤ ‖r‖ * (‖r‖^k * ‖x M‖ + ε/2) + ε/2*(1-‖r‖) := by
                    have := mul_le_mul_of_nonneg_left ih (norm_nonneg r)
                    linarith
                _ = _ := by ring
          have hg : Filter.Tendsto (fun k => ‖r‖^k * ‖x M‖) Filter.atTop (nhds 0) := by
            have := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg r) hr).mul_const ‖x M‖
            simpa using this
          rw [Metric.tendsto_atTop] at hg
          obtain ⟨K, hK⟩ := hg (ε/2) (by positivity)
          refine ⟨M+K, fun n hn => ?_⟩
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show M ≤ n by omega)
          have h3 := hK k (by omega)
          rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at h3
          rw [dist_zero_right]
          linarith [key k]
        have gHT (y : CState C T) (d : C) (o : Option T) :
            heldToks (y ++ [(d, o)]) = heldToks y ++ o.toList := by
          cases o <;> simp [heldToks, List.filterMap_append]
        have gHTs (y : CState C T) (d : C) (t : T) :
            heldToks (y ++ [(d, some t)]) = heldToks y ++ [t] := gHT y d (some t)
        have gHm (y : CState C T) (w : C × Option T) : held y ⊆ held (y ++ [w]) := by
          obtain ⟨d, o⟩ := w
          intro t ht
          simp only [held, gHT, List.toFinset_append, Finset.mem_union] at *
          exact Or.inl ht
        have gHn (y : CState C T) (d : C) : held (y ++ [(d, none)]) = held y := by
          simp [held, gHT]
        have gEx (P : Params C T) (c : C) (z : ℂ) (F : CState C T → ℂ) :
            ∃ f2 p : CState C T → ℂ, f2 [] = 0 ∧ p [] = 0 ∧
              (∀ y d o, f2 (y ++ [(d, o)]) = if P.tok c ⊆ held y then
                (if d = c ∧ o = none then z * f2 y + F y - 1 else f2 y) else 0) ∧
              (∀ y d o, p (y ++ [(d, o)]) = if P.tok c ⊆ held y ∧ d = c ∧ o = none then
                z * p y + F y else p y) := by
          refine ⟨fun y => List.rec (motive := fun _ => ℂ) 0 (fun w u r =>
              if P.tok c ⊆ held u.reverse then
                (if w.1 = c ∧ w.2 = none then z * r + F u.reverse - 1 else r) else 0) y.reverse,
            fun y => List.rec (motive := fun _ => ℂ) 0 (fun w u r =>
              if P.tok c ⊆ held u.reverse ∧ w.1 = c ∧ w.2 = none then z * r + F u.reverse else r)
              y.reverse, by simp, by simp, ?_, ?_⟩
          · intro y d o
            simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
              List.singleton_append, List.reverse_reverse]
          · intro y d o
            simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
              List.singleton_append, List.reverse_reverse]
        have gC1 (P : Params C T) (c : C) (z : ℂ) (F f2 p : CState C T → ℂ)
            (f0 : f2 [] = 0) (p0 : p [] = 0)
            (hf : ∀ y d o, f2 (y ++ [(d, o)]) = if P.tok c ⊆ held y then
                (if d = c ∧ o = none then z * f2 y + F y - 1 else f2 y) else 0)
            (hp : ∀ y d o, p (y ++ [(d, o)]) = if P.tok c ⊆ held y ∧ d = c ∧ o = none then
                z * p y + F y else p y) :
            ∀ y, ¬ P.tok c ⊆ held y → f2 y = 0 ∧ p y = 0 ∧ 
              ((∀ i (h : i < y.length), (y[i]'h).2 = none → P.tok (y[i]'h).1 ⊆ held (y.take i)) →
                y.count (c, none) = 0) := by
          intro y
          induction y using List.reverseRecOn with
          | nil => intro _; simp [f0, p0]
          | append_singleton y w ih =>
            obtain ⟨d, o⟩ := w
            intro h
            have h' : ¬ P.tok c ⊆ held y := fun h2 => h (h2.trans (gHm y _))
            obtain ⟨a, b, e⟩ := ih h'
            refine ⟨by rw [hf, if_neg h'], by rw [hp, if_neg (fun q => h' q.1), b], ?_⟩
            intro hg
            have g1 : ∀ i (h : i < y.length), (y[i]'h).2 = none → P.tok (y[i]'h).1 ⊆ held (y.take i) := by
              intro i hi hn
              have := hg i (by simp; omega)
              rw [List.getElem_append_left hi, List.take_append_of_le_length (by omega)] at this
              exact this hn
            have g2 := hg y.length (by simp)
            simp at g2
            rw [List.count_append, e g1]
            by_cases hw : (d, o) = (c, (none : Option T))
            · exfalso
              simp only [Prod.mk.injEq] at hw
              obtain ⟨rfl, rfl⟩ := hw
              exact h' (g2 rfl)
            · simp [List.count_singleton]
              simpa using hw
        have gGd (P : Params C T) (y : CState C T) (w : C × Option T)
           (hg : ∀ i (h : i < (y++[w]).length), ((y++[w])[i]'h).2 = none →
              P.tok ((y++[w])[i]'h).1 ⊆ held ((y++[w]).take i)) :
           (∀ i (h : i < y.length), (y[i]'h).2 = none → P.tok (y[i]'h).1 ⊆ held (y.take i)) ∧
           (w.2 = none → P.tok w.1 ⊆ held y) := by
          constructor
          · intro i hi hn
            have := hg i (by simp; omega)
            rw [List.getElem_append_left hi, List.take_append_of_le_length (by omega)] at this
            exact this hn
          · have g2 := hg y.length (by simp)
            simpa using g2
        have gC2 (P : Params C T) (c : C) (z : ℂ) (F f2 : CState C T → ℂ)
            (rho : CState C T → CState C T)
            (hrho : ∀ y, rho y = y.map (fun p => (p.2.elim p.1 (fun _ => c), p.2)))
            (hFr : ∀ y, F (rho y) = F y) (f0 : f2 [] = 0)
            (hf : ∀ y d o, f2 (y ++ [(d, o)]) = if P.tok c ⊆ held y then
                (if d = c ∧ o = none then z * f2 y + F y - 1 else f2 y) else 0) :
            ∀ y, f2 (rho y) = f2 y := by
          have hh : ∀ y, held (rho y) = held y := by
            intro y
            simp only [held, heldToks, hrho, List.filterMap_map]
            rfl
          intro y
          induction y using List.reverseRecOn with
          | nil => simp [hrho]
          | append_singleton y w ih =>
            obtain ⟨d, o⟩ := w
            have : rho (y ++ [(d, o)]) = rho y ++ [(o.elim d (fun _ => c), o)] := by
              simp [hrho]
            rw [this, hf, hf, hh, ih, hFr]
            cases o <;> simp
        have gDc (P : Params C T) (D : CState C T → (CState C T → Option T → ℂ) → ℂ)
          (hD : ∀ y f, D y f = ∑ i : Fin y.length, ((y.get i).2).elim 0 (fun t =>
            (P.s (heldToks (y.take (i.val+1))) : ℂ) * f (passToken P t (y.eraseIdx i.val))
              (if t ∈ held (passToken P t (y.eraseIdx i.val)) then none else some t))) :
          ∀ y f g, (∀ y0 r, (∀ t, r = some t → t ∉ held y0) → f y0 r = g y0 r) → D y f = D y g := by
          intro y f g h
          rw [hD, hD]
          refine Finset.sum_congr rfl fun i _ => ?_
          cases (y.get i).2 with
          | none => rfl
          | some t =>
            simp only [Option.elim]
            rw [h]
            intro t'
            split_ifs with h5
            · simp
            · intro h6; cases h6; exact h5
        have gDl (P : Params C T) (D : CState C T → (CState C T → Option T → ℂ) → ℂ)
          (hD : ∀ y f, D y f = ∑ i : Fin y.length, ((y.get i).2).elim 0 (fun t =>
            (P.s (heldToks (y.take (i.val+1))) : ℂ) * f (passToken P t (y.eraseIdx i.val))
              (if t ∈ held (passToken P t (y.eraseIdx i.val)) then none else some t))) :
          ∀ y (f g : CState C T → Option T → ℂ) (a b : ℂ), D y (fun y0 r => a * f y0 r + b * g y0 r) =
            a * D y f + b * D y g := by
          intro y f g a b
          rw [hD, hD, hD, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          cases (y.get i).2 with
          | none => simp
          | some t => simp only [Option.elim]; ring
        have gks (P : Params C T) (l : List T) (t : T) :
            kfun P (l ++ [t]) = kfun P l + P.s (l ++ [t]) := by
          unfold kfun
          rw [List.length_append, List.length_singleton, Finset.sum_range_succ]
          congr 1
          · refine Finset.sum_congr rfl fun j hj => ?_
            rw [Finset.mem_range] at hj
            rw [List.take_append_of_le_length (by omega)]
          · rw [List.take_of_length_le (by simp)]
        have gC3 (P : Params C T) (c : C) (D : CState C T → (CState C T → Option T → ℂ) → ℂ)
          (hD : ∀ y f, D y f = ∑ i : Fin y.length, ((y.get i).2).elim 0 (fun t =>
            (P.s (heldToks (y.take (i.val+1))) : ℂ) * f (passToken P t (y.eraseIdx i.val))
              (if t ∈ held (passToken P t (y.eraseIdx i.val)) then none else some t)))
            (s z : ℂ) (e : ℝ) (F f2 p : CState C T → ℂ)
          (hF1 : ∀ y, ¬ P.tok c ⊆ held y → F y = 1)
          (hF2 : ∀ y, P.tok c ⊆ held y → (s + e * (kfun P (heldToks y) : ℂ)) * F y =
            e * D y (fun y0 _ => F y0))
            (f0 : f2 [] = 0) (p0 : p [] = 0)
            (hf : ∀ y d o, f2 (y ++ [(d, o)]) = if P.tok c ⊆ held y then
                (if d = c ∧ o = none then z * f2 y + F y - 1 else f2 y) else 0)
            (hp : ∀ y d o, p (y ++ [(d, o)]) = if P.tok c ⊆ held y ∧ d = c ∧ o = none then
                z * p y + F y else p y) :
            ∀ y, (heldToks y).Nodup →
              (∀ i (h : i < y.length), (y[i]'h).2 = none → P.tok (y[i]'h).1 ⊆ held (y.take i)) →
              e * (D y (fun y0 _ => f2 y0) - kfun P (heldToks y) * f2 y) = s * p y := by
          have hC1 := gC1 P c z F f2 p f0 p0 hf hp
          have hn : ∀ y d o, ¬ (d = c ∧ o = none) → f2 (y ++ [(d, o)]) = f2 y := by
            intro y d o h
            rw [hf, if_neg h]
            split_ifs with h3
            · rfl
            · exact (hC1 y h3).1.symm
          have hcc : ∀ y, f2 (y ++ [(c, none)]) = z * f2 y + F y - 1 := by
            intro y
            rw [hf]
            split_ifs with h3 h4
            · rfl
            · simp at h4
            · rw [(hC1 y h3).1, hF1 y h3]; ring
          intro y
          induction y using List.reverseRecOn with
          | nil => intro _ _; rw [hD]; simp [f0, p0]
          | append_singleton y w ih =>
            obtain ⟨d, o⟩ := w
            intro h1 h2
            obtain ⟨g1, g2⟩ := gGd P y _ h2
            have h1' : (heldToks y).Nodup := by
              rw [gHT] at h1; exact (List.nodup_append.1 h1).1
            have ih := ih h1' g1
            cases o with
            | some t =>
              rw [M1a P D hD y d t _ h1 g1, gHT, hn _ _ _ (by simp), hp, if_neg (by simp)]
              have : D y (fun y0 _ => f2 (y0 ++ [(d, some t)])) = D y (fun y0 _ => f2 y0) :=
                gDc P D hD y _ _ (fun y0 r _ => hn _ _ _ (by simp))
              rw [this, ← ih]
              simp only [Option.toList]
              rw [gks]
              push_cast
              ring
            | none =>
              rw [M1b P D hD y d _ h1', gHT]
              simp only [Option.toList, List.append_nil]
              by_cases hdc : d = c
              · subst hdc
                have g3 : P.tok d ⊆ held y := g2 rfl
                rw [hcc, hp, if_pos ⟨g3, rfl, rfl⟩]
                have : D y (fun y0 r => r.elim (f2 (y0 ++ [(d, none)]))
                    (fun t => if t ∈ P.tok d then f2 (y0 ++ [(d, some t)])
                      else f2 (y0 ++ [(d, none)]))) =
                    D y (fun y0 r => z * f2 y0 + 1 * (1 * F y0 + (-1) * 1)) := by
                  refine gDc P D hD y _ _ (fun y0 r hr => ?_)
                  have e1 : z * f2 y0 + 1 * (1 * F y0 + (-1) * 1) = f2 (y0 ++ [(d, none)]) := by
                    rw [hcc]; ring
                  rw [e1]
                  cases r with
                  | none => rfl
                  | some t =>
                    simp only [Option.elim]
                    split_ifs with h5
                    · have h6 : ¬ P.tok d ⊆ held y0 := fun h7 => hr t rfl (h7 h5)
                      rw [hcc, hn _ _ _ (by simp), (hC1 y0 h6).1, hF1 y0 h6]; ring
                    · rfl
                rw [this, gDl P D hD y (fun y0 _ => f2 y0) (fun y0 _ => 1 * F y0 + (-1) * 1) z 1,
                  gDl P D hD y (fun y0 _ => F y0) (fun _ _ => 1) 1 (-1), M1c P D hD y 1]
                have h9 := hF2 y g3
                linear_combination z * ih - h9
              · rw [hn _ _ _ (by simp [hdc]), hp, if_neg (by simp [hdc]), ← ih]
                have : D y (fun y0 r => r.elim (f2 (y0 ++ [(d, none)]))
                    (fun t => if t ∈ P.tok d then f2 (y0 ++ [(d, some t)])
                      else f2 (y0 ++ [(d, none)]))) =
                    D y (fun y0 r => f2 y0) := by
                  refine gDc P D hD y _ _ (fun y0 r hr => ?_)
                  cases r with
                  | none => exact hn _ _ _ (by simp [hdc])
                  | some t =>
                    simp only [Option.elim]
                    split_ifs with h5
                    · exact hn _ _ _ (by simp)
                    · exact hn _ _ _ (by simp [hdc])
                rw [this]
        have gC4 (P : Params C T) (c : C) (s z : ℂ) (lc : ℂ) (hz : lc * (1 - z) = s)
            (F f2 p : CState C T → ℂ)
            (hF1 : ∀ y, ¬ P.tok c ⊆ held y → F y = 1)
            (f0 : f2 [] = 0) (p0 : p [] = 0)
            (hf : ∀ y d o, f2 (y ++ [(d, o)]) = if P.tok c ⊆ held y then
                (if d = c ∧ o = none then z * f2 y + F y - 1 else f2 y) else 0)
            (hp : ∀ y d o, p (y ++ [(d, o)]) = if P.tok c ⊆ held y ∧ d = c ∧ o = none then
                z * p y + F y else p y) :
            ∀ y,
              (∀ i (h : i < y.length), (y[i]'h).2 = none → P.tok (y[i]'h).1 ⊆ held (y.take i)) →
              s * (p y - f2 y) = lc * (1 - z ^ (y.count (c, none))) := by
          have hC1 := gC1 P c z F f2 p f0 p0 hf hp
          intro y
          induction y using List.reverseRecOn with
          | nil => intro _; simp [f0, p0]
          | append_singleton y w ih =>
            obtain ⟨d, o⟩ := w
            intro h2
            obtain ⟨g1, g2⟩ := gGd P y _ h2
            have ih := ih g1
            rw [hf, hp, List.count_append, List.count_singleton]
            by_cases hw : d = c ∧ o = none
            · obtain ⟨rfl, rfl⟩ := hw
              have g3 := g2 rfl
              rw [if_pos ⟨g3, rfl, rfl⟩, if_pos g3, if_pos ⟨rfl, rfl⟩]
              simp only [beq_self_eq_true, if_true, pow_succ]
              linear_combination z * ih - hz
            · rw [if_neg hw, if_neg (fun q => hw q.2)]
              have : ((d, o) == (c, (none : Option T))) = false := by
                simpa using hw
              rw [this]
              simp only [Bool.false_eq_true, if_false, add_zero]
              rw [← ih]
              split_ifs with h3
              · rfl
              · rw [(hC1 y h3).1]
        have gLt (P : Params C T) (hS : P.Standing) (S : Finset T) (t : T) : 0 ≤ lamTok P S t :=
          Finset.sum_nonneg fun d _ => mul_nonneg (hS.1 d).le (hS.2.2.1 d S t)
        have gLt0 (P : Params C T) (hS : P.Standing) (S : Finset T) (t : T) (h : t ∈ S) :
            lamTok P S t = 0 :=
          Finset.sum_eq_zero fun d _ => by
            rw [hS.2.2.2.1 d S t (by simp [h]), mul_zero]
        have gn0 (P : Params C T) : piLam P [] = 1 ∧ piK P [] = 1 :=
          ⟨Fin.prod_univ_zero _, Fin.prod_univ_zero _⟩
        have gpl (P : Params C T) (l : List T) (t : T) :
            piLam P (l ++ [t]) = piLam P l * lamTok P l.toFinset t := by
          have key : ∀ m : List T, piLam P m = ∏ j ∈ range m.length, 
              (m[j]?).elim 1 (fun u => lamTok P (m.take j).toFinset u) := by
            intro m
            rw [← Fin.prod_univ_eq_prod_range (fun j => (m[j]?).elim 1 (fun u => lamTok P (m.take j).toFinset u))]
            refine Finset.prod_congr rfl fun j _ => ?_
            simp
          rw [key, key, List.length_append, List.length_singleton, Finset.prod_range_succ]
          congr 1
          · refine Finset.prod_congr rfl fun j hj => ?_
            rw [Finset.mem_range] at hj
            rw [List.take_append_of_le_length hj.le, List.getElem?_append_left hj]
          · simp
        have gplN (P : Params C T) (hS : P.Standing) (l : List T) : 0 ≤ piLam P l :=
          Finset.prod_nonneg fun j _ => gLt P hS _ _
        have gkN (P : Params C T) (hS : P.Standing) (l : List T) : 0 ≤ kfun P l :=
          Finset.sum_nonneg fun j _ => hS.2.2.2.2.2.1 _
        have gpK (P : Params C T) (hk : KPos P) (l : List T) (hl : l.Nodup) : 0 < piK P l := by
          refine Finset.prod_pos fun j _ => hk _ (hl.sublist (List.take_sublist _ _)) ?_
          intro h
          have := congrArg List.length h
          have hj := j.2
          simp at this
        have gU (P : Params C T) (hS : P.Standing) (S : Finset T) : 0 ≤ lamU P S :=
          Finset.sum_nonneg fun d _ => (hS.1 d).le
        have gwN (P : Params C T) (hS : P.Standing) (hk : KPos P) (x : State T) : 0 ≤ weight P x := by
          unfold weight weightL
          have hx : (toks x.1).Nodup := x.2
          refine mul_nonneg (mul_nonneg (div_nonneg (gplN P hS _) (gpK P hk _ hx).le) ?_) ?_
          · exact Finset.prod_nonneg fun j _ => pow_nonneg (div_nonneg (gU P hS _) (gkN P hS _)) _
          · refine Finset.prod_nonneg fun j hj => ?_
            rw [Finset.mem_Icc] at hj
            exact (inv_pos.2 (hS.2.2.2.2.2.2 j hj.1)).le
        have gpz (P : Params C T) (hS : P.Standing) (hk : KPos P) (hstab : Summable (weight P)) :
            piZero P ≠ 0 := by
          have h1 : weight P (State.empty : State T) = 1 := by
            have e1 : (∏ j : Fin ([] : List (T × ℕ)).length,
                alpha P ((toks ([] : List (T × ℕ))).take (j + 1)) ^ (([] : List (T × ℕ)).get j).2) = 1 :=
              Fin.prod_univ_zero _
            unfold weight weightL State.empty
            rw [e1]
            simp [toks, phi, (gn0 P).1, (gn0 P).2]
          have h2 : weight P (State.empty : State T) ≤ ∑' x, weight P x :=
            hstab.le_tsum _ (fun x _ => gwN P hS hk x)
          unfold piZero
          apply inv_ne_zero
          rw [h1] at h2
          linarith
        have gC6 (P : Params C T) (c : C) (hS : P.Standing) (hk : KPos P) (hstab : Summable (weight P))
           (s : ℂ) (e : ℝ) (he0 : 0 < e)
          (he : ∀ j, (P.tok c).card + 1 ≤ j → P.eta j = e)
          (hsum : Summable (fun x : State T => (commonFactor P x.1 : ℂ) *
                ∏ j : Fin x.1.length,
                  ((alpha P ((toks x.1).take (j + 1)) : ℂ) *
                    (1 - s * (if P.tok c ⊆ ((toks x.1).take (j + 1)).toFinset then 1 else 0) /
                      (lamU P ((toks x.1).take (j + 1)).toFinset : ℂ))) ^ (x.1.get j).2))
           (l : List T) (t : T) (hl : (l ++ [t]).Nodup) (hp : piLam P (l ++ [t]) ≠ 0)
           (hc : P.tok c ⊆ (l ++ [t]).toFinset) :
           ‖(alpha P (l ++ [t]) : ℂ) * (1 - s / (lamU P (l ++ [t]).toFinset : ℂ)) / (e : ℂ)‖ < 1 := by
          set r : ℂ := (alpha P (l ++ [t]) : ℂ) * (1 - s / (lamU P (l ++ [t]).toFinset : ℂ)) with hr
          let X : ℕ → State T := fun m => ⟨l.map (fun u => (u, 0)) ++ [(t, m)], by
            simpa [List.map_append, Function.comp_def] using hl⟩
          have hXi : Function.Injective X := by
            intro a b h
            have := congrArg Subtype.val h
            simpa [X] using this
          have htk : ∀ m, toks (X m).1 = l ++ [t] := by
            intro m
            simp [X, toks, Function.comp_def]
          have hlen : ∀ m, (X m).1.length = l.length + 1 := by intro m; simp [X]
          have hcard : (P.tok c).card ≤ l.length + 1 := by
            calc _ ≤ (l ++ [t]).toFinset.card := Finset.card_le_card hc
              _ ≤ (l ++ [t]).length := List.toFinset_card_le _
              _ = _ := by simp
          have hprod : ∀ m, (∏ j : Fin (X m).1.length,
                  ((alpha P ((toks (X m).1).take (j + 1)) : ℂ) *
                    (1 - s * (if P.tok c ⊆ ((toks (X m).1).take (j + 1)).toFinset then 1 else 0) /
                      (lamU P ((toks (X m).1).take (j + 1)).toFinset : ℂ))) ^ ((X m).1.get j).2) = r ^ m := by
            intro m
            rw [htk]
            have e1 : ∀ j : Fin (X m).1.length, ((X m).1.get j).2 = if j.val = l.length then m else 0 := by
              intro j
              have hj : j.val < l.length + 1 := lt_of_lt_of_eq j.2 (hlen m)
              simp only [X, List.get_eq_getElem]
              rw [List.getElem_append]
              split_ifs with h3 h4 h4
              · simp at h3; omega
              · simp
              · simp
              · simp at h3; omega
            rw [Finset.prod_congr rfl (fun j _ => by rw [e1 j])]
            rw [Fin.prod_univ_eq_prod_range (fun j => ((alpha P ((l ++ [t]).take (j + 1)) : ℂ) *
                    (1 - s * (if P.tok c ⊆ ((l ++ [t]).take (j + 1)).toFinset then 1 else 0) /
                      (lamU P ((l ++ [t]).take (j + 1)).toFinset : ℂ))) ^ (if j = l.length then m else 0))
                    (X m).1.length, hlen, Finset.prod_range_succ]
            rw [Finset.prod_eq_one, one_mul, if_pos rfl]
            · rw [List.take_of_length_le (by simp), if_pos hc, mul_one]
            · intro j hj
              rw [Finset.mem_range] at hj
              rw [show (if j = l.length then m else 0) = 0 from if_neg hj.ne, pow_zero]
          obtain ⟨K, hK0, hK⟩ : ∃ K : ℝ, K ≠ 0 ∧ ∀ m, commonFactor P (X m).1 = K * (e⁻¹)^m := by
            refine ⟨piZero P * (piLam P (l ++ [t]) / piK P (l ++ [t])) *
              (∏ j ∈ Icc 1 (l.length + 1), (P.eta j)⁻¹), ?_, ?_⟩
            · refine mul_ne_zero (mul_ne_zero (gpz P hS hk hstab)
                (div_ne_zero hp (gpK P hk _ hl).ne')) ?_
              refine Finset.prod_ne_zero_iff.2 fun j hj => ?_
              rw [Finset.mem_Icc] at hj
              exact inv_ne_zero (hS.2.2.2.2.2.2 j hj.1).ne'
            · intro m
              unfold commonFactor
              rw [htk, hlen]
              congr 1
              have : ((X m).1.map Prod.snd).sum = m := by
                simp [X, Function.comp_def]
              rw [this, Finset.prod_congr rfl (g := fun _ => e⁻¹)]
              · simp
              · intro j hj
                rw [Finset.mem_Icc] at hj
                rw [he _ (by omega)]
          clear_value r
          have h2 := hsum.comp_injective hXi
          have h3 : ((fun x : State T => (commonFactor P x.1 : ℂ) *
                ∏ j : Fin x.1.length,
                  ((alpha P ((toks x.1).take (j + 1)) : ℂ) *
                    (1 - s * (if P.tok c ⊆ ((toks x.1).take (j + 1)).toFinset then 1 else 0) /
                      (lamU P ((toks x.1).take (j + 1)).toFinset : ℂ))) ^ (x.1.get j).2) ∘ X) =
              fun m => (K : ℂ) * (r / e) ^ m := by
            funext m
            simp only [Function.comp]
            rw [hprod m, hK]
            push_cast
            rw [div_eq_mul_inv, mul_pow]
            ring
          rw [h3] at h2
          rw [summable_mul_left_iff (by exact_mod_cast hK0)] at h2
          exact summable_geometric_iff_norm_lt_one.1 h2
        have gC5 (P : Params C T) (c : C) (V : CState C T → ℝ)
          (hVn : ∀ y d, V (y ++ [(d, none)]) =
            if P.tok d ⊆ held y then V y * P.lam d / kfun P (heldToks y) else 0)
          (hVs : ∀ y d t, V (y ++ [(d, some t)]) =
            if d = c then V y * lamTok P (held y) t / kfun P (heldToks y ++ [t]) else 0) :
          ∀ y, V y ≠ 0 → piLam P (heldToks y) ≠ 0 := by
          intro y
          induction y using List.reverseRecOn with
          | nil => intro _; simp [heldToks, (gn0 P).1]
          | append_singleton y w ih =>
            obtain ⟨d, o⟩ := w
            intro h
            cases o with
            | none =>
              rw [hVn] at h
              rw [gHT]
              simp only [Option.toList, List.append_nil]
              apply ih
              intro h0; simp [h0] at h
            | some t =>
              rw [hVs] at h
              rw [gHT]
              simp only [Option.toList]
              rw [gpl]
              refine mul_ne_zero (ih ?_) ?_
              · intro h0; simp [h0] at h
              · intro h0; apply h; unfold held; simp [h0]
        have gLs (P : Params C T) (c : C) (V : CState C T → ℝ)
          (hVn : ∀ y d, V (y ++ [(d, none)]) =
            if P.tok d ⊆ held y then V y * P.lam d / kfun P (heldToks y) else 0)
          (hVs : ∀ y d t, V (y ++ [(d, some t)]) =
            if d = c then V y * lamTok P (held y) t / kfun P (heldToks y ++ [t]) else 0) 
          (n : ℕ) (g : CState C T → ℂ) :
          ∑ y : Fin (n+1) → C × Option T, (V (List.ofFn y) : ℂ) * g (List.ofFn y) =
          ∑ y : Fin n → C × Option T, (V (List.ofFn y) : ℂ) * (
            (∑ d, if P.tok d ⊆ held (List.ofFn y) then
              (P.lam d : ℂ) / kfun P (heldToks (List.ofFn y)) * g (List.ofFn y ++ [(d, none)]) else 0) +
            ∑ t, (lamTok P (held (List.ofFn y)) t : ℂ) / kfun P (heldToks (List.ofFn y) ++ [t]) *
              g (List.ofFn y ++ [(c, some t)])) := by
          rw [E1 (C × Option T) n (fun y => (V y : ℂ) * g y)]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Fintype.sum_prod_type, Finset.sum_congr rfl (fun d _ => Fintype.sum_option _),
            Finset.sum_add_distrib, mul_add]
          congr 1
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [hVn]
            split_ifs
            · push_cast; ring
            · simp
          · rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.sum_eq_single c]
            · rw [hVs, if_pos rfl]; push_cast; ring
            · intro d _ hd
              rw [hVs, if_neg hd]; simp
            · simp
        have gTW (α : Type) [Fintype α] (W : List α → ℝ) (hWs : Summable W) (hW0 : ∀ y, 0 ≤ W y)
            (g : List α → ℂ) (B : ℝ) (hg : ∀ y, ‖g y‖ ≤ B) :
            Filter.Tendsto (fun n => ∑ y : Fin n → α, (W (List.ofFn y) : ℂ) * g (List.ofFn y))
              Filter.atTop (nhds 0) := by
          have h1 : Summable (fun x : Σ n, Fin n → α => W (List.ofFn x.2)) := by
            have := (List.equivSigmaTuple (α := α)).symm.summable_iff.2 hWs
            exact this
          have h2 := h1.sigma.tendsto_atTop_zero
          have h3 : Filter.Tendsto (fun n => B * ∑ y : Fin n → α, W (List.ofFn y)) Filter.atTop (nhds 0) := by
            have := h2.const_mul B
            simpa [tsum_fintype] using this
          refine squeeze_zero_norm (fun n => ?_) h3
          refine (norm_sum_le _ _).trans ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun y _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW0 _), mul_comm]
          exact mul_le_mul_of_nonneg_right (hg _) (hW0 _)
        have M7 (P : Params C T) (c : C) (hS : P.Standing) (h1 : Condition1 P) (h2 : Condition2 P) (hk : KPos P) (hstab : Summable (weight P))
          (D : CState C T → (CState C T → Option T → ℂ) → ℂ)
          (hD : ∀ y f, D y f = ∑ i : Fin y.length, ((y.get i).2).elim 0 (fun t =>
            (P.s (heldToks (y.take (i.val+1))) : ℂ) * f (passToken P t (y.eraseIdx i.val))
              (if t ∈ held (passToken P t (y.eraseIdx i.val)) then none else some t)))
          (s : ℂ) (hs : 0 < s.re) (e : ℝ) (he0 : 0 < e)
          (he : ∀ j, (P.tok c).card + 1 ≤ j → P.eta j = e)
          (hsum : Summable (fun x : State T => (commonFactor P x.1 : ℂ) *
                ∏ j : Fin x.1.length,
                  ((alpha P ((toks x.1).take (j + 1)) : ℂ) *
                    (1 - s * (if P.tok c ⊆ ((toks x.1).take (j + 1)).toFinset then 1 else 0) /
                      (lamU P ((toks x.1).take (j + 1)).toFinset : ℂ))) ^ (x.1.get j).2))
          (rho : CState C T → CState C T)
          (hrho : ∀ y, rho y = y.map (fun p => (p.2.elim p.1 (fun _ => c), p.2)))
          (V : CState C T → ℝ) (hV0 : V [] = 1)
          (hVn : ∀ y d, V (y ++ [(d, none)]) =
            if P.tok d ⊆ held y then V y * P.lam d / kfun P (heldToks y) else 0)
          (hVs : ∀ y d t, V (y ++ [(d, some t)]) =
            if d = c then V y * lamTok P (held y) t / kfun P (heldToks y ++ [t]) else 0)
          (hM2 : ∀ n (f : CState C T → Option T → ℂ), (∀ y r, f (rho y) r = f y r) →
            ∑ y : Fin (n+1) → C × Option T, (V (List.ofFn y) : ℂ) * D (List.ofFn y) f =
            ∑ y : Fin n → C × Option T, (V (List.ofFn y) : ℂ) *
              ((lamU P (held (List.ofFn y)) : ℂ) * f (List.ofFn y) none +
                ∑ t, (lamTok P (held (List.ofFn y)) t : ℂ) * f (List.ofFn y) (some t)))
          (F : CState C T → ℂ) (hF1 : ∀ y, ¬ P.tok c ⊆ held y → F y = 1)
          (hF2 : ∀ y, P.tok c ⊆ held y → (s + e * (kfun P (heldToks y) : ℂ)) * F y =
            e * D y (fun y0 _ => F y0))
          (hFb : ∀ y, ‖F y‖ ≤ 1)
          (hFr : ∀ y, F (rho y) = F y)
          (W : CState C T → ℝ) (hW : ∀ y, W y = V y * ∏ j ∈ Icc 1 y.length, (P.eta j)⁻¹)
          (hWs : Summable W) :
          Filter.Tendsto (fun L => ∑ n ∈ range (L+1), ∑ y : Fin n → C × Option T, (W (List.ofFn y) : ℂ) *
            (F (List.ofFn y) - (1 - s / (P.lam c : ℂ)) ^ ((List.ofFn y).count (c, none))))
            Filter.atTop (nhds 0) := by
          have hlc : 0 < P.lam c := hS.1 c
          obtain ⟨z, hzd⟩ : ∃ z : ℂ, z = 1 - s / (P.lam c : ℂ) := ⟨_, rfl⟩
          have hlc0 : (P.lam c : ℂ) ≠ 0 := by exact_mod_cast hlc.ne'
          have hz : (P.lam c : ℂ) * (1 - z) = s := by rw [hzd]; field_simp; ring
          rw [← hzd]
          obtain ⟨f2, p, f0, p0, hf, hp⟩ := gEx P c z F
          have hC1 := gC1 P c z F f2 p f0 p0 hf hp
          have hC2 := gC2 P c z F f2 rho hrho hFr f0 hf
          have hC3 := gC3 P c D hD s z e F f2 p hF1 hF2 f0 p0 hf hp
          have hC4 := gC4 P c s z (P.lam c) hz F f2 p hF1 f0 p0 hf hp
          have hC5 := gC5 P c V hVn hVs
          have hM0 := M0 P c hS V hV0 hVn hVs
          have hVN := M0n P c hS hk V hV0 hVn hVs
          obtain ⟨r, hr⟩ : ∃ r : CState C T → ℂ, ∀ y, r y = (z - 1) * f2 y + F y - 1 := ⟨_, fun _ => rfl⟩
          have hr0 : ∀ y, ¬ P.tok c ⊆ held y → r y = 0 := by
            intro y h; rw [hr, (hC1 y h).1, hF1 y h]; ring
          have hnn : ∀ y d, f2 (y ++ [(d, none)]) = f2 y + if d = c then r y else 0 := by
            intro y d
            rw [hf]
            by_cases h : P.tok c ⊆ held y
            · rw [if_pos h]
              by_cases h' : d = c
              · rw [if_pos ⟨h', rfl⟩, if_pos h', hr]; ring
              · rw [if_neg (fun q => h' q.1), if_neg h', add_zero]
            · rw [if_neg h, (hC1 y h).1, hr0 y h]; simp
          have hnt : ∀ y d t, f2 (y ++ [(d, some t)]) = f2 y := by
            intro y d t
            rw [hf]
            split_ifs with h3 h4
            · simp at h4
            · rfl
            · exact (hC1 y h3).1.symm
          obtain ⟨w, hw⟩ : ∃ w : ℕ → ℝ, ∀ n, w n = ∏ j ∈ Icc 1 n, (P.eta j)⁻¹ := ⟨_, fun _ => rfl⟩
          have hwS : ∀ n, (P.tok c).card ≤ n → w (n+1) = w n * e⁻¹ := by
            intro n hn
            rw [hw, hw, Finset.prod_Icc_succ_top (by omega), he _ (by omega)]
          have hWV : ∀ n (y : Fin n → C × Option T), (W (List.ofFn y) : ℂ) = w n * V (List.ofFn y) := by
            intro n y
            rw [hW, hw, List.length_ofFn]; push_cast; ring
          have hwN : ∀ n, 0 ≤ w n := by
            intro n
            rw [hw]
            refine Finset.prod_nonneg fun j hj => ?_
            rw [Finset.mem_Icc] at hj
            exact (inv_pos.2 (hS.2.2.2.2.2.2 j hj.1)).le
          have hWN : ∀ y, 0 ≤ W y := by
            intro y
            rw [hW, ← hw]
            exact mul_nonneg (hVN y) (hwN _)
          have hkne : ∀ y d, V y ≠ 0 → P.tok d ⊆ held y → (kfun P (heldToks y) : ℂ) ≠ 0 := by
            intro y d hV hd
            have : 0 < kfun P (heldToks y) := by
              refine hk _ (hM0 y hV).1 ?_
              intro h0
              obtain ⟨t, ht⟩ := hS.2.1 d
              have := hd ht
              simp [held, h0] at this
            exact_mod_cast this.ne'
          have hkt : ∀ y t, V y ≠ 0 → lamTok P (held y) t ≠ 0 →
              (kfun P (heldToks y ++ [t]) : ℂ) ≠ 0 := by
            intro y t hV ht
            have h5 : t ∉ held y := fun h => ht (gLt0 P hS _ _ h)
            have : 0 < kfun P (heldToks y ++ [t]) := by
              refine hk _ ?_ (by simp)
              refine List.Nodup.append (hM0 y hV).1 (by simp) ?_
              simpa [held] using h5
            exact_mod_cast this.ne'
          -- S1
          have S1 : ∀ y, V y ≠ 0 → s * p y + P.lam c * r y =
              P.lam c * (F y - z ^ (y.count (c, none))) := by
            intro y hV
            have := hC4 y (hM0 y hV).2.1
            rw [hr]
            linear_combination this - f2 y * hz
          -- arrivals
          have hlU : ∀ S, (lamU P S : ℂ) = ∑ d, if P.tok d ⊆ S then (P.lam d : ℂ) else 0 := by
            intro S
            unfold lamU
            rw [Finset.sum_filter]
            push_cast
            exact Finset.sum_congr rfl fun d _ => by split_ifs <;> simp
          have hsd : ∀ y, (∑ d, if P.tok d ⊆ held y then (P.lam d : ℂ) * f2 (y ++ [(d, none)]) else 0) =
              lamU P (held y) * f2 y + P.lam c * r y := by
            intro y
            have e1 : ∀ d, (if P.tok d ⊆ held y then (P.lam d : ℂ) * f2 (y ++ [(d, none)]) else 0) =
                (if P.tok d ⊆ held y then (P.lam d : ℂ) else 0) * f2 y +
                  if d = c then (P.lam c : ℂ) * r y else 0 := by
              intro d
              rw [hnn]
              by_cases h : P.tok d ⊆ held y
              · rw [if_pos h, if_pos h]
                by_cases h' : d = c
                · subst h'; simp; ring
                · simp [h']
              · rw [if_neg h, if_neg h]
                by_cases h' : d = c
                · subst h'; simp [hr0 y h]
                · simp [h']
            rw [Finset.sum_congr rfl (fun d _ => e1 d), Finset.sum_add_distrib, ← Finset.sum_mul, ← hlU]
            simp
          have S2 : ∀ n, ∑ y : Fin (n+1) → C × Option T, (V (List.ofFn y) : ℂ) * (s * p (List.ofFn y)) =
              -e * ∑ y : Fin n → C × Option T, (V (List.ofFn y) : ℂ) * (P.lam c * r (List.ofFn y)) := by
            intro n
            have e1 : ∀ y, (V y : ℂ) * (s * p y) =
                e * ((V y : ℂ) * D y (fun y0 _ => f2 y0) - (V y : ℂ) * (kfun P (heldToks y) * f2 y)) := by
              intro y
              by_cases hV : V y = 0
              · simp [hV]
              · rw [← hC3 y (hM0 y hV).1 (hM0 y hV).2.1]; ring
            rw [Finset.sum_congr rfl (fun y _ => e1 _), ← Finset.mul_sum, Finset.sum_sub_distrib,
              hM2 n (fun y _ => f2 y) (fun y _ => hC2 y),
              gLs P c V hVn hVs n (fun y => kfun P (heldToks y) * f2 y), ← Finset.sum_sub_distrib,
              neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
            congr 1
            refine Finset.sum_congr rfl fun y _ => ?_
            generalize List.ofFn y = y
            by_cases hV : V y = 0
            · simp [hV]
            have a1 : (∑ d, if P.tok d ⊆ held y then (P.lam d : ℂ) / kfun P (heldToks y) *
                (kfun P (heldToks (y ++ [(d, none)])) * f2 (y ++ [(d, none)])) else 0) =
                lamU P (held y) * f2 y + P.lam c * r y := by
              rw [← hsd]
              refine Finset.sum_congr rfl fun d _ => ?_
              split_ifs with h
              · have := hkne y d hV h
                rw [gHT]
                simp only [Option.toList, List.append_nil]
                field_simp
              · rfl
            have a2 : (∑ t, (lamTok P (held y) t : ℂ) / kfun P (heldToks y ++ [t]) *
                (kfun P (heldToks (y ++ [(c, some t)])) * f2 (y ++ [(c, some t)]))) =
                ∑ t, (lamTok P (held y) t : ℂ) * f2 y := by
              refine Finset.sum_congr rfl fun t _ => ?_
              by_cases h : lamTok P (held y) t = 0
              · simp [h]
              · have := hkt y t hV h
                rw [gHT, hnt]
                simp only [Option.toList]
                field_simp
            rw [a1, a2]
            ring
          have hshort : ∀ n (y : Fin n → C × Option T), n < (P.tok c).card → ¬ P.tok c ⊆ held (List.ofFn y) := by
            intro n y hn h
            have h3 := Finset.card_le_card h
            have h4 : (held (List.ofFn y)).card ≤ (heldToks (List.ofFn y)).length := List.toFinset_card_le _
            have h5 : (heldToks (List.ofFn y)).length ≤ (List.ofFn y).length := List.length_filterMap_le _ _
            rw [List.length_ofFn] at h5
            omega
          have S3 : ∀ n, (w (n+1) : ℂ) * ∑ y : Fin (n+1) → C × Option T,
              (V (List.ofFn y) : ℂ) * (s * p (List.ofFn y)) =
              -(w n * ∑ y : Fin n → C × Option T, (V (List.ofFn y) : ℂ) * (P.lam c * r (List.ofFn y))) := by
            intro n
            rw [S2]
            by_cases hn : (P.tok c).card ≤ n
            · rw [hwS n hn]
              have : (e : ℂ) ≠ 0 := by exact_mod_cast he0.ne'
              have h7 : (e : ℂ)⁻¹ * e = 1 := inv_mul_cancel₀ this
              have h8 : ∀ R : ℂ, ((w n * e⁻¹ : ℝ) : ℂ) * (-e * R) = -(w n * R) := by
                intro R; push_cast; linear_combination (-(w n : ℂ) * R) * h7
              exact h8 _
            · have : ∑ y : Fin n → C × Option T, (V (List.ofFn y) : ℂ) * (P.lam c * r (List.ofFn y)) = 0 :=
                Finset.sum_eq_zero fun y _ => by rw [hr0 _ (hshort n y (by omega))]; simp
              rw [this]; simp
          have S1' : ∀ n, (P.lam c : ℂ) * ∑ y : Fin n → C × Option T, (W (List.ofFn y) : ℂ) *
              (F (List.ofFn y) - z ^ ((List.ofFn y).count (c, none))) =
              w n * ∑ y : Fin n → C × Option T, (V (List.ofFn y) : ℂ) * (s * p (List.ofFn y)) +
              w n * ∑ y : Fin n → C × Option T, (V (List.ofFn y) : ℂ) * (P.lam c * r (List.ofFn y)) := by
            intro n
            rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [hWV]
            by_cases hV : V (List.ofFn y) = 0
            · simp [hV]
            · linear_combination (-(w n : ℂ) * V (List.ofFn y)) * S1 _ hV
          have S4 : ∀ L, (P.lam c : ℂ) * ∑ n ∈ range (L+1), ∑ y : Fin n → C × Option T,
              (W (List.ofFn y) : ℂ) * (F (List.ofFn y) - z ^ ((List.ofFn y).count (c, none))) =
              w L * ∑ y : Fin L → C × Option T, (V (List.ofFn y) : ℂ) * (P.lam c * r (List.ofFn y)) := by
            intro L
            induction L with
            | zero =>
              rw [Finset.sum_range_one, S1']
              simp [p0]
            | succ L ih =>
              rw [Finset.sum_range_succ, mul_add, ih, S1', S3]
              ring
          -- tokens split
          have hFm : ∀ y, ‖F y - 1‖ ≤ 2 := by
            intro y
            refine (norm_sub_le _ _).trans ?_
            have := hFb y
            rw [norm_one]; linarith
          have hT1 := gTW (C × Option T) W hWs hWN (fun y => F y - 1) 2 hFm
          have hXl : ∀ l : List T, Filter.Tendsto (fun n => ∑ y : Fin n → C × Option T,
              (W (List.ofFn y) : ℂ) * (if heldToks (List.ofFn y) = l then f2 (List.ofFn y) else 0))
              Filter.atTop (nhds 0) := by
            intro l
            by_cases hbad : ∀ y, V y ≠ 0 → heldToks y = l → f2 y = 0
            · have : ∀ n, ∑ y : Fin n → C × Option T, (W (List.ofFn y) : ℂ) *
                  (if heldToks (List.ofFn y) = l then f2 (List.ofFn y) else 0) = 0 := by
                intro n
                refine Finset.sum_eq_zero fun y _ => ?_
                rw [hWV]
                by_cases hV : V (List.ofFn y) = 0
                · simp [hV]
                · split_ifs with h
                  · rw [hbad _ hV h]; simp
                  · simp
              simp only [this]
              exact tendsto_const_nhds
            push_neg at hbad
            induction l using List.reverseRecOn with
            | nil =>
              exfalso
              obtain ⟨y, hV, hy, hy2⟩ := hbad
              apply hy2
              refine (hC1 y ?_).1
              intro h
              obtain ⟨t, ht⟩ := hS.2.1 c
              have := h ht
              simp [held, hy] at this
            | append_singleton l t ih =>
              obtain ⟨y, hV, hy, hy2⟩ := hbad
              have hlN : (l ++ [t]).Nodup := hy ▸ (hM0 y hV).1
              have hlp : piLam P (l ++ [t]) ≠ 0 := hy ▸ hC5 y hV
              have hlc2 : P.tok c ⊆ (l ++ [t]).toFinset := by
                by_contra h
                apply hy2
                refine (hC1 y ?_).1
                unfold held
                rw [hy]; exact h
              have hrho1 := gC6 P c hS hk hstab s e he0 he hsum l t hlN hlp hlc2
              have hXl' : Filter.Tendsto (fun n => ∑ y : Fin n → C × Option T,
                  (W (List.ofFn y) : ℂ) * (if heldToks (List.ofFn y) = l then f2 (List.ofFn y) else 0))
                  Filter.atTop (nhds 0) := by
                by_cases hbad : ∀ y, V y ≠ 0 → heldToks y = l → f2 y = 0
                · have : ∀ n, ∑ y : Fin n → C × Option T, (W (List.ofFn y) : ℂ) *
                      (if heldToks (List.ofFn y) = l then f2 (List.ofFn y) else 0) = 0 := by
                    intro n
                    refine Finset.sum_eq_zero fun y _ => ?_
                    rw [hWV]
                    by_cases hV : V (List.ofFn y) = 0
                    · simp [hV]
                    · split_ifs with h
                      · rw [hbad _ hV h]; simp
                      · simp
                  simp only [this]
                  exact tendsto_const_nhds
                · push_neg at hbad
                  exact ih hbad
              have hkl : (kfun P (l ++ [t]) : ℂ) ≠ 0 := by
                exact_mod_cast (hk _ hlN (by simp)).ne'
              have hUl : (lamU P (l ++ [t]).toFinset : ℂ) ≠ 0 := by
                have : 0 < lamU P (l ++ [t]).toFinset := by
                  unfold lamU
                  refine Finset.sum_pos (fun d _ => hS.1 d) ⟨c, ?_⟩
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  exact hlc2
                exact_mod_cast this.ne'
              have he0' : (e : ℂ) ≠ 0 := by exact_mod_cast he0.ne'
              have hT2 := gTW (C × Option T) W hWs hWN
                (fun y => if heldToks y = l ++ [t] then F y - 1 else 0) 2 (by
                  intro y
                  split_ifs
                  · exact hFm y
                  · simp)
              refine G3 _ (fun n => (e : ℂ)⁻¹ * ((P.lam c : ℂ) / kfun P (l ++ [t])) *
                  (∑ y : Fin n → C × Option T, (W (List.ofFn y) : ℂ) *
                    (if heldToks (List.ofFn y) = l ++ [t] then F (List.ofFn y) - 1 else 0)) +
                  (e : ℂ)⁻¹ * ((lamTok P l.toFinset t : ℂ) / kfun P (l ++ [t])) *
                  (∑ y : Fin n → C × Option T, (W (List.ofFn y) : ℂ) *
                    (if heldToks (List.ofFn y) = l then f2 (List.ofFn y) else 0)))
                _ ((P.tok c).card) hrho1 ?_ ?_
              · intro n hn
                simp only [hWV]
                rw [hwS n hn]
                simp only [mul_assoc (w (n+1) : ℂ), mul_assoc (w n : ℂ), mul_assoc ((w n * e⁻¹ : ℝ) : ℂ)]
                rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
                  gLs P c V hVn hVs n (fun y => if heldToks y = l ++ [t] then f2 y else 0)]
                have key : ∀ y, (V y : ℂ) * (
                    (∑ d, if P.tok d ⊆ held y then (P.lam d : ℂ) / kfun P (heldToks y) *
                      (if heldToks (y ++ [(d, none)]) = l ++ [t] then f2 (y ++ [(d, none)]) else 0) else 0) +
                    ∑ u, (lamTok P (held y) u : ℂ) / kfun P (heldToks y ++ [u]) *
                      (if heldToks (y ++ [(c, some u)]) = l ++ [t] then f2 (y ++ [(c, some u)]) else 0)) =
                    ((alpha P (l ++ [t]) : ℂ) * (1 - s / (lamU P (l ++ [t]).toFinset : ℂ))) *
                      (V y * (if heldToks y = l ++ [t] then f2 y else 0)) +
                    ((P.lam c : ℂ) / kfun P (l ++ [t])) *
                      (V y * (if heldToks y = l ++ [t] then F y - 1 else 0)) +
                    ((lamTok P l.toFinset t : ℂ) / kfun P (l ++ [t])) *
                      (V y * (if heldToks y = l then f2 y else 0)) := by
                  intro y
                  have b2 : (∑ u, (lamTok P (held y) u : ℂ) / kfun P (heldToks y ++ [u]) *
                      (if heldToks (y ++ [(c, some u)]) = l ++ [t] then f2 (y ++ [(c, some u)]) else 0)) =
                      ((lamTok P l.toFinset t : ℂ) / kfun P (l ++ [t])) *
                      (if heldToks y = l then f2 y else 0) := by
                    rw [Finset.sum_eq_single t]
                    · rw [hnt, gHTs]
                      by_cases h : heldToks y = l
                      · simp [h, held]
                      · rw [if_neg h]
                        split_ifs with h6
                        · exact absurd (List.append_inj_left' h6 rfl) h
                        · simp
                    · intro u _ hu
                      rw [gHTs]
                      split_ifs with h6
                      · have := List.append_inj_right' h6 rfl
                        simp at this
                        exact absurd this hu
                      · simp
                    · simp
                  have b1 : (∑ d, if P.tok d ⊆ held y then (P.lam d : ℂ) / kfun P (heldToks y) *
                      (if heldToks (y ++ [(d, none)]) = l ++ [t] then f2 (y ++ [(d, none)]) else 0) else 0) =
                      ((alpha P (l ++ [t]) : ℂ) * (1 - s / (lamU P (l ++ [t]).toFinset : ℂ))) *
                      (if heldToks y = l ++ [t] then f2 y else 0) +
                    ((P.lam c : ℂ) / kfun P (l ++ [t])) *
                      (if heldToks y = l ++ [t] then F y - 1 else 0) := by
                    simp only [gHT, Option.toList, List.append_nil]
                    by_cases h : heldToks y = l ++ [t]
                    · simp only [if_pos h]
                      have e5 : (∑ d, if P.tok d ⊆ held y then (P.lam d : ℂ) / kfun P (heldToks y) *
                          f2 (y ++ [(d, none)]) else 0) = (kfun P (heldToks y) : ℂ)⁻¹ *
                          (lamU P (held y) * f2 y + P.lam c * r y) := by
                        rw [← hsd, Finset.mul_sum]
                        refine Finset.sum_congr rfl fun d _ => ?_
                        split_ifs
                        · ring
                        · simp
                      rw [e5, hr]
                      have e6 : held y = (l ++ [t]).toFinset := by unfold held; rw [h]
                      rw [e6, h]
                      unfold alpha
                      push_cast
                      field_simp
                      linear_combination (-f2 y) * hz
                    · simp [h]
                  rw [b1, b2]
                  ring
                rw [Finset.sum_congr rfl (fun y _ => key (List.ofFn y)), Finset.sum_add_distrib,
                  Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
                push_cast
                ring
              · have q1 := hT2.const_mul ((e : ℂ)⁻¹ * ((P.lam c : ℂ) / kfun P (l ++ [t])))
                have q2 := hXl'.const_mul ((e : ℂ)⁻¹ * ((lamTok P l.toFinset t : ℂ) / kfun P (l ++ [t])))
                have q3 := q1.add q2
                simpa using q3
          have hT3 : Filter.Tendsto (fun n => ∑ y : Fin n → C × Option T,
              (W (List.ofFn y) : ℂ) * f2 (List.ofFn y)) Filter.atTop (nhds 0) := by
            have q : Filter.Tendsto (fun n => ∑ l : {l : List T // l.Nodup}, ∑ y : Fin n → C × Option T,
              (W (List.ofFn y) : ℂ) * (if heldToks (List.ofFn y) = l.1 then f2 (List.ofFn y) else 0))
              Filter.atTop (nhds (∑ l : {l : List T // l.Nodup}, 0)) :=
              tendsto_finset_sum _ (fun l _ => hXl l.1)
            rw [Finset.sum_const_zero] at q
            refine q.congr fun n => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            by_cases hV : V (List.ofFn y) = 0
            · simp [hWV, hV]
            · rw [← Finset.mul_sum]
              congr 1
              rw [Finset.sum_eq_single ⟨heldToks (List.ofFn y), (hM0 _ hV).1⟩]
              · simp
              · intro b _ hb
                rw [if_neg]
                intro h
                exact hb (Subtype.ext h.symm)
              · simp
          have hfin := (hT3.const_mul (z - 1)).add hT1
          simp only [mul_zero, add_zero] at hfin
          refine hfin.congr fun L => ?_
          apply mul_left_cancel₀ hlc0
          rw [S4, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [hWV, hr]
          ring
        have Y1 : ∀ (α β : Type) (b0 : β) (step : List α → β → α → β), ∃ V : List α → β, V [] = b0 ∧
            ∀ y w, V (y ++ [w]) = step y (V y) w := by
          intro α β b0 step
          refine ⟨fun y => List.rec (motive := fun _ => β) b0 (fun w u ih => step u.reverse ih w) y.reverse, rfl, ?_⟩
          intro y w
          simp
        have Y4 : ∀ (S : Type) (f : S → ℂ) (φ : S → ℕ) (a : ℕ → ℂ), Summable f →
            (∀ n, HasSum (fun x => if φ x = n then f x else 0) (a n)) → HasSum a (∑' x, f x) := by
          intro S f φ a hf ha
          have h1 : HasSum (fun p : (Σ n, {x // φ x = n}) => f p.2.1) (∑' x, f x) := by
            have := (Equiv.sigmaFiberEquiv φ).hasSum_iff (f := f) (a := ∑' x, f x)
            exact this.mpr hf.hasSum
          refine h1.sigma (fun n => ?_)
          have h2 := ha n
          have h3 : (fun x => if φ x = n then f x else 0) = Set.indicator {x | φ x = n} f := by
            funext x; simp [Set.indicator_apply]
          rw [h3] at h2
          exact (hasSum_subtype_iff_indicator (s := {x | φ x = n})).mpr h2
        have Y5 : ∀ (α : Type) [Fintype α] (f : List α → ℂ), Summable f →
            HasSum (fun n => ∑ y : Fin n → α, f (List.ofFn y)) (∑' y, f y) := by
          intro α _ f hf
          have h1 : HasSum (fun p : (Σ n, (Fin n → α)) => f (List.ofFn p.2)) (∑' x, f x) := by
            have := (List.equivSigmaTuple (α := α)).symm.hasSum_iff (f := f) (a := ∑' x, f x)
            exact this.mpr hf.hasSum
          exact h1.sigma (fun n => hasSum_fintype _)
        have Y6 : ∀ (α : Type) [Fintype α] (f : List α → ℝ), (∀ y, 0 ≤ f y) →
            Summable (fun n => ∑ y : Fin n → α, f (List.ofFn y)) → Summable f := by
          intro α _ f h0 hf
          have := (List.equivSigmaTuple (α := α)).symm.summable_iff (f := f)
          rw [← this]
          refine (summable_sigma_of_nonneg (fun p => h0 _)).mpr ⟨fun n => (hasSum_fintype _).summable, ?_⟩
          convert hf using 2 with n
          exact tsum_fintype _
        have Y7 : ∀ (f : ℕ → ℝ) (a b : ℕ), ∏ j ∈ Icc 1 (a+b), f j =
            (∏ j ∈ Icc 1 a, f j) * ∏ j ∈ Icc 1 b, f (a+j) := by
          intro f a b
          induction b with
          | zero => simp
          | succ b ih =>
            rw [← add_assoc, Finset.prod_Icc_succ_top (by omega), ih, Finset.prod_Icc_succ_top (by omega)]
            rw [mul_assoc, add_assoc]
        have Y8 (P : Params C T) : ∀ t (l : CState C T), (passToken P t l).length = l.length := by
          intro t l
          induction l with
          | nil => rfl
          | cons a l ih =>
            obtain ⟨d, o⟩ := a
            cases o with
            | none => simp only [passToken]; split_ifs <;> simp [ih]
            | some u => simp [passToken, ih]
        have Y9 (P : Params C T) (D : CState C T → (CState C T → Option T → ℂ) → ℂ)
          (hD : ∀ y f, D y f = ∑ i : Fin y.length, ((y.get i).2).elim 0 (fun t =>
            (P.s (heldToks (y.take (i.val+1))) : ℂ) * f (passToken P t (y.eraseIdx i.val))
              (if t ∈ held (passToken P t (y.eraseIdx i.val)) then none else some t))) : ∀ y f g, (∀ y0 r, y0.length + 1 = y.length → f y0 r = g y0 r) → D y f = D y g := by
          intro y f g hfg
          rw [hD, hD]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          cases h : (y.get i).2 with
          | none => rfl
          | some t =>
            simp only [Option.elim]
            rw [hfg]
            rw [Y8, List.length_eraseIdx_of_lt i.2]
            have := i.2
            omega
        have Y10 (P : Params C T) (D : CState C T → (CState C T → Option T → ℂ) → ℂ)
          (hD : ∀ y f, D y f = ∑ i : Fin y.length, ((y.get i).2).elim 0 (fun t =>
            (P.s (heldToks (y.take (i.val+1))) : ℂ) * f (passToken P t (y.eraseIdx i.val))
              (if t ∈ held (passToken P t (y.eraseIdx i.val)) then none else some t))) (hS : P.Standing) : ∀ y f, (∀ y r, ‖f y r‖ ≤ 1) → ‖D y f‖ ≤ kfun P (heldToks y) := by
          intro y f hf
          have h1 := M1c P D hD y 1
          rw [hD] at h1
          have h2 : (∑ i : Fin y.length, ((y.get i).2).elim 0 (fun t => P.s (heldToks (y.take (i.val+1)))) : ℝ) = kfun P (heldToks y) := by
            have : ((∑ i : Fin y.length, ((y.get i).2).elim 0 (fun t => P.s (heldToks (y.take (i.val+1)))) : ℝ) : ℂ) = (kfun P (heldToks y) : ℂ) := by
              rw [mul_one] at h1
              rw [← h1, Complex.ofReal_sum]
              refine Finset.sum_congr rfl (fun i _ => ?_)
              cases h : (y.get i).2 <;> simp
            exact_mod_cast this
          rw [← h2, hD]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
          cases h : (y.get i).2 with
          | none => simp
          | some t =>
            simp only [Option.elim, norm_mul]
            have h3 : 0 ≤ P.s (heldToks (y.take (i.val+1))) := hS.2.2.2.2.2.1 _
            rw [Complex.norm_real, Real.norm_of_nonneg h3]
            exact mul_le_of_le_one_right h3 (hf _ _)
        have Y11 (P : Params C T) (c : C) (D : CState C T → (CState C T → Option T → ℂ) → ℂ)
          (hD : ∀ y f, D y f = ∑ i : Fin y.length, ((y.get i).2).elim 0 (fun t =>
            (P.s (heldToks (y.take (i.val+1))) : ℂ) * f (passToken P t (y.eraseIdx i.val))
              (if t ∈ held (passToken P t (y.eraseIdx i.val)) then none else some t)))
          (hS : P.Standing) (s : ℂ) (hs : 0 < s.re) (e : ℝ) (he0 : 0 < e)
          (rho : CState C T → CState C T)
          (hrho : ∀ y, rho y = y.map (fun p => (p.2.elim p.1 (fun _ => c), p.2))) :
          ∃ F : CState C T → ℂ, (∀ y, ¬ P.tok c ⊆ held y → F y = 1) ∧
          (∀ y, P.tok c ⊆ held y → (s + e * (kfun P (heldToks y) : ℂ)) * F y =
            e * D y (fun y0 _ => F y0)) ∧ (∀ y, ‖F y‖ ≤ 1) ∧ (∀ y, F (rho y) = F y) := by
          have hheld : ∀ y, heldToks (rho y) = heldToks y := by
            intro y
            rw [hrho]
            unfold heldToks
            rw [List.filterMap_map]
            rfl
          have hk0 : ∀ l, 0 ≤ kfun P l := fun l => Finset.sum_nonneg (fun _ _ => hS.2.2.2.2.2.1 _)
          have hlow : ∀ l, 0 < s.re + e * kfun P l := fun l => by
            have := mul_nonneg he0.le (hk0 l); linarith
          have hnorm : ∀ l, s.re + e * kfun P l ≤ ‖s + e * (kfun P l : ℂ)‖ := fun l => by
            have := Complex.re_le_norm (s + e * (kfun P l : ℂ))
            simpa using this
          have hne : ∀ l, s + e * (kfun P l : ℂ) ≠ 0 := fun l => by
            rw [← norm_pos_iff]; exact lt_of_lt_of_le (hlow l) (hnorm l)
          let Fs : ℕ → CState C T → ℂ := fun n => Nat.rec (fun _ => 1) (fun _ f y =>
            if P.tok c ⊆ held y then e * D y (fun y0 _ => f y0) / (s + e * (kfun P (heldToks y) : ℂ)) else 1) n
          have Fs0 : ∀ y, Fs 0 y = 1 := fun y => rfl
          have FsS : ∀ n y, Fs (n+1) y = if P.tok c ⊆ held y then e * D y (fun y0 _ => Fs n y0) / (s + e * (kfun P (heldToks y) : ℂ)) else 1 := fun n y => rfl
          have hb : ∀ n y, ‖Fs n y‖ ≤ 1 := by
            intro n
            induction n with
            | zero => intro y; simp [Fs0]
            | succ n ih =>
              intro y
              rw [FsS]
              split_ifs with h
              · rw [norm_div, div_le_one (lt_of_lt_of_le (hlow _) (hnorm _)), norm_mul, Complex.norm_real, Real.norm_of_nonneg he0.le]
                have h1 := Y10 P D hD hS y (fun y0 _ => Fs n y0) (fun y r => ih y)
                have h2 := mul_le_mul_of_nonneg_left h1 he0.le
                have h3 := hnorm (heldToks y)
                linarith
              · simp
          have hr : ∀ n y, Fs n (rho y) = Fs n y := by
            intro n
            induction n with
            | zero => intro y; simp [Fs0]
            | succ n ih =>
              intro y
              rw [FsS, FsS]
              have h1 : held (rho y) = held y := by unfold held; rw [hheld]
              rw [h1, hheld, M1e P c D hD rho hrho y (fun y0 _ => Fs n y0) (fun y r => ih y)]
          have hlen : ∀ y, (rho y).length = y.length := fun y => by rw [hrho, List.length_map]
          refine ⟨fun y => Fs y.length y, ?_, ?_, fun y => hb _ _, ?_⟩
          · intro y hy
            show Fs y.length y = 1
            cases y.length with
            | zero => exact Fs0 y
            | succ n => rw [FsS, if_neg hy]
          · intro y hy
            show _ * Fs y.length y = _
            cases hn : y.length with
            | zero =>
              exfalso
              rw [List.length_eq_zero_iff] at hn
              subst hn
              obtain ⟨t, ht⟩ := hS.2.1 c
              have := hy ht
              simp [held, heldToks] at this
            | succ n =>
              rw [FsS, if_pos hy, mul_div_cancel₀ _ (hne _)]
              congr 1
              refine Y9 P D hD y _ _ (fun y0 r h => ?_)
              have : y0.length = n := by omega
              show Fs n y0 = Fs y0.length y0
              rw [this]
          · intro y
            show Fs (rho y).length (rho y) = Fs y.length y
            rw [hlen, hr]
        have Y13 : ∀ (ι : Type) (f g : ι → ℂ) (a b : ℂ), HasSum f a → f = g → a = b → HasSum g b := by
          intro ι f g a b h h1 h2
          rw [← h1, ← h2]; exact h
        have Y12 (P : Params C T) : ∀ x : List (T × ℕ), commonFactor P x = piZero P * (piLam P (toks x) / piK P (toks x)) *
            ∏ j ∈ Icc 1 (phi x), (P.eta j)⁻¹ := by
          intro x
          unfold commonFactor phi
          rw [Y7 (fun j => (P.eta j)⁻¹)]
          ring
        obtain ⟨D, hD⟩ : ∃ D : CState C T → (CState C T → Option T → ℂ) → ℂ, ∀ y f, D y f =
          ∑ i : Fin y.length, ((y.get i).2).elim 0 (fun t =>
          (P.s (heldToks (y.take (i.val+1))) : ℂ) * f (passToken P t (y.eraseIdx i.val))
            (if t ∈ held (passToken P t (y.eraseIdx i.val)) then none else some t)) := ⟨_, fun _ _ => rfl⟩
        obtain ⟨rho, hrho⟩ : ∃ rho : CState C T → CState C T, ∀ y, rho y =
          y.map (fun p => (p.2.elim p.1 (fun _ => c), p.2)) := ⟨_, fun _ => rfl⟩
        obtain ⟨V, hV0, hV⟩ := Y1 (C × Option T) ℝ 1 (fun y v w => w.2.elim
          (if P.tok w.1 ⊆ held y then v * P.lam w.1 / kfun P (heldToks y) else 0)
          (fun t => if w.1 = c then v * lamTok P (held y) t / kfun P (heldToks y ++ [t]) else 0))
        have hVn : ∀ (y : CState C T) d, V (y ++ [(d, none)]) =
          if P.tok d ⊆ held y then V y * P.lam d / kfun P (heldToks y) else 0 := fun y d => hV y (d, none)
        have hVs : ∀ (y : CState C T) d t, V (y ++ [(d, some t)]) =
          if d = c then V y * lamTok P (held y) t / kfun P (heldToks y ++ [t]) else 0 :=
          fun y d t => hV y (d, some t)
        obtain ⟨e, hee⟩ : ∃ e, e = P.eta ((P.tok c).card + 1) := ⟨_, rfl⟩
        have he0 : 0 < e := by rw [hee]; exact hS.2.2.2.2.2.2 _ (by omega)
        have he : ∀ j, (P.tok c).card + 1 ≤ j → P.eta j = e := fun j hj => by rw [hee]; exact hη j hj
        obtain ⟨F, hF1, hF2, hFb, hFr⟩ := Y11 P c D hD hS s hs e he0 rho hrho
        obtain ⟨W, hW⟩ : ∃ W : CState C T → ℝ, ∀ y, W y = V y * ∏ j ∈ Icc 1 y.length, (P.eta j)⁻¹ :=
          ⟨_, fun _ => rfl⟩
        have hM2 := M2 P c hS h1 h2 hk D hD rho hrho V hV0 hVn hVs
        have hηp : ∀ n, 0 < ∏ j ∈ Icc 1 n, (P.eta j)⁻¹ := fun n => Finset.prod_pos (fun j hj =>
          inv_pos.mpr (hS.2.2.2.2.2.2 j (Finset.mem_Icc.mp hj).1))
        have hVnn := M0n P c hS hk V hV0 hVn hVs
        have hWn : ∀ y, 0 ≤ W y := fun y => by rw [hW]; exact mul_nonneg (hVnn y) (hηp _).le
        -- level sums of descriptors
        have hlev : ∀ (s : ℂ) (n : ℕ), HasSum (fun x : State T => if phi x.1 = n then
            ((piLam P (toks x.1) : ℂ) / (piK P (toks x.1) : ℂ)) * (∏ j ∈ Icc 1 (phi x.1), ((P.eta j : ℂ))⁻¹) *
              ∏ j : Fin x.1.length,
                ((alpha P ((toks x.1).take (j + 1)) : ℂ) *
                  (1 - s * (if P.tok c ⊆ ((toks x.1).take (j + 1)).toFinset then 1 else 0) /
                    (lamU P ((toks x.1).take (j + 1)).toFinset : ℂ))) ^ (x.1.get j).2 else 0)
            (∑ y : Fin n → C × Option T, (W (List.ofFn y) : ℂ) *
              (1 - s / (P.lam c : ℂ)) ^ ((List.ofFn y).count (c, none))) := by
          intro s n
          have h := (M6 P c hS hk V hV0 hVn hVs s n).mul_left (∏ j ∈ Icc 1 n, ((P.eta j : ℂ))⁻¹)
          refine Y13 _ _ _ _ _ h ?_ ?_
          · funext x
            split_ifs with hx
            · rw [hx]; ring
            · simp
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun y _ => ?_)
            rw [hW, List.length_ofFn]
            push_cast
            ring
        have hwt : ∀ x : State T, ((weight P x : ℝ) : ℂ) =
            ((piLam P (toks x.1) : ℂ) / (piK P (toks x.1) : ℂ)) * (∏ j ∈ Icc 1 (phi x.1), ((P.eta j : ℂ))⁻¹) *
              ∏ j : Fin x.1.length,
                ((alpha P ((toks x.1).take (j + 1)) : ℂ) *
                  (1 - 0 * (if P.tok c ⊆ ((toks x.1).take (j + 1)).toFinset then 1 else 0) /
                    (lamU P ((toks x.1).take (j + 1)).toFinset : ℂ))) ^ (x.1.get j).2 := by
          intro x
          unfold weight weightL
          push_cast
          simp only [zero_mul, zero_div, sub_zero, mul_one]
          ring
        have hwtC : Summable (fun x : State T => ((weight P x : ℝ) : ℂ)) :=
          Complex.ofRealCLM.summable hstab
        have hmass : HasSum (fun n => ∑ y : Fin n → C × Option T, (W (List.ofFn y) : ℂ))
            (∑' x : State T, ((weight P x : ℝ) : ℂ)) := by
          refine Y4 (State T) (fun x => ((weight P x : ℝ) : ℂ)) (fun x => phi x.1) _ hwtC (fun n => ?_)
          have h := hlev 0 n
          simp only [zero_div, sub_zero, one_pow, mul_one] at h
          convert h using 1
          funext x
          by_cases hx : phi x.1 = n
          · rw [if_pos hx, if_pos hx, hwt x]
          · rw [if_neg hx, if_neg hx]
        have hmassR : HasSum (fun n => ∑ y : Fin n → C × Option T, W (List.ofFn y))
            (∑' x : State T, weight P x) := by
          rw [← Complex.ofReal_tsum] at hmass
          refine Complex.hasSum_ofReal.mp (Y13 _ _ _ _ _ hmass ?_ rfl)
          funext n
          push_cast
          rfl
        have hWs : Summable W := Y6 (C × Option T) W hWn hmassR.summable
        have hWC : Summable (fun y => (W y : ℂ)) := Complex.ofRealCLM.summable hWs
        have hZ : ∑' y, W y = ∑' x : State T, weight P x := by
          have h3 := Y5 (C × Option T) (fun y => (W y : ℂ)) hWC
          have h4 := h3.unique hmass
          rw [← Complex.ofReal_tsum, ← Complex.ofReal_tsum] at h4
          exact_mod_cast h4
        have hpi : ((∑' y, W y : ℝ) : ℂ)⁻¹ = (piZero P : ℂ) := by
          unfold piZero
          rw [hZ]
          push_cast
          rfl
        have hWF : Summable (fun y => (W y : ℂ) * F y) := by
          refine Summable.of_norm_bounded (g := W) hWs (fun y => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hWn y)]
          exact mul_le_of_le_one_right (hWn y) (hFb y)
        have hlst : lstW P Q c s = (piZero P : ℂ) * ∑' y, (W y : ℂ) * F y := by
          rw [← hpi, ← M5 P c hS hk Q hQ D hD e he rho hrho V hV0 hVn hVs hM2 W hW hWs F hFb hFr]
          unfold lstW
          refine tsum_congr (fun y => ?_)
          by_cases hy : Valid P y
          · rw [M4 P c hS hk D hD s hs e he0 he F hF1 hF2 hFb y hy]
          · rw [hQ.2.2.1 y hy]; simp
        have hlim := M7 P c hS h1 h2 hk hstab D hD s hs e he0 he hsum rho hrho V hV0 hVn hVs hM2 F hF1
          hF2 hFb hFr W hW hWs
        have hA := (Y5 (C × Option T) _ hWF).tendsto_sum_nat
        have hB : HasSum (fun n => (piZero P : ℂ) * ∑ y : Fin n → C × Option T, (W (List.ofFn y) : ℂ) *
              (1 - s / (P.lam c : ℂ)) ^ ((List.ofFn y).count (c, none))) _ :=
          Y4 (State T) _ (fun x => phi x.1) _ hsum (fun n => by
            have h := (hlev s n).mul_left (piZero P : ℂ)
            refine Y13 _ _ _ _ _ h ?_ rfl
            funext x
            by_cases hx : phi x.1 = n
            · rw [if_pos hx, if_pos hx, Y12]
              push_cast
              ring
            · rw [if_neg hx, if_neg hx, mul_zero])
        have hB' := hB.tendsto_sum_nat
        have hC := (hA.comp (Filter.tendsto_add_atTop_nat 1)).const_mul (piZero P : ℂ)
        have hB'' := hB'.comp (Filter.tendsto_add_atTop_nat 1)
        have hD' := hC.sub hB''
        have hE := hlim.const_mul (piZero P : ℂ)
        have hEq := tendsto_nhds_unique hD' (by
          convert hE using 1
          funext L
          simp only [Function.comp]
          rw [← Finset.mul_sum, ← mul_sub, ← Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl (fun n _ => ?_)
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun y _ => ?_)
          ring)
        rw [mul_zero, sub_eq_zero] at hEq
        rw [hlst, hEq]
        exact hsum.hasSum

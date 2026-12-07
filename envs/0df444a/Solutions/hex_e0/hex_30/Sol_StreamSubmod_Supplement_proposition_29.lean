-- Prove2me | solution 1 for StreamSubmod.Supplement.proposition_29
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:01:42.806641+00:00
-- url     : https://prove2.me/submissions/348bf55c-2011-494f-9d34-61b657c6fd3e

import Mathlib
import Definitions.hex_4a.hex_2c.Def_NonmonotoneSubmod_Shared_Submodular
import Definitions.hex_cc.hex_e6.Def_NonmonotoneSubmod_Shared_F
import Definitions.hex_e5.hex_f2.Def_StreamSubmod_optVal
import Definitions.hex_4c.hex_5e.Def_StreamSubmod_IsStream
import Definitions.hex_c9.hex_fd.Def_StreamSubmod_IsApproxOffline
import Definitions.hex_d3.hex_1e.Def_StreamSubmod_Supplement_Basic
import Definitions.hex_8d.hex_bf.Def_StreamSubmod_Supplement_IsRounding
import Definitions.hex_17.hex_19.Def_StreamSubmod_Supplement_Algorithm3

open StreamSubmod
open StreamSubmod.Supplement

open NonmonotoneSubmod.Shared StreamSubmod in
/-- Proposition 29 (Alaluf, Ene, Feldman, Nguyen & Suh, arXiv:1911.12959v3, p.27): Algorithm 3 is a
semi-streaming algorithm storing `O(k/p)` elements. Moreover, for the value of the parameter `c`
given in Corollary 28 (`c = α(1 − p)/(α + 1)`), the output set produced by this algorithm has an
expected value of at least `ατ(1 − p)/(α + 1)`.

**Formalization Note.** The stored elements after a prefix `L` of the stream are those of
`supp(x)` for `x = alg3Run f k p c τ L` (proof of Observation 21, p.23); the empty prefix is
included, and the storage bound holds for every `c > 0`. The constant `C` of `O(·)` is universal:
it is chosen before the ground set, `f`, `k`, `p`, `c`, `α` and `τ`. The output is the better
of `S₁ = R ω' x̂` and `S₂ = Off ω (supp x̂)`, with independent seeds; the expectation is
`Σ_ω Σ_ω' μ(ω) ν(ω') f(output)`. Appendix C assumes `(1 − ε/8) · f(OPT) ≤ τ ≤ f(OPT)` (p.21);
this result does not involve `ε` and is stated under `0 ≤ τ ≤ f(OPT)`. -/
theorem solution :
    ∃ C : ℝ, 0 < C ∧
      ∀ (E : Type) [Fintype E] [DecidableEq E] (f : Finset E → ℝ), (∀ S, 0 ≤ f S) →
      Submodular f →
      ∀ k : ℕ, 1 ≤ k → ∀ p : ℝ, 0 < p → p < 1 →
      (∀ c : ℝ, 0 < c → ∀ τ : ℝ, 0 ≤ τ → τ ≤ optVal f k →
        ∀ σ : List E, IsStream σ →
        ∀ L, L <+: σ → ((supp (alg3Run f k p c τ L)).card : ℝ) ≤ C * (k : ℝ) / p) ∧
      (∀ α : ℝ, 0 < α → α ≤ 1 →
        ∀ (Ω : Type) [Fintype Ω] (μ : Ω → ℝ) (Off : Ω → Finset E → Finset E),
        IsApproxOffline f k α μ Off →
        ∀ (Ω' : Type) [Fintype Ω'] (ν : Ω' → ℝ) (R : Ω' → (E → ℝ) → Finset E),
        IsRounding f k ν R →
        ∀ τ : ℝ, 0 ≤ τ → τ ≤ optVal f k →
        ∀ σ : List E, IsStream σ →
        let c := α * (1 - p) / (α + 1)
        α * τ * (1 - p) / (α + 1) ≤
          ∑ ω, ∑ ω', μ ω * ν ω' * f (alg3Out f k p c τ Off R σ ω ω')) := by
            refine ⟨2, by norm_num, ?_⟩
            intro E _ _ f hf0 hf k hk p hp0 hp1
            obtain ⟨G, hG⟩ : ∃ G : (Finset E → ℝ) → Finset E → (E → ℝ) → ℝ, ∀ g A x,
                G g A x = ∑ U ∈ A.powerset, g U * ∏ i ∈ A, (if i ∈ U then x i else 1 - x i) :=
              ⟨_, fun _ _ _ => rfl⟩
            have hG_rec : ∀ g A x a, a ∉ A → G g (insert a A) x =
                x a * G (fun U => g (insert a U)) A x + (1 - x a) * G g A x := by
              intro g A x a ha
              rw [hG, hG, hG, Finset.sum_powerset_insert ha, add_comm, Finset.mul_sum, Finset.mul_sum]
              congr 1
              · apply Finset.sum_congr rfl; intro U hU
                rw [Finset.mem_powerset] at hU
                rw [Finset.prod_insert ha, if_pos (Finset.mem_insert_self a U)]
                have : ∏ i ∈ A, (if i ∈ insert a U then x i else 1 - x i)
                    = ∏ i ∈ A, (if i ∈ U then x i else 1 - x i) := by
                  apply Finset.prod_congr rfl; intro i hi
                  have : i ≠ a := fun h => ha (h ▸ hi)
                  simp [Finset.mem_insert, this]
                rw [this]; ring
              · apply Finset.sum_congr rfl; intro U hU
                rw [Finset.mem_powerset] at hU
                have : a ∉ U := fun h => ha (hU h)
                rw [Finset.prod_insert ha, if_neg this]; ring
            have hG_empty : ∀ g x, G g ∅ x = g ∅ := by intro g x; simp [hG]
            have hG_congr : ∀ g A x y, (∀ i ∈ A, x i = y i) → G g A x = G g A y := by
              intro g A x y h
              simp only [hG]
              apply Finset.sum_congr rfl; intro U _
              congr 1
              apply Finset.prod_congr rfl; intro i hi; rw [h i hi]
            have hG_add : ∀ g h A x, G (fun U => g U + h U) A x = G g A x + G h A x := by
              intro g h A x; simp only [hG, add_mul, Finset.sum_add_distrib]
            have hG_sub : ∀ g h A x, G (fun U => g U - h U) A x = G g A x - G h A x := by
              intro g h A x; simp only [hG, sub_mul, Finset.sum_sub_distrib]
            have hG_const : ∀ c A x, G (fun _ => c) A x = c := by
              intro c A x
              induction A using Finset.induction_on with
              | empty => simp [hG]
              | insert a A ha ih => rw [hG_rec _ _ _ _ ha, ih]; ring
            have hG_mono : ∀ A g h x, (∀ i ∈ A, 0 ≤ x i ∧ x i ≤ 1) → (∀ U ⊆ A, g U ≤ h U) →
                G g A x ≤ G h A x := by
              intro A
              induction A using Finset.induction_on with
              | empty => intro g h x _ hgh; rw [hG_empty, hG_empty]; exact hgh ∅ (by simp)
              | insert a A ha ih =>
                intro g h x hx hgh
                rw [hG_rec _ _ _ _ ha, hG_rec _ _ _ _ ha]
                have hxA : ∀ i ∈ A, 0 ≤ x i ∧ x i ≤ 1 := fun i hi => hx i (Finset.mem_insert_of_mem hi)
                have h1 := ih (fun U => g (insert a U)) (fun U => h (insert a U)) x hxA
                  (fun U hU => hgh _ (Finset.insert_subset_insert a hU))
                have h2 := ih g h x hxA (fun U hU => hgh _ (hU.trans (Finset.subset_insert a A)))
                have ha0 := hx a (Finset.mem_insert_self a A)
                have := mul_le_mul_of_nonneg_left h1 ha0.1
                have := mul_le_mul_of_nonneg_left h2 (by linarith : (0:ℝ) ≤ 1 - x a)
                linarith
            have hG_anti : ∀ A h x y, (∀ i ∈ A, 0 ≤ x i ∧ x i ≤ y i ∧ y i ≤ 1) →
                (∀ U V, U ⊆ V → V ⊆ A → h V ≤ h U) → G h A y ≤ G h A x := by
              intro A
              induction A using Finset.induction_on with
              | empty => intro h x y _ _; rw [hG_empty, hG_empty]
              | insert a A ha ih =>
                intro h x y hxy hh
                rw [hG_rec _ _ _ _ ha, hG_rec _ _ _ _ ha]
                have hxA : ∀ i ∈ A, 0 ≤ x i ∧ x i ≤ y i ∧ y i ≤ 1 :=
                  fun i hi => hxy i (Finset.mem_insert_of_mem hi)
                have h1 := ih (fun U => h (insert a U)) x y hxA
                  (fun U V hUV hVA => hh _ _ (Finset.insert_subset_insert a hUV)
                    (Finset.insert_subset_insert a hVA))
                have h2 := ih h x y hxA (fun U V hUV hVA => hh _ _ hUV (hVA.trans (Finset.subset_insert a A)))
                have h3 := hG_mono A (fun U => h (insert a U)) h x
                  (fun i hi => ⟨(hxA i hi).1, (hxA i hi).2.1.trans (hxA i hi).2.2⟩)
                  (fun U hU => hh _ _ (Finset.subset_insert a U) (Finset.insert_subset_insert a hU))
                have ha0 := hxy a (Finset.mem_insert_self a A)
                have := mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ y a)
                have := mul_le_mul_of_nonneg_left h2 (by linarith : (0:ℝ) ≤ 1 - y a)
                have := mul_le_mul_of_nonneg_left (by linarith : (0:ℝ) ≤ G h A x - G (fun U => h (insert a U)) A x) (by linarith : (0:ℝ) ≤ y a - x a)
                nlinarith
            have hG_M : ∀ A g x b, Submodular g → (∀ i ∈ A, 0 ≤ x i ∧ x i ≤ 1) → 0 ≤ b → b ≤ 1 →
                (1 - b) * g ∅ + b * G g A x ≤ G g A (fun i => b * x i) := by
              intro A
              induction A using Finset.induction_on with
              | empty => intro g x b _ _ _ _; rw [hG_empty, hG_empty]; linarith
              | insert a A ha ih =>
                intro g x b hg hx hb0 hb1
                have hxA : ∀ i ∈ A, 0 ≤ x i ∧ x i ≤ 1 := fun i hi => hx i (Finset.mem_insert_of_mem hi)
                have hga : Submodular (fun U => g (insert a U)) := by
                  intro S T
                  simpa only [Finset.insert_union_distrib, Finset.insert_inter_distrib] using
                    hg (insert a S) (insert a T)
                have IH1 := ih (fun U => g (insert a U)) x b hga hxA hb0 hb1
                have IH2 := ih g x b hg hxA hb0 hb1
                have key := hG_mono A (fun U => g (insert a U)) (fun U => g U + (g {a} - g ∅)) x hxA
                  (fun U hU => by
                    have hU' : a ∉ U := fun h => ha (hU h)
                    have := hg U {a}
                    have e1 : U ∪ {a} = insert a U := by ext y; simp [or_comm]
                    have e2 : U ∩ {a} = ∅ := by
                      ext y; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty,
                        iff_false, not_and]; rintro h rfl; exact hU' h
                    rw [e1, e2] at this; linarith)
                rw [hG_add, hG_const] at key
                have h_ins : (insert a ∅ : Finset E) = {a} := by simp
                simp only [h_ins] at IH1
                rw [hG_rec _ _ _ _ ha, hG_rec _ _ _ _ ha]
                have ha0 := hx a (Finset.mem_insert_self a A)
                have hbx : 0 ≤ b * x a := mul_nonneg hb0 ha0.1
                have hbx1 : b * x a ≤ 1 := by nlinarith
                have h1 := mul_le_mul_of_nonneg_left IH1 hbx
                have h2 := mul_le_mul_of_nonneg_left IH2 (by linarith : (0:ℝ) ≤ 1 - b * x a)
                have h3 := mul_le_mul_of_nonneg_left key
                  (mul_nonneg (mul_nonneg hb0 (by linarith : (0:ℝ) ≤ 1 - b)) ha0.1)
                linarith
            have hG_L1 : ∀ A f' x T, G f' A (fun i => if i ∈ T then 1 else x i)
                = G (fun U => f' (U ∪ (T ∩ A))) A x := by
              intro A
              induction A using Finset.induction_on with
              | empty => intro f' x T; rw [hG_empty, hG_empty]; simp
              | insert a A ha ih =>
                intro f' x T
                rw [hG_rec _ _ _ _ ha, hG_rec _ _ _ _ ha, ih, ih]
                by_cases haT : a ∈ T
                · simp only [if_pos haT, Finset.inter_insert_of_mem haT, Finset.insert_union,
                    Finset.union_insert, Finset.insert_idem]
                  ring
                · simp only [if_neg haT, Finset.inter_insert_of_notMem haT, Finset.insert_union]
            have hFG : ∀ g x, F g x = G g Finset.univ x := by
              intro g x; rw [hG, Finset.powerset_univ]; rfl
            have hdec : ∀ g x e, F g x = x e * G (fun U => g (insert e U)) (Finset.univ.erase e) x
                + (1 - x e) * G g (Finset.univ.erase e) x := by
              intro g x e
              rw [hFG, ← hG_rec _ _ _ _ (Finset.notMem_erase e _), Finset.insert_erase (Finset.mem_univ e)]
            have hpd : ∀ x e, (∀ i, 0 ≤ x i ∧ x i ≤ 1) →
                partialDeriv f x e = G (fun U => f (insert e U) - f U) (Finset.univ.erase e) x := by
              intro x e hx
              unfold partialDeriv
              rw [hdec _ _ e, hdec _ _ e, hG_sub]
              have hA : ∀ i ∈ Finset.univ.erase e, max (x i) (ind {e} i) = x i := by
                intro i hi; have : i ≠ e := Finset.ne_of_mem_erase hi; simp [ind, this, (hx i).1]
              have hB : ∀ i ∈ Finset.univ.erase e, min (x i) (ind (Finset.univ \ {e}) i) = x i := by
                intro i hi; have : i ≠ e := Finset.ne_of_mem_erase hi; simp [ind, this, (hx i).2]
              rw [hG_congr _ _ _ x hA, hG_congr _ _ _ x hA, hG_congr _ _ _ x hB, hG_congr _ _ _ x hB]
              have h1 : max (x e) (ind {e} e) = 1 := by simp [ind, (hx e).2]
              have h2 : min (x e) (ind (Finset.univ \ {e}) e) = 0 := by simp [ind, (hx e).1]
              simp only [h1, h2]
              ring
            have hAff : ∀ z e t, (∀ i, 0 ≤ z i ∧ z i ≤ 1) →
                F f (Function.update z e t) = F f z + (t - z e) * partialDeriv f z e := by
              intro z e t hz
              have H : ∀ i ∈ Finset.univ.erase e, Function.update z e t i = z i :=
                fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
              rw [hpd z e hz, hG_sub, hdec _ (Function.update z e t) e, hdec _ z e, Function.update_self,
                hG_congr _ _ (Function.update z e t) z H, hG_congr _ _ (Function.update z e t) z H]
              ring
            have hDerMono : ∀ x z e, (∀ i, 0 ≤ x i ∧ x i ≤ z i ∧ z i ≤ 1) →
                partialDeriv f z e ≤ partialDeriv f x e := by
              intro x z e h
              rw [hpd z e (fun i => ⟨(h i).1.trans (h i).2.1, (h i).2.2⟩),
                hpd x e (fun i => ⟨(h i).1, (h i).2.1.trans (h i).2.2⟩)]
              apply hG_anti _ _ x z (fun i _ => h i)
              intro U V hUV hV
              have heV : e ∉ V := fun h' => Finset.notMem_erase e _ (hV h')
              have := hf (insert e U) V
              have e1 : insert e U ∪ V = insert e V := by
                rw [Finset.insert_union, Finset.union_eq_right.mpr hUV]
              have e2 : insert e U ∩ V = U := by
                rw [Finset.insert_inter_of_notMem heV, Finset.inter_eq_left.mpr hUV]
              rw [e1, e2] at this; linarith
            have hFnn : ∀ (g : Finset E → ℝ) (x : E → ℝ), (∀ U, 0 ≤ g U) → (∀ i, 0 ≤ x i ∧ x i ≤ 1) → 0 ≤ F g x := by
              intro g x hg hx; rw [hFG]
              have := hG_mono Finset.univ (fun _ => 0) g x (fun i _ => hx i) (fun U _ => hg U)
              rwa [hG_const] at this
            have hrun_append : ∀ c τ L e, alg3Run f k p c τ (L ++ [e])
                = alg3Step f k p c τ (alg3Run f k p c τ L) e := by
              intro c τ L e; simp [alg3Run, List.foldl_append]
            have hl1_add : ∀ (x : E → ℝ) e δ, l1 (fun i => x i + δ * ind {e} i) = l1 x + δ := by
              intro x e δ; simp [l1, ind, Finset.sum_add_distrib]
            have hupd : ∀ (x : E → ℝ) e δ, (fun i => x i + δ * ind {e} i) = Function.update x e (x e + δ) := by
              intro x e δ; funext i
              by_cases h : i = e
              · subst h; simp [ind]
              · simp [ind, h, Function.update_of_ne h]
            have hinv : ∀ c τ : ℝ, ∀ L : List E, ∀ x : E → ℝ, L.Nodup → x = alg3Run f k p c τ L →
                (∀ e, 0 ≤ x e ∧ x e ≤ p) ∧ (∀ e, e ∉ L → x e = 0) ∧ l1 x ≤ k ∧
                c * τ / k * l1 x ≤ F f x ∧
                (l1 x < k → ∀ e ∈ L, x e = 0 → ∀ z : E → ℝ, (∀ i, x i ≤ z i ∧ z i ≤ 1) →
                  partialDeriv f z e < c * τ / k) ∧
                (p * (supp x).card ≤ l1 x ∨ (l1 x = k ∧ p * (supp x).card ≤ k + p)) := by
              intro c τ L
              induction L using List.reverseRecOn with
              | nil =>
                intro x _ hx
                have hx0 : x = fun _ => 0 := hx
                subst hx0
                have hl : l1 (fun _ : E => (0:ℝ)) = 0 := by simp [l1]
                have hs : supp (fun _ : E => (0:ℝ)) = ∅ := by simp [supp]
                refine ⟨fun e => ⟨le_refl _, hp0.le⟩, fun e _ => rfl, ?_, ?_, ?_, ?_⟩
                · rw [hl]; positivity
                · rw [hl, mul_zero]; exact hFnn f _ hf0 (fun i => ⟨le_refl _, zero_le_one⟩)
                · intro _ e he; simp at he
                · left; rw [hl, hs]; simp
              | append_singleton L e ih =>
                intro x hnd hx
                rw [hrun_append] at hx
                have hL : L.Nodup := hnd.sublist (List.sublist_append_left _ _)
                have he : e ∉ L := fun h => List.disjoint_of_nodup_append hnd h (List.mem_singleton_self e)
                obtain ⟨i1, i2, i3, i4, i5, i6⟩ := ih (alg3Run f k p c τ L) hL rfl
                generalize alg3Run f k p c τ L = y at *
                have hye : y e = 0 := i2 e he
                have hy01 : ∀ i, 0 ≤ y i ∧ y i ≤ 1 := fun i => ⟨(i1 i).1, (i1 i).2.trans hp1.le⟩
                unfold alg3Step at hx
                split_ifs at hx with hacc
                · set δ := min p ((k:ℝ) - l1 y) with hδ
                  have hδ0 : 0 ≤ δ := le_min hp0.le (by linarith)
                  have hδp : δ ≤ p := min_le_left _ _
                  have hδk : δ ≤ k - l1 y := min_le_right _ _
                  have hxl1 : l1 x = l1 y + δ := by rw [hx, hl1_add]
                  have hxu : x = Function.update y e (y e + δ) := by rw [hx, hupd]
                  have hxe : x e = δ := by rw [hxu, Function.update_self, hye, zero_add]
                  have hxo : ∀ i, i ≠ e → x i = y i := fun i hi => by rw [hxu, Function.update_of_ne hi]
                  have hyx : ∀ i, y i ≤ x i := fun i => by
                    by_cases h : i = e
                    · subst h; rw [hxe, hye]; exact hδ0
                    · rw [hxo i h]
                  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
                  · intro i
                    by_cases h : i = e
                    · subst h; rw [hxe]; exact ⟨hδ0, hδp⟩
                    · rw [hxo i h]; exact i1 i
                  · intro i hi
                    have h1 : i ≠ e := fun h => hi (by simp [h])
                    have h2 : i ∉ L := fun h => hi (by simp [h])
                    rw [hxo i h1, i2 i h2]
                  · rw [hxl1]; linarith
                  · have := hAff y e (y e + δ) hy01
                    rw [← hxu] at this
                    rw [this, hxl1, show y e + δ - y e = δ by ring]
                    have := mul_le_mul_of_nonneg_left hacc hδ0
                    linarith
                  · intro hlt e' he' hxe' z hz
                    have hyl : l1 y < k := by linarith
                    rcases List.mem_append.mp he' with h | h
                    · have hne : e' ≠ e := fun h' => he (h' ▸ h)
                      rw [hxo e' hne] at hxe'
                      exact i5 hyl e' h hxe' z (fun i => ⟨(hyx i).trans (hz i).1, (hz i).2⟩)
                    · rw [List.mem_singleton] at h; subst h
                      have hδpos : 0 < δ := lt_min hp0 (by linarith)
                      rw [hxe] at hxe'; linarith
                  · have hsub : supp x ⊆ insert e (supp y) := by
                      intro i
                      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                      intro hi
                      by_cases h : i = e
                      · left; exact h
                      · right; rwa [hxo i h] at hi
                    have hcard : ((supp x).card : ℝ) ≤ (supp y).card + 1 := by
                      have h1 := (Finset.card_le_card hsub).trans (Finset.card_insert_le e (supp y))
                      exact_mod_cast h1
                    rcases i6 with h | ⟨h1, h2⟩
                    · by_cases hδeq : δ = p
                      · left; rw [hxl1, hδeq]; nlinarith
                      · right
                        have : δ = k - l1 y := by
                          rcases min_choice p ((k:ℝ) - l1 y) with h' | h'
                          · exact absurd h' hδeq
                          · exact h'
                        refine ⟨by rw [hxl1, this]; ring, ?_⟩
                        nlinarith
                    · have hδz : δ = 0 := by rw [hδ, h1, sub_self, min_eq_right hp0.le]
                      have hxy : x = y := by
                        funext i
                        by_cases h : i = e
                        · subst h; rw [hxe, hye, hδz]
                        · exact hxo i h
                      right; rw [hxy]; exact ⟨h1, h2⟩
                · subst x
                  refine ⟨i1, ?_, i3, i4, ?_, i6⟩
                  · intro i hi; exact i2 i (fun h => hi (List.mem_append_left _ h))
                  · intro hlt e' he' hxe' z hz
                    rcases List.mem_append.mp he' with h | h
                    · exact i5 hlt e' h hxe' z hz
                    · rw [List.mem_singleton] at h; subst h
                      have := hDerMono y z e' (fun i => ⟨(i1 i).1, (hz i).1, (hz i).2⟩)
                      push_neg at hacc
                      linarith
            have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
            refine ⟨fun c hc τ hτ0 hτ1 σ hσ L hL => ?_, ?_⟩
            · have hnd : L.Nodup := hσ.1.sublist hL.sublist
              obtain ⟨-, -, h3, -, -, h6⟩ := hinv c τ L _ hnd rfl
              rw [le_div_iff₀ hp0]
              rcases h6 with h | ⟨h1, h2⟩ <;> nlinarith
            intro α hα0 hα1 Ω _ μ Off hOff Ω' _ ν R hR τ hτ0 hτ1 σ hσ c
            have hc : c = α * (1 - p) / (α + 1) := rfl
            obtain ⟨xh, hxh⟩ : ∃ xh, xh = alg3Run f k p c τ σ := ⟨_, rfl⟩
            have hout : ∀ ω ω', alg3Out f k p c τ Off R σ ω ω' = better f (R ω' xh) (Off ω (supp xh)) := by
              intro ω ω'; rw [hxh]; rfl
            obtain ⟨i1, i2, i3, i4, i5, -⟩ := hinv c τ σ xh hσ.1 hxh
            clear hinv hrun_append hl1_add hupd hDerMono hpd hdec hG_anti hG_sub hG_congr hG_empty hG_rec
              hFnn hG
            have hxh01 : ∀ i, 0 ≤ xh i ∧ xh i ≤ 1 := fun i => ⟨(i1 i).1, (i1 i).2.trans hp1.le⟩
            obtain ⟨S, hS⟩ : ∃ S, S = supp xh := ⟨_, rfl⟩
            obtain ⟨A, hAdef⟩ : ∃ A, A = ∑ ω', ν ω' * f (R ω' xh) := ⟨_, rfl⟩
            obtain ⟨B, hBdef⟩ : ∃ B, B = ∑ ω, μ ω * f (Off ω S) := ⟨_, rfl⟩
            have hA : F f xh ≤ A := by
              rw [hAdef]; exact hR.approx xh (fun e => (hxh01 e).1) (fun e => (hxh01 e).2) i3
            have hB : ∀ T, T ⊆ S → T.card ≤ k → α * f T ≤ B := by
              intro T hT hTk; rw [hBdef]; exact hOff.approx S T hT hTk
            have hOUT : ∀ l : ℝ, 0 ≤ l → l ≤ 1 → l * A + (1 - l) * B ≤
                ∑ ω, ∑ ω', μ ω * ν ω' * f (alg3Out f k p c τ Off R σ ω ω') := by
              intro l hl0 hl1
              have hpt : ∀ ω ω', l * f (R ω' xh) + (1 - l) * f (Off ω S) ≤
                  f (alg3Out f k p c τ Off R σ ω ω') := by
                intro ω ω'; rw [hout, ← hS]; unfold better
                split_ifs with h <;> nlinarith
              have e1 : ∀ ω, ∑ ω', μ ω * ν ω' * (l * f (R ω' xh) + (1 - l) * f (Off ω S))
                  = μ ω * (l * A + (1 - l) * f (Off ω S)) := by
                intro ω
                calc ∑ ω', μ ω * ν ω' * (l * f (R ω' xh) + (1 - l) * f (Off ω S))
                    = ∑ ω', (μ ω * l * (ν ω' * f (R ω' xh)) + μ ω * (1 - l) * f (Off ω S) * ν ω') := by
                      apply Finset.sum_congr rfl; intro _ _; ring
                  _ = μ ω * l * A + μ ω * (1 - l) * f (Off ω S) * ∑ ω', ν ω' := by
                      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hAdef]
                  _ = _ := by rw [hR.prob_sum]; ring
              have e2 : ∑ ω, μ ω * (l * A + (1 - l) * f (Off ω S)) = l * A + (1 - l) * B := by
                calc ∑ ω, μ ω * (l * A + (1 - l) * f (Off ω S))
                    = ∑ ω, (l * A * μ ω + (1 - l) * (μ ω * f (Off ω S))) := by
                      apply Finset.sum_congr rfl; intro _ _; ring
                  _ = l * A * ∑ ω, μ ω + (1 - l) * B := by
                      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hBdef]
                  _ = _ := by rw [hOff.prob_sum]; ring
              rw [← e2]
              apply Finset.sum_le_sum; intro ω _
              rw [← e1]
              apply Finset.sum_le_sum; intro ω' _
              exact mul_le_mul_of_nonneg_left (hpt ω ω')
                (mul_nonneg (hOff.prob_nonneg ω) (hR.prob_nonneg ω'))
            clear hout hxh i2
            have hk0 : (k:ℝ) ≠ 0 := by positivity
            obtain ⟨O, hOmem, hOeq⟩ := Finset.exists_mem_eq_sup'
              (s := Finset.univ.filter fun S : Finset E => S.card ≤ k) ⟨∅, by simp⟩ f
            have hfO : optVal f k = f O := by unfold optVal; exact hOeq
            have hOk : O.card ≤ k := (Finset.mem_filter.mp hOmem).2
            have hτO : τ ≤ f O := hfO ▸ hτ1
            rcases lt_or_eq_of_le i3 with hlt | heq
            swap
            · have h1 := hOUT 1 (by norm_num) le_rfl
              have h2 : c * τ ≤ F f xh := by
                have := i4; rw [heq, div_mul_cancel₀ _ hk0] at this; exact this
              have h3 : α * τ * (1 - p) / (α + 1) = c * τ := by rw [hc]; ring
              linarith
            clear hAdef hBdef i4 hOmem hOeq hfO hτ1 hk1 hOff
            have hsubT : ∀ T : Finset E, Submodular (fun U => f (U ∪ T)) := by
              intro T S' T'
              have := hf (S' ∪ T) (T' ∪ T)
              have e1 : (S' ∪ T) ∪ (T' ∪ T) = (S' ∪ T') ∪ T := by
                ext y; simp only [Finset.mem_union]; tauto
              have e2 : (S' ∪ T) ∩ (T' ∪ T) = (S' ∩ T') ∪ T := by
                ext y; simp only [Finset.mem_union, Finset.mem_inter]; tauto
              rw [e1, e2] at this
              exact this
            obtain ⟨O₁, hO₁⟩ : ∃ O₁, O₁ = O \ S := ⟨_, rfl⟩
            obtain ⟨O₂, hO₂⟩ : ∃ O₂, O₂ = O ∩ S := ⟨_, rfl⟩
            have hcardO : (O₁.card : ℝ) + O₂.card ≤ k := by
              have := Finset.card_sdiff_add_card_inter O S
              rw [← hO₁, ← hO₂] at this
              have h' : O₁.card + O₂.card ≤ k := by omega
              exact_mod_cast h'
            have hO₂S : O₂ ⊆ S := by rw [hO₂]; exact Finset.inter_subset_right
            have hO₂k : O₂.card ≤ k := by
              have := Finset.card_le_card (show O₂ ⊆ O by rw [hO₂]; exact Finset.inter_subset_left)
              omega
            have hkpos : (0:ℝ) < k := by positivity
            obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = (O₁.card : ℝ) / k := ⟨_, rfl⟩
            have hb0 : 0 ≤ b := by rw [hbdef]; positivity
            have hbk : b * k = O₁.card := by rw [hbdef]; field_simp
            have hb1 : b ≤ 1 := by
              have : (0:ℝ) ≤ O₂.card := by positivity
              rw [hbdef, div_le_one hkpos]; linarith
            obtain ⟨y2, hy2⟩ : ∃ y2 : E → ℝ, y2 = fun i => if i ∈ O₂ then 1 else xh i := ⟨_, rfl⟩
            obtain ⟨yO, hyO⟩ : ∃ yO : E → ℝ, yO = fun i => if i ∈ O then 1 else xh i := ⟨_, rfl⟩
            -- F1
            have F1 : (1 - p) * f O ≤ F f yO := by
              rw [hyO, hFG, hG_L1, Finset.inter_univ]
              have hx' : (fun i => p * (xh i / p)) = xh := funext fun i => by field_simp
              have h01 : ∀ i ∈ (Finset.univ : Finset E), 0 ≤ xh i / p ∧ xh i / p ≤ 1 := by
                intro i _
                exact ⟨div_nonneg (hxh01 i).1 hp0.le, (div_le_one hp0).mpr (i1 i).2⟩
              have := hG_M Finset.univ (fun U => f (U ∪ O)) (fun i => xh i / p) p (hsubT O) h01
                hp0.le hp1.le
              rw [hx'] at this
              have hnn := hG_mono Finset.univ (fun _ => 0) (fun U => f (U ∪ O)) (fun i => xh i / p) h01
                (fun U _ => hf0 _)
              rw [hG_const] at hnn
              simp only [Finset.empty_union] at this
              have := mul_nonneg hp0.le hnn
              linarith
            -- F2
            have F2 : F f yO ≤ F f y2 + b * c * τ := by
              have hstep : ∀ T : Finset E, T ⊆ O₁ →
                  F f (fun i => if i ∈ O₂ ∪ T then 1 else xh i) ≤ F f y2 + T.card * (c * τ / k) := by
                intro T
                induction T using Finset.induction_on with
                | empty => intro _; rw [hy2]; simp
                | insert e T heT ih =>
                  intro hsub
                  have heO1 : e ∈ O₁ := hsub (Finset.mem_insert_self _ _)
                  have ih' := ih ((Finset.subset_insert _ _).trans hsub)
                  obtain ⟨z, hzdef⟩ : ∃ z : E → ℝ, z = fun i => if i ∈ O₂ ∪ T then 1 else xh i := ⟨_, rfl⟩
                  rw [← hzdef] at ih'
                  have hz01 : ∀ i, 0 ≤ z i ∧ z i ≤ 1 := by
                    intro i; rw [hzdef]; simp only []; split_ifs
                    · norm_num
                    · exact hxh01 i
                  have hxz : ∀ i, xh i ≤ z i ∧ z i ≤ 1 := by
                    intro i; refine ⟨?_, (hz01 i).2⟩
                    rw [hzdef]; simp only []; split_ifs
                    · exact (hxh01 i).2
                    · exact le_rfl
                  rw [hO₁] at heO1
                  have heS : e ∉ S := (Finset.mem_sdiff.mp heO1).2
                  have hxe : xh e = 0 := by
                    rw [hS] at heS
                    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at heS
                    linarith [(i1 e).1]
                  have he2 : e ∉ O₂ := fun h => heS (by rw [hO₂] at h; exact (Finset.mem_inter.mp h).2)
                  have hze : z e = 0 := by
                    rw [hzdef]; simp only []; rw [if_neg]; exact hxe
                    simp [he2, heT]
                  have hz' : (fun i => if i ∈ O₂ ∪ insert e T then (1:ℝ) else xh i)
                      = Function.update z e 1 := by
                    funext i
                    by_cases h : i = e
                    · subst h; simp
                    · rw [Function.update_of_ne h, hzdef]
                      simp only [Finset.mem_union, Finset.mem_insert, h, false_or]
                  rw [hz', hAff z e 1 hz01, hze, Finset.card_insert_of_notMem heT]
                  have hpdz : partialDeriv f z e < c * τ / k := i5 hlt e (hσ.2 e) hxe z hxz
                  push_cast
                  linarith
              have := hstep O₁ subset_rfl
              have hO : O₂ ∪ O₁ = O := by
                rw [hO₁, hO₂]; ext y; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
                tauto
              rw [hO, ← hyO] at this
              have e : (O₁.card : ℝ) * (c * τ / k) = b * c * τ := by
                rw [hbdef]; field_simp
              linarith
            -- F3
            have F3 : F f y2 ≤ F f xh + f O₂ := by
              rw [hy2, hFG, hFG, hG_L1, Finset.inter_univ]
              have := hG_mono Finset.univ (fun U => f (U ∪ O₂)) (fun U => f U + f O₂) xh
                (fun i _ => hxh01 i) (fun U _ => by have := hf U O₂; have := hf0 (U ∩ O₂); linarith)
              rw [hG_add, hG_const] at this; exact this
            -- F4
            obtain ⟨y4, hy4⟩ : ∃ y4 : E → ℝ, y4 = fun i => if i ∈ O₂ then 1 else b * xh i := ⟨_, rfl⟩
            have hFy4 : (1 - b) * f O₂ + b * F f y2 ≤ F f y4 := by
              rw [hy4, hy2, hFG, hFG, hG_L1 Finset.univ f (fun i => b * xh i) O₂, hG_L1, Finset.inter_univ]
              have := hG_M Finset.univ (fun U => f (U ∪ O₂)) xh b (hsubT O₂) (fun i _ => hxh01 i) hb0 hb1
              simp only [Finset.empty_union] at this
              exact this
            have hy40 : ∀ e, 0 ≤ y4 e := by
              intro e; rw [hy4]; simp only []; split_ifs
              · norm_num
              · exact mul_nonneg hb0 (hxh01 e).1
            have hy41 : ∀ e, y4 e ≤ 1 := by
              intro e; rw [hy4]; simp only []; split_ifs
              · norm_num
              · have := mul_le_mul hb1 (hxh01 e).2 (hxh01 e).1 zero_le_one; linarith
            have hy4l1 : l1 y4 ≤ k := by
              have h1 : l1 y4 ≤ ∑ i, ((if i ∈ O₂ then (1:ℝ) else 0) + b * xh i) := by
                rw [hy4, l1]; apply Finset.sum_le_sum; intro i _
                split_ifs
                · have := mul_nonneg hb0 (hxh01 i).1; linarith
                · linarith
              have h2 : ∑ i, ((if i ∈ O₂ then (1:ℝ) else 0) + b * xh i) = O₂.card + b * l1 xh := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, l1]; simp
              have h3 : b * l1 xh ≤ b * k := mul_le_mul_of_nonneg_left i3 hb0
              linarith
            have hy4supp : supp y4 ⊆ S := by
              intro i hi
              rw [hS]
              simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              rw [hy4] at hi; simp only [] at hi
              split_ifs at hi with h
              · have := hO₂S h; rw [hS] at this
                simpa [supp] using this
              · by_contra hc'
                push_neg at hc'
                have := mul_le_mul_of_nonneg_left hc' hb0; linarith
            have hB4 : α * F f y4 ≤ B := by
              have hround := hR.approx y4 hy40 hy41 hy4l1
              have hall : ∀ ω', α * f (R ω' y4) ≤ B := fun ω' =>
                hB _ ((hR.subset_supp y4 hy40 hy41 hy4l1 ω').trans hy4supp) (hR.card_le y4 hy40 hy41 hy4l1 ω')
              calc α * F f y4 ≤ α * ∑ ω', ν ω' * f (R ω' y4) := mul_le_mul_of_nonneg_left hround hα0.le
                _ = ∑ ω', ν ω' * (α * f (R ω' y4)) := by
                    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _; ring
                _ ≤ ∑ ω', ν ω' * B := Finset.sum_le_sum fun ω' _ =>
                    mul_le_mul_of_nonneg_left (hall ω') (hR.prob_nonneg ω')
                _ = B := by rw [← Finset.sum_mul, hR.prob_sum, one_mul]
            -- combine
            have hab : 0 ≤ α * (1 - b) := mul_nonneg hα0.le (by linarith)
            have hD : 0 < 1 + α * (1 - b) := by linarith
            have hl0 : 0 ≤ α * (1 - b) / (1 + α * (1 - b)) := by
              apply div_nonneg hab; linarith
            have hl1 : α * (1 - b) / (1 + α * (1 - b)) ≤ 1 := by
              rw [div_le_one hD]; linarith
            have hfin := hOUT _ hl0 hl1
            have hDl : (1 + α * (1 - b)) * (1 + α * (1 - b))⁻¹ = 1 := mul_inv_cancel₀ hD.ne'
            have hcomb : (1 + α * (1 - b)) * (α * (1 - b) / (1 + α * (1 - b)) * A
                + (1 - α * (1 - b) / (1 + α * (1 - b))) * B) = α * (1 - b) * A + B := by
              simp only [div_eq_mul_inv]
              linear_combination (α * (1 - b) * A - α * (1 - b) * B) * hDl
            have key : α * τ * (1 - p) / (α + 1) * (1 + α * (1 - b)) ≤ α * (1 - b) * A + B := by
              have e : α * τ * (1 - p) / (α + 1) * (1 + α * (1 - b)) = α * ((1 - p) * τ - b * c * τ) := by
                have hr : (α + 1) * (α + 1)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
                rw [hc]; simp only [div_eq_mul_inv]
                linear_combination (α * τ * (1 - p)) * hr
              rw [e]
              have m1 := mul_nonneg (mul_nonneg hα0.le (by linarith : (0:ℝ) ≤ 1 - b))
                (by linarith : (0:ℝ) ≤ A - F f y2 + f O₂)
              have m2 := mul_nonneg hα0.le (by have := mul_le_mul_of_nonneg_left hτO (by linarith : (0:ℝ) ≤ 1 - p); linarith : (0:ℝ) ≤ (1 - p) * f O - (1 - p) * τ)
              have m3 := mul_nonneg hα0.le (by linarith : (0:ℝ) ≤ F f y2 + b * c * τ - (1 - p) * f O)
              have m4 := mul_le_mul_of_nonneg_left hFy4 hα0.le
              linarith only [m1, m2, m3, m4, hB4]
            have : α * τ * (1 - p) / (α + 1) ≤ α * (1 - b) / (1 + α * (1 - b)) * A
                + (1 - α * (1 - b) / (1 + α * (1 - b))) * B := by
              refine le_of_mul_le_mul_left ?_ hD
              rw [hcomb]; linarith
            exact this.trans hfin

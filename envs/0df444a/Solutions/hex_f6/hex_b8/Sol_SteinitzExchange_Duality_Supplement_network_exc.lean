-- Prove2me | solution 1 for SteinitzExchange.Duality.Supplement.network_exc
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:24:24.912774+00:00
-- url     : https://prove2.me/submissions/5129290f-e3bf-4171-926e-73bd3a0c4df8

import Mathlib
import Definitions.hex_07.hex_19.Def_SteinitzExchange_Duality_IntegralBaseSet
import Definitions.hex_66.hex_ca.Def_SteinitzExchange_Duality_Exchange
import Definitions.hex_b1.hex_3b.Def_SteinitzExchange_Duality_Supplement_Network

open SteinitzExchange
open SteinitzExchange.Duality
open SteinitzExchange.Duality.Supplement

/-- Murota 1996, p. 305, Theorem 7.2. Let `G = (N, A; V⁺, V⁻)` be a directed graph with disjoint
entrance and exit sets, integer capacities `c̲, c̄ : A → ℤ`, real arc weights `w : A → ℝ`, a finite
nonempty `B⁺ ⊆ ℤ^{V⁺}` and `ω⁺ : B⁺ → ℝ`, and assume that a feasible flow exists. If `ω⁺`
satisfies (EXC), then `ω̃ : B̃ → ℝ` of (7.6),
`ω̃(x) = max{⟨w, φ⟩_A + ω⁺((∂φ)⁺) | φ feasible flow with (∂φ)⁻ = x}`, satisfies (EXC). -/
theorem solution {N A : Type*} [Fintype N] [DecidableEq N] [Fintype A]
    (tail head : A → N) (Vp Vm : Finset N) (hdisj : Disjoint Vp Vm) (lo up : A → ℤ)
    (w : A → ℝ) (Bp : Finset (Vp → ℤ)) (hBp : Bp.Nonempty) (ωp : (Vp → ℤ) → ℝ)
    (hωp : SatisfiesEXC Bp ωp)
    (hfeas : (feasibleFlows tail head Vp Vm lo up Bp).Nonempty) :
    SatisfiesEXC (inducedBase tail head Vp Vm lo up Bp)
      (inducedValue tail head Vp Vm lo up w Bp ωp) := by
        classical
        obtain ⟨E, hE⟩ : ∃ E : Set (N → ℤ) → ((N → ℤ) → ℝ) → Prop, ∀ S f, E S f ↔
            ∀ x ∈ S, ∀ y ∈ S, ∀ u : N, y u < x u →
              ∃ v : N, x v < y v ∧ x - chi u + chi v ∈ S ∧ y + chi u - chi v ∈ S ∧
                f x + f y ≤ f (x - chi u + chi v) + f (y + chi u - chi v) :=
          ⟨fun S f => _, fun _ _ => Iff.rfl⟩
        have chi_app : ∀ u v : N, (chi u : N → ℤ) v = if v = u then 1 else 0 := by
          intro u v; simp [chi, Pi.single_apply]
        -- the core exchange lemma
        have core : ∀ (S : Set (N → ℤ)) (f : (N → ℤ) → ℝ), E S f → ∀ (a b : N), a ≠ b → ∀ (c : ℝ)
            (X Y : N → ℤ), X ∈ S → Y ∈ S → ∀ u : N, 0 < X u - Y u + (chi a u - chi b u) →
            ∃ v : N, X v - Y v + (chi a v - chi b v) < 0 ∧
              ∃ x2 ∈ S, ∃ y2 ∈ S, ∃ i j : ℤ, (i = 0 ∨ i = 1) ∧ (j = 0 ∨ j = 1) ∧
                x2 = X - chi u + chi v + i • (chi a - chi b) ∧
                y2 = Y + chi u - chi v - j • (chi a - chi b) ∧
                f X + f Y ≤ f x2 + f y2 + ((i : ℝ) - j) * c := by
          intro S f hEf a b hab c X Y hX hY u hu
          rw [hE] at hEf
          have hba : b ≠ a := hab.symm
          have haa : (chi a : N → ℤ) a = 1 := by simp [chi_app]
          have hbb : (chi b : N → ℤ) b = 1 := by simp [chi_app]
          have hab0 : (chi a : N → ℤ) b = 0 := by simp [chi_app, hba]
          have hba0 : (chi b : N → ℤ) a = 0 := by simp [chi_app, hab]
          have huu : (chi u : N → ℤ) u = 1 := by simp [chi_app]
          by_cases h1 : Y u < X u
          · obtain ⟨v, hv, hx1, hy1, hf1⟩ := hEf X hX Y hY u h1
            by_cases hDv : X v - Y v + (chi a v - chi b v) < 0
            · exact ⟨v, hDv, _, hx1, _, hy1, 0, 0, by simp, by simp, by simp, by simp, by simpa using hf1⟩
            -- now v = a
            have hva : v = a := by
              by_contra hne
              have : (chi a : N → ℤ) v = 0 := by simp [chi_app, hne]
              have h2 : 0 ≤ (chi b : N → ℤ) v := by rw [chi_app]; split_ifs <;> simp
              omega
            subst hva
            rw [haa, hba0] at hDv
            have hua : u ≠ v := by rintro rfl; omega
            by_cases hDb : X b - Y b + (chi v b - chi b b) < 0
            · refine ⟨b, hDb, _, hx1, _, hy1, 1, 1, by simp, by simp, ?_, ?_, by simpa using hf1⟩
              · module
              · module
            rw [hab0, hbb] at hDb
            by_cases hub : u = b
            · subst hub
              rw [hab0, hbb] at hu
              have hx1v : X v - chi u v + chi v v = X v + 1 := by rw [hba0, haa]; ring
              obtain ⟨t, ht, hx2, hy2, hf2⟩ := hEf _ hx1 _ hy1 v (by
                simp only [Pi.add_apply, Pi.sub_apply]; rw [hba0, haa]; omega)
              simp only [Pi.add_apply, Pi.sub_apply] at ht
              have htv : t ≠ v := by rintro rfl; rw [hba0, haa] at ht; omega
              have hcv : (chi v : N → ℤ) t = 0 := by simp [chi_app, htv]
              have htu : t ≠ u := by rintro rfl; rw [hab0, hbb] at ht; omega
              have hcu : (chi u : N → ℤ) t = 0 := by simp [chi_app, htu]
              rw [hcv, hcu] at ht
              refine ⟨t, by rw [hcv, hcu]; omega, _, hx2, _, hy2, 0, 0, by simp, by simp, ?_, ?_, ?_⟩
              · module
              · module
              · simp only [Int.cast_zero, sub_self, zero_mul, add_zero]; linarith
            -- general case
            have huv0 : (chi u : N → ℤ) v = 0 := by simp [chi_app, hua.symm]
            have hub0 : (chi u : N → ℤ) b = 0 := by simp [chi_app, Ne.symm hub]
            have hvu0 : (chi v : N → ℤ) u = 0 := by simp [chi_app, hua]
            have hbu0 : (chi b : N → ℤ) u = 0 := by simp [chi_app, hub]
            obtain ⟨t, ht, hx2, hy2, hf2⟩ := hEf _ hx1 _ hy1 b (by
                simp only [Pi.add_apply, Pi.sub_apply]; rw [hub0, hab0]; omega)
            simp only [Pi.add_apply, Pi.sub_apply] at ht
            have htv : t ≠ v := by rintro rfl; rw [huv0, haa] at ht; omega
            have htb : t ≠ b := by rintro rfl; rw [hub0, hab0] at ht; omega
            have hcv : (chi v : N → ℤ) t = 0 := by simp [chi_app, htv]
            have hcb : (chi b : N → ℤ) t = 0 := by simp [chi_app, htb]
            by_cases htu : t = u
            swap
            · have hcu : (chi u : N → ℤ) t = 0 := by simp [chi_app, htu]
              rw [hcv, hcu] at ht
              refine ⟨t, by rw [hcv, hcb]; omega, _, hx2, _, hy2, 1, 1, by simp, by simp, ?_, ?_, ?_⟩
              · module
              · module
              · simp only [sub_self, zero_mul, add_zero]; linarith
            subst htu
            rw [hcv, huu] at ht
            -- X + c ∈ S
            have hXc : X + (chi v - chi b) ∈ S := by
              convert hx2 using 1; module
            -- the final exchange
            have key : ∀ s : N, s ≠ t → s ≠ v → s ≠ b → X - chi b + chi s ∈ S →
                (X - chi t + chi s + (chi v - chi b) ∈ S ∧
                  f (X - chi b + chi s) + f (X - chi t + chi v) ≤
                    f X + f (X - chi t + chi s + (chi v - chi b))) ∨
                (X - chi t + chi s ∈ S ∧
                  f (X - chi b + chi s) + f (X - chi t + chi v) ≤
                    f (X + (chi v - chi b)) + f (X - chi t + chi s)) := by
              intro s hst hsv hsb hs
              have e1 : (chi s : N → ℤ) s = 1 := by simp [chi_app]
              have e2 : (chi b : N → ℤ) s = 0 := by simp [chi_app, hsb]
              have e3 : (chi t : N → ℤ) s = 0 := by simp [chi_app, hst]
              have e4 : (chi v : N → ℤ) s = 0 := by simp [chi_app, hsv]
              obtain ⟨r, hr, hr1, hr2, hr3⟩ := hEf _ hs _ hx1 s (by
                simp only [Pi.add_apply, Pi.sub_apply]; rw [e1, e2, e3, e4]; omega)
              simp only [Pi.add_apply, Pi.sub_apply] at hr
              by_cases hrb : r = b
              · subst hrb
                left
                have q1 : X - chi r + chi s - chi s + chi r = X := by module
                have q2 : X - chi t + chi v + chi s - chi r = X - chi t + chi s + (chi v - chi r) := by
                  module
                rw [q1, q2] at hr3
                rw [q2] at hr2
                exact ⟨hr2, hr3⟩
              have hrv : r = v := by
                by_contra hne
                have g1 : (chi b : N → ℤ) r = 0 := by simp [chi_app, hrb]
                have g2 : (chi v : N → ℤ) r = 0 := by simp [chi_app, hne]
                have g3 : 0 ≤ (chi s : N → ℤ) r := by rw [chi_app]; split_ifs <;> simp
                have g4 : 0 ≤ (chi t : N → ℤ) r := by rw [chi_app]; split_ifs <;> simp
                omega
              subst hrv
              right
              have q1 : X - chi b + chi s - chi s + chi r = X + (chi r - chi b) := by module
              have q2 : X - chi t + chi r + chi s - chi r = X - chi t + chi s := by
                module
              rw [q1, q2] at hr3
              rw [q2] at hr2
              exact ⟨hr2, hr3⟩
            by_cases hp : f (X + (chi v - chi b)) + c ≤ f X
            · obtain ⟨s, hs, hs1, hs2, hs3⟩ := hEf X hX _ hy1 b (by
                simp only [Pi.add_apply, Pi.sub_apply]; rw [hub0, hab0]; omega)
              simp only [Pi.add_apply, Pi.sub_apply] at hs
              have hst : s ≠ t := by rintro rfl; rw [huu, hvu0] at hs; omega
              have hsv : s ≠ v := by rintro rfl; rw [huv0, haa] at hs; omega
              have hsb : s ≠ b := by rintro rfl; rw [hub0, hab0] at hs; omega
              have e2 : (chi b : N → ℤ) s = 0 := by simp [chi_app, hsb]
              have e3 : (chi t : N → ℤ) s = 0 := by simp [chi_app, hst]
              have e4 : (chi v : N → ℤ) s = 0 := by simp [chi_app, hsv]
              rw [e3, e4] at hs
              refine ⟨s, by rw [e4, e2]; omega, ?_⟩
              rcases key s hst hsv hsb hs1 with ⟨k1, k2⟩ | ⟨k1, k2⟩
              · refine ⟨_, k1, _, hs2, 1, 1, by simp, by simp, ?_, ?_, ?_⟩
                · module
                · module
                · simp only [sub_self, zero_mul, add_zero]; linarith
              · refine ⟨_, k1, _, hs2, 0, 1, by simp, by simp, ?_, ?_, ?_⟩
                · module
                · module
                · push_cast; linarith
            · obtain ⟨s, hs, hs1, hs2, hs3⟩ := hEf _ hXc _ hy1 v (by
                simp only [Pi.add_apply, Pi.sub_apply]; rw [huv0, haa, hba0]; omega)
              simp only [Pi.add_apply, Pi.sub_apply] at hs
              have hst : s ≠ t := by rintro rfl; rw [huu, hvu0, hbu0] at hs; omega
              have hsv : s ≠ v := by rintro rfl; rw [huv0, haa, hba0] at hs; omega
              have hsb : s ≠ b := by rintro rfl; rw [hub0, hab0, hbb] at hs; omega
              have e2 : (chi b : N → ℤ) s = 0 := by simp [chi_app, hsb]
              have e3 : (chi t : N → ℤ) s = 0 := by simp [chi_app, hst]
              have e4 : (chi v : N → ℤ) s = 0 := by simp [chi_app, hsv]
              rw [e2, e3, e4] at hs
              have q : X + (chi v - chi b) - chi v + chi s = X - chi b + chi s := by module
              rw [q] at hs1 hs3
              refine ⟨s, by rw [e4, e2]; omega, ?_⟩
              rcases key s hst hsv hsb hs1 with ⟨k1, k2⟩ | ⟨k1, k2⟩
              · refine ⟨_, k1, _, hs2, 1, 0, by simp, by simp, ?_, ?_, ?_⟩
                · module
                · module
                · push_cast; linarith
              · refine ⟨_, k1, _, hs2, 0, 0, by simp, by simp, ?_, ?_, ?_⟩
                · module
                · module
                · push_cast; linarith
          · have hua : u = a := by
              by_contra hne
              have : (chi a : N → ℤ) u = 0 := by simp [chi_app, hne]
              have h2 : 0 ≤ (chi b : N → ℤ) u := by rw [chi_app]; split_ifs <;> simp
              omega
            subst hua
            rw [haa, hba0] at hu
            by_cases hDb : X b - Y b + (chi u b - chi b b) < 0
            · refine ⟨b, hDb, _, hX, _, hY, 1, 1, by simp, by simp, ?_, ?_, by simp⟩
              · module
              · module
            rw [hab0, hbb] at hDb
            obtain ⟨t, ht, hx2, hy2, hf2⟩ := hEf _ hX _ hY b (by omega)
            have htv : t ≠ u := by rintro rfl; omega
            have htb : t ≠ b := by rintro rfl; omega
            have hcv : (chi u : N → ℤ) t = 0 := by simp [chi_app, htv]
            have hcb : (chi b : N → ℤ) t = 0 := by simp [chi_app, htb]
            refine ⟨t, by rw [hcv, hcb]; omega, _, hx2, _, hy2, 1, 1, by simp, by simp, ?_, ?_, ?_⟩
            · module
            · module
            · simp only [sub_self, zero_mul, add_zero]; linarith
        obtain ⟨M, hM⟩ : ∃ M : ((N → ℤ) → ℝ → Prop) → Prop, ∀ R, M R ↔
            ∃ f : (N → ℤ) → ℝ, (∀ z r, R z r → r ≤ f z ∧ R z (f z)) ∧ E {z | ∃ r, R z r} f :=
          ⟨fun R => _, fun _ => Iff.rfl⟩
        have unit : ∀ R, M R → ∀ (a b : N) (c : ℝ),
            M (fun z r => R z r ∨ R (z + (chi a - chi b)) (r - c)) := by
          intro R hMR a b c
          rw [hM] at hMR ⊢
          obtain ⟨f, hf, hEf⟩ := hMR
          set S : Set (N → ℤ) := {z | ∃ r, R z r} with hS
          set d : N → ℤ := chi a - chi b with hd
          have hSf : ∀ z, z ∈ S → R z (f z) := fun z ⟨r, hr⟩ => (hf z r hr).2
          obtain ⟨g, hg1, hg2, hg3⟩ : ∃ g : (N → ℤ) → ℝ, (∀ z ∈ S, f z ≤ g z) ∧
              (∀ z, z + d ∈ S → f (z + d) + c ≤ g z) ∧
              (∀ z, (z ∈ S ∨ z + d ∈ S) → (z ∈ S ∧ g z = f z) ∨ (z + d ∈ S ∧ g z = f (z + d) + c)) := by
            refine ⟨fun z => if z ∈ S then if z + d ∈ S then max (f z) (f (z + d) + c) else f z
              else f (z + d) + c, ?_, ?_, ?_⟩
            · intro z hz
              simp only [hz, if_true]
              split_ifs
              · exact le_max_left _ _
              · exact le_rfl
            · intro z hz
              simp only [hz, if_true]
              split_ifs
              · exact le_max_right _ _
              · exact le_rfl
            · intro z hz
              by_cases h1 : z ∈ S
              · by_cases h2 : z + d ∈ S
                · simp only [h1, h2, if_true, true_and]
                  rcases max_choice (f z) (f (z + d) + c) with h | h
                  · left; exact h
                  · right; exact h
                · left; simp [h1, h2]
              · have h2 : z + d ∈ S := by tauto
                right; simp [h1, h2]
          have hS' : {z | ∃ r, R z r ∨ R (z + d) (r - c)} = {z | z ∈ S ∨ z + d ∈ S} := by
            ext z
            constructor
            · rintro ⟨r, h | h⟩
              · exact Or.inl ⟨r, h⟩
              · exact Or.inr ⟨_, h⟩
            · rintro (⟨r, h⟩ | ⟨r, h⟩)
              · exact ⟨r, Or.inl h⟩
              · exact ⟨r + c, Or.inr (by simpa using h)⟩
          refine ⟨g, ?_, ?_⟩
          · have hatt : ∀ z, (z ∈ S ∨ z + d ∈ S) → R z (g z) ∨ R (z + d) (g z - c) := by
              intro z hz
              rcases hg3 z hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · left; rw [h2]; exact hSf z h1
              · right; rw [h2]; simpa using hSf _ h1
            rintro z r (h | h)
            · have hz : z ∈ S := ⟨r, h⟩
              exact ⟨(hf z r h).1.trans (hg1 z hz), hatt z (Or.inl hz)⟩
            · have hz : z + d ∈ S := ⟨_, h⟩
              have h1 := (hf _ _ h).1
              have h2 := hg2 z hz
              exact ⟨by linarith, hatt z (Or.inr hz)⟩
          · rw [hS']
            have hgz : ∀ z z2, z2 ∈ S → ∀ i : ℤ, (i = 0 ∨ i = 1) → z2 = z + i • d →
                (z ∈ {z | z ∈ S ∨ z + d ∈ S}) ∧ f z2 + i * c ≤ g z := by
              rintro z z2 hz2 i (rfl | rfl) rfl
              · simp only [zero_smul, add_zero] at hz2 ⊢
                exact ⟨Or.inl hz2, by simpa using hg1 z hz2⟩
              · simp only [one_smul] at hz2 ⊢
                exact ⟨Or.inr hz2, by simpa using hg2 z hz2⟩
            by_cases hab : a = b
            · have hd0 : d = 0 := by rw [hd, hab, sub_self]
              have hgf : ∀ z ∈ S, g z = f z + max 0 c := by
                intro z hz
                have h1 := hg1 z hz
                have h2 := hg2 z (by simpa [hd0] using hz)
                have h3 := hg3 z (Or.inl hz)
                rw [hd0, add_zero] at h2 h3
                rcases le_total 0 c with hc | hc
                · rw [max_eq_right hc]
                  rcases h3 with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
                · rw [max_eq_left hc]
                  rcases h3 with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
              have hSS : {z | z ∈ S ∨ z + d ∈ S} = S := by
                ext z; simp [hd0]
              rw [hSS]
              rw [hE] at hEf ⊢
              intro x hx y hy u hu
              obtain ⟨v, hv, h1, h2, h3⟩ := hEf x hx y hy u hu
              refine ⟨v, hv, h1, h2, ?_⟩
              rw [hgf _ hx, hgf _ hy, hgf _ h1, hgf _ h2]
              linarith
            have hc1 := core S f hEf a b hab c
            have hc2 := core S f hEf b a (Ne.symm hab) (-c)
            rw [hE] at hEf ⊢
            intro x hx y hy u hu
            have hdv : ∀ v, d v = chi a v - chi b v := fun v => by rw [hd]; rfl
            rcases hg3 x hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;> rcases hg3 y hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
            · obtain ⟨v, hv, h1, h2, h3⟩ := hEf x hx1 y hy1 u hu
              obtain ⟨p1, p2⟩ := hgz (x - chi u + chi v) _ h1 0 (by simp) (by simp)
              obtain ⟨q1, q2⟩ := hgz (y + chi u - chi v) _ h2 0 (by simp) (by simp)
              refine ⟨v, hv, p1, q1, ?_⟩
              push_cast at p2 q2
              linarith
            · obtain ⟨v, hv, X2, hX2, Y2, hY2, i, j, hi, hj, eX, eY, hle⟩ := hc1 x (y + d) hx1 hy1 u (by
                rw [Pi.add_apply, hdv]; linarith)
              rw [Pi.add_apply, hdv] at hv
              obtain ⟨p1, p2⟩ := hgz (x - chi u + chi v) _ hX2 i hi eX
              obtain ⟨q1, q2⟩ := hgz (y + chi u - chi v) _ hY2 (1 - j) (by omega) (by
                rw [eY, ← hd]; module)
              refine ⟨v, by linarith, p1, q1, ?_⟩
              push_cast at p2 q2
              rw [hx2, hy2]
              linarith
            · obtain ⟨v, hv, X2, hX2, Y2, hY2, i, j, hi, hj, eX, eY, hle⟩ := hc2 (x + d) y hx1 hy1 u (by
                rw [Pi.add_apply, hdv]; linarith)
              rw [Pi.add_apply, hdv] at hv
              obtain ⟨p1, p2⟩ := hgz (x - chi u + chi v) _ hX2 (1 - i) (by omega) (by
                rw [eX, hd]; module)
              obtain ⟨q1, q2⟩ := hgz (y + chi u - chi v) _ hY2 j hj (by
                rw [eY, hd]; module)
              refine ⟨v, by linarith, p1, q1, ?_⟩
              push_cast at p2 q2
              rw [hx2, hy2]
              linarith
            · obtain ⟨v, hv, h1, h2, h3⟩ := hEf _ hx1 _ hy1 u (by simpa using hu)
              obtain ⟨p1, p2⟩ := hgz (x - chi u + chi v) _ h1 1 (by simp) (by module)
              obtain ⟨q1, q2⟩ := hgz (y + chi u - chi v) _ h2 1 (by simp) (by module)
              refine ⟨v, by simpa using hv, p1, q1, ?_⟩
              push_cast at p2 q2
              rw [hx2, hy2]
              linarith
        have transl : ∀ R, M R → ∀ (e : N → ℤ) (c : ℝ), M (fun z r => R (z + e) (r - c)) := by
          intro R hMR e c
          rw [hM] at hMR ⊢
          obtain ⟨f, hf, hEf⟩ := hMR
          refine ⟨fun z => f (z + e) + c, ?_, ?_⟩
          · intro z r h
            obtain ⟨h1, h2⟩ := hf _ _ h
            exact ⟨by linarith, by simpa using h2⟩
          · rw [hE] at hEf ⊢
            have hmem : ∀ z, (z ∈ {z | ∃ r, R (z + e) (r - c)}) ↔ z + e ∈ {z | ∃ r, R z r} := by
              intro z
              constructor
              · rintro ⟨r, h⟩; exact ⟨_, h⟩
              · rintro ⟨r, h⟩; exact ⟨r + c, by simpa using h⟩
            intro x hx y hy u hu
            rw [hmem] at hx hy
            obtain ⟨v, hv, h1, h2, h3⟩ := hEf _ hx _ hy u (by simpa using hu)
            have q1 : x + e - chi u + chi v = x - chi u + chi v + e := by module
            have q2 : y + e + chi u - chi v = y + chi u - chi v + e := by module
            rw [q1, q2] at h3
            rw [q1] at h1
            rw [q2] at h2
            refine ⟨v, by simpa using hv, (hmem _).2 h1, (hmem _).2 h2, ?_⟩
            show _ ≤ (_ : ℝ)
            linarith
        have arc : ∀ R, M R → ∀ (a b : N) (c : ℝ) (l k : ℤ), l ≤ k →
            M (fun z r => ∃ t : ℤ, l ≤ t ∧ t ≤ k ∧ R (z + t • (chi a - chi b)) (r - t * c)) := by
          intro R hMR a b c l k hlk
          induction k, hlk using Int.leInduction with
          | base =>
            convert transl R hMR (l • (chi a - chi b)) (l * c) using 3
            rename_i z r
            constructor
            · rintro ⟨t, h1, h2, h3⟩
              obtain rfl : t = l := by omega
              exact h3
            · intro h
              exact ⟨l, le_rfl, le_rfl, h⟩
          | succ k hk ih =>
            convert unit _ ih a b c using 3
            rename_i z r
            constructor
            · rintro ⟨t, h1, h2, h3⟩
              by_cases ht : t ≤ k
              · exact Or.inl ⟨t, h1, ht, h3⟩
              · refine Or.inr ⟨k, hk, le_rfl, ?_⟩
                obtain rfl : t = k + 1 := by omega
                convert h3 using 1
                · module
                · push_cast; ring
            · rintro (⟨t, h1, h2, h3⟩ | ⟨t, h1, h2, h3⟩)
              · exact ⟨t, h1, by omega, h3⟩
              · refine ⟨t + 1, by omega, by omega, ?_⟩
                convert h3 using 1
                · module
                · push_cast; ring
        have hloup : ∀ a, lo a ≤ up a := by
          obtain ⟨φ, hφ⟩ := hfeas
          simp only [feasibleFlows, Finset.mem_filter] at hφ
          intro a
          exact (hφ.2.1 a).1.trans (hφ.2.1 a).2
        have arcs : ∀ R, M R → ∀ s : Finset A, M (fun z r => ∃ φ : A → ℤ,
            (∀ a ∈ s, lo a ≤ φ a ∧ φ a ≤ up a) ∧
            R (z + ∑ a ∈ s, φ a • (chi (tail a) - chi (head a))) (r - ∑ a ∈ s, φ a * w a)) := by
          intro R hMR s
          induction s using Finset.induction_on with
          | empty => simpa using hMR
          | insert a s has ih =>
            convert arc _ ih (tail a) (head a) (w a) (lo a) (up a) (hloup a) using 3
            rename_i z r
            constructor
            · rintro ⟨φ, h1, h2⟩
              refine ⟨φ a, (h1 a (by simp)).1, (h1 a (by simp)).2, φ,
                fun b hb => h1 b (by simp [hb]), ?_⟩
              rw [Finset.sum_insert has, Finset.sum_insert has] at h2
              convert h2 using 1
              · rw [add_assoc]
              · ring
            · rintro ⟨t, h1, h2, φ, h3, h4⟩
              refine ⟨Function.update φ a t, ?_, ?_⟩
              · intro b hb
                by_cases hba : b = a
                · subst hba; simp [h1, h2]
                · rw [Function.update_of_ne hba]
                  exact h3 b (by simpa [hba] using hb)
              · rw [Finset.sum_insert has, Finset.sum_insert has, Function.update_self]
                have e1 : ∀ b ∈ s, Function.update φ a t b = φ b := by
                  intro b hb
                  apply Function.update_of_ne
                  rintro rfl; exact has hb
                rw [Finset.sum_congr rfl (fun b hb => by rw [e1 b hb]),
                  Finset.sum_congr (g := fun b => (φ b : ℝ) * w b) rfl (fun b hb => by rw [e1 b hb])]
                convert h4 using 1
                · rw [add_assoc]
                · ring
        have chi_sub : ∀ (V : Finset N) (u v : V), (chi u : V → ℤ) v = (chi (u : N) : N → ℤ) v := by
          intro V u v
          rw [chi_app]
          by_cases h : v = u
          · subst h; simp [chi]
          · have h' : (v : N) ≠ u := fun e => h (Subtype.ext e)
            rw [if_neg h']
            simp only [chi, Pi.single_apply, if_neg h]
        -- the initial function on the entrances
        obtain ⟨R0, hR0⟩ : ∃ R0 : (N → ℤ) → ℝ → Prop, ∀ z r, R0 z r ↔
            ((fun v : Vp => z v) ∈ Bp ∧ (∀ v, v ∉ Vp → z v = 0) ∧ r = ωp (fun v : Vp => z v)) :=
          ⟨fun z r => _, fun _ _ => Iff.rfl⟩
        have hM0 : M R0 := by
          rw [hM]
          refine ⟨fun z => ωp (fun v : Vp => z v), ?_, ?_⟩
          · intro z r h
            rw [hR0] at h ⊢
            exact ⟨h.2.2.le, h.1, h.2.1, rfl⟩
          · have hmem : ∀ z, (z ∈ {z | ∃ r, R0 z r}) ↔
                ((fun v : Vp => z v) ∈ Bp ∧ (∀ v, v ∉ Vp → z v = 0)) := by
              intro z
              constructor
              · rintro ⟨r, h⟩
                rw [hR0] at h
                exact ⟨h.1, h.2.1⟩
              · rintro ⟨h1, h2⟩
                exact ⟨_, (hR0 _ _).2 ⟨h1, h2, rfl⟩⟩
            rw [hE]
            intro x hx y hy u hu
            rw [hmem] at hx hy
            have huV : u ∈ Vp := by
              by_contra hn
              rw [hx.2 u hn, hy.2 u hn] at hu
              exact lt_irrefl _ hu
            obtain ⟨v, hv, h1, h2, h3⟩ := hωp _ hx.1 _ hy.1 ⟨u, huV⟩ (by
              simp only [Pi.sub_apply]; omega)
            have q1 : (fun t : Vp => x t) - chi ⟨u, huV⟩ + chi v =
                fun t : Vp => (x - chi u + chi (v : N)) t := by
              funext t
              simp only [Pi.add_apply, Pi.sub_apply, chi_sub]
            have q2 : (fun t : Vp => y t) + chi ⟨u, huV⟩ - chi v =
                fun t : Vp => (y + chi u - chi (v : N)) t := by
              funext t
              simp only [Pi.add_apply, Pi.sub_apply, chi_sub]
            rw [q1, q2] at h3
            rw [q1] at h1
            rw [q2] at h2
            have hz : ∀ t, t ∉ Vp → (chi u : N → ℤ) t = 0 ∧ (chi (v : N) : N → ℤ) t = 0 := by
              intro t ht
              have g1 : t ≠ u := by rintro rfl; exact ht huV
              have g2 : t ≠ v := by rintro rfl; exact ht v.2
              constructor
              · rw [chi_app, if_neg g1]
              · rw [chi_app, if_neg g2]
            simp only [Pi.sub_apply] at hv
            refine ⟨v, by omega, (hmem _).2 ⟨h1, ?_⟩, (hmem _).2 ⟨h2, ?_⟩, h3⟩
            · intro t ht
              simp only [Pi.add_apply, Pi.sub_apply]
              rw [hx.2 t ht, (hz t ht).1, (hz t ht).2]; rfl
            · intro t ht
              simp only [Pi.add_apply, Pi.sub_apply]
              rw [hy.2 t ht, (hz t ht).1, (hz t ht).2]; rfl
        have hfin := arcs R0 hM0 Finset.univ
        rw [hM] at hfin
        obtain ⟨f, hf, hEf⟩ := hfin
        obtain ⟨ex, hex⟩ : ∃ ex : (Vm → ℤ) → N → ℤ, ∀ x v, ex x v =
            if h : v ∈ Vm then - x ⟨v, h⟩ else 0 := ⟨fun x v => _, fun _ _ => rfl⟩
        have hex1 : ∀ x (v : Vm), ex x v = - x v := by
          intro x v; rw [hex, dif_pos v.2]
        have hex0 : ∀ x v, v ∉ Vm → ex x v = 0 := by
          intro x v h; rw [hex, dif_neg h]
        have hbd : ∀ (φ : A → ℤ) (v : N), boundary tail head φ v =
            (∑ a, φ a • (chi (tail a) - chi (head a) : N → ℤ)) v := by
          intro φ v
          rw [Finset.sum_apply]
          simp only [boundary, Finset.sum_filter, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, chi_app,
            mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, eq_comm (a := v)]
        have hR : ∀ x r, (∃ φ : A → ℤ, (∀ a ∈ Finset.univ, lo a ≤ φ a ∧ φ a ≤ up a) ∧
            R0 (ex x + ∑ a, φ a • (chi (tail a) - chi (head a))) (r - ∑ a, φ a * w a)) ↔
            ∃ φ, (φ ∈ feasibleFlows tail head Vp Vm lo up Bp ∧ exitBd tail head Vm φ = x) ∧
              r = arcWeight w φ + ωp (entranceBd tail head Vp φ) := by
          intro x r
          refine exists_congr fun φ => ?_
          have hval : ∀ v, (ex x + ∑ a, φ a • (chi (tail a) - chi (head a))) v =
              ex x v + boundary tail head φ v := by
            intro v; rw [hbd]; rfl
          have hent : (fun v : Vp => (ex x + ∑ a, φ a • (chi (tail a) - chi (head a))) v) =
              entranceBd tail head Vp φ := by
            funext v
            rw [hval, hex0 x v (Finset.disjoint_left.1 hdisj v.2), zero_add]
            rfl
          have hw : ∑ a, (φ a : ℝ) * w a = arcWeight w φ := by
            simp only [arcWeight, mul_comm]
          rw [hR0, hent, hw]
          simp only [feasibleFlows, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
            IsFeasibleFlow, Finset.mem_univ, true_implies]
          constructor
          · rintro ⟨h1, h2, h3, h4⟩
            refine ⟨⟨⟨h1, h1, ?_, h2⟩, ?_⟩, by linarith⟩
            · intro v hv1 hv2
              have := h3 v hv1
              rwa [hval, hex0 x v hv2, zero_add] at this
            · funext v
              have := h3 v (Finset.disjoint_right.1 hdisj v.2)
              rw [hval, hex1] at this
              simp only [exitBd]
              omega
          · rintro ⟨⟨⟨h1, _, h2, h3⟩, h4⟩, h5⟩
            refine ⟨h1, h3, ?_, by linarith⟩
            intro v hv
            rw [hval]
            by_cases hvm : v ∈ Vm
            · have e1 := hex1 x ⟨v, hvm⟩
              have e2 := congrFun h4 ⟨v, hvm⟩
              simp only [exitBd] at e2
              simp only at e1
              omega
            · rw [hex0 x v hvm, h2 v hv hvm]; rfl
        have hbase : ∀ x, x ∈ inducedBase tail head Vp Vm lo up Bp ↔ ex x ∈ {z | ∃ r, ∃ φ : A → ℤ,
            (∀ a ∈ Finset.univ, lo a ≤ φ a ∧ φ a ≤ up a) ∧
            R0 (z + ∑ a, φ a • (chi (tail a) - chi (head a))) (r - ∑ a, φ a * w a)} := by
          intro x
          simp only [inducedBase, Finset.mem_image, Set.mem_setOf_eq]
          constructor
          · rintro ⟨φ, h1, h2⟩
            exact ⟨_, (hR x _).2 ⟨φ, ⟨h1, h2⟩, rfl⟩⟩
          · rintro ⟨r, h⟩
            obtain ⟨φ, h1, _⟩ := (hR x r).1 h
            exact ⟨φ, h1⟩
        have hvalue : ∀ x, x ∈ inducedBase tail head Vp Vm lo up Bp →
            inducedValue tail head Vp Vm lo up w Bp ωp x = f (ex x) := by
          intro x hx
          obtain ⟨r, hr⟩ := (hbase x).1 hx
          obtain ⟨φ, hφ, heq⟩ := (hR x _).1 (hf _ _ hr).2
          have hub : ∀ ψ : {φ : A → ℤ // φ ∈ feasibleFlows tail head Vp Vm lo up Bp ∧
              exitBd tail head Vm φ = x},
              arcWeight w ψ.1 + ωp (entranceBd tail head Vp ψ.1) ≤ f (ex x) := by
            intro ψ
            exact (hf _ _ ((hR x _).2 ⟨ψ.1, ψ.2, rfl⟩)).1
          haveI : Nonempty {φ : A → ℤ // φ ∈ feasibleFlows tail head Vp Vm lo up Bp ∧
              exitBd tail head Vm φ = x} := ⟨⟨φ, hφ⟩⟩
          unfold inducedValue
          apply le_antisymm
          · exact ciSup_le hub
          · rw [heq]
            refine le_ciSup (f := fun φ : {φ : A → ℤ // φ ∈ feasibleFlows tail head Vp Vm lo up Bp ∧
              exitBd tail head Vm φ = x} => arcWeight w φ.1 + ωp (entranceBd tail head Vp φ.1))
              ⟨f (ex x), ?_⟩ ⟨φ, hφ⟩
            rintro _ ⟨ψ, rfl⟩
            exact hub ψ
        rw [hE] at hEf
        intro x hx y hy u hu
        simp only [Pi.sub_apply] at hu
        have hx' := (hbase x).1 hx
        have hy' := (hbase y).1 hy
        obtain ⟨v, hv, h1, h2, h3⟩ := hEf _ hy' _ hx' u (by rw [hex1, hex1]; omega)
        have hvm : v ∈ Vm := by
          by_contra hn
          rw [hex0 _ _ hn, hex0 _ _ hn] at hv
          exact lt_irrefl _ hv
        have hz : ∀ t, t ∉ Vm → (chi (u : N) : N → ℤ) t = 0 ∧ (chi v : N → ℤ) t = 0 := by
          intro t ht
          have g1 : t ≠ u := by rintro rfl; exact ht u.2
          have g2 : t ≠ v := by rintro rfl; exact ht hvm
          constructor
          · rw [chi_app, if_neg g1]
          · rw [chi_app, if_neg g2]
        have q1 : ex y - chi (u : N) + chi v = ex (y + chi u - chi ⟨v, hvm⟩) := by
          funext t
          simp only [Pi.add_apply, Pi.sub_apply]
          by_cases ht : t ∈ Vm
          · have a1 := hex1 y ⟨t, ht⟩
            have a2 := hex1 (y + chi u - chi ⟨v, hvm⟩) ⟨t, ht⟩
            simp only [Pi.add_apply, Pi.sub_apply, chi_sub] at a1 a2
            omega
          · rw [hex0 _ t ht, hex0 _ t ht, (hz t ht).1, (hz t ht).2]; rfl
        have q2 : ex x + chi (u : N) - chi v = ex (x - chi u + chi ⟨v, hvm⟩) := by
          funext t
          simp only [Pi.add_apply, Pi.sub_apply]
          by_cases ht : t ∈ Vm
          · have a1 := hex1 x ⟨t, ht⟩
            have a2 := hex1 (x - chi u + chi ⟨v, hvm⟩) ⟨t, ht⟩
            simp only [Pi.add_apply, Pi.sub_apply, chi_sub] at a1 a2
            omega
          · rw [hex0 _ t ht, hex0 _ t ht, (hz t ht).1, (hz t ht).2]; rfl
        rw [q1, q2] at h3
        rw [q1, ← hbase] at h1
        rw [q2, ← hbase] at h2
        have a1 := hex1 x ⟨v, hvm⟩
        have a2 := hex1 y ⟨v, hvm⟩
        simp only at a1 a2
        refine ⟨⟨v, hvm⟩, ?_, h2, h1, ?_⟩
        · simp only [Pi.sub_apply]; omega
        · rw [hvalue _ hx, hvalue _ hy, hvalue _ h1, hvalue _ h2]
          linarith

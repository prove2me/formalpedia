-- Prove2me | solution 1 for DiffNeighbors.Bias.Supplement.corollary_1
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:33:45.242715+00:00
-- url     : https://prove2.me/submissions/c4308bdc-b719-4c53-a5b0-63150c19bc0e

import Mathlib
import Definitions.hex_00.hex_d8.Def_DiffNeighbors_Bias_Supplement_SmoothModel

open DiffNeighbors
open DiffNeighbors.Bias
open DiffNeighbors.Bias.Supplement

/-- Corollary 1, p. 9: under Assumption 2 (with the δ-parameterization of §2.2)
the unit-level DN estimator (3) has bias at most d²δ²L, d the maximum degree.
Assumption 1 (standing throughout the paper) and the Bernoulli(p) design are
explicit. Nonnegative L is explicit: without it a graph of maximum degree one has
a vacuous Assumption 2 and a negative right-hand side. -/
theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph ι) [DecidableRel G.Adj]
    (f : ι → (ι → Bool) → ℝ) (g : ι → Bool → (ι → ℝ) → ℝ)
    (p δ L : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hδ : 0 < δ) (hL : 0 ≤ L)
    (hNI : NeighborhoodInterference G f) (hg : SmoothInterference G f g δ L) :
    |ate f - bernExp p (dnEstimator G p f)| ≤
      (G.maxDegree : ℝ) ^ 2 * δ ^ 2 * L := by
        set_option maxHeartbeats 1600000 in
          classical
          have hbox : interferenceBox δ = Set.univ.pi (fun _ : ι => Set.Icc (0 : ℝ) δ) := by
            ext x
            simp [interferenceBox, Set.mem_Icc, Pi.le_def]
          have huniq : UniqueDiffOn ℝ (interferenceBox (ι := ι) δ) := by
            rw [hbox]
            exact UniqueDiffOn.univ_pi (fun _ => uniqueDiffOn_Icc hδ)
          have hupdate : ∀ (x : ι → ℝ), x ∈ interferenceBox δ → ∀ k,
              Set.MapsTo (Function.update x k) (Set.Icc 0 δ) (interferenceBox δ) := by
            intro x hx k t ht
            constructor <;> intro j <;> by_cases h : j = k
            · simpa [h] using ht.1
            · simpa [Function.update_of_ne h] using hx.1 j
            · simpa [h] using ht.2
            · simpa [Function.update_of_ne h] using hx.2 j
          have hpartial : ∀ i a x, x ∈ interferenceBox δ → ∀ k t,
              t ∈ Set.Icc 0 δ →
              HasDerivWithinAt (fun t => g i a (Function.update x k t))
                (fderivWithin ℝ (g i a) (interferenceBox δ) (Function.update x k t)
                  (Pi.single k 1)) (Set.Icc 0 δ) t := by
            intro i a x hx k t ht
            exact (hg.2.1 i a _ (hupdate x hx k ht)).hasFDerivWithinAt.comp_hasDerivWithinAt t
              (hasDerivAt_update x k t).hasDerivWithinAt (hupdate x hx k)
          have hsecond : ∀ i a x, x ∈ interferenceBox δ → ∀ j k,
              G.Adj i j → G.Adj i k → j ≠ k →
              |g i a (Function.update (Function.update x j δ) k δ)
                - g i a (Function.update (Function.update x j 0) k δ)
                - g i a (Function.update (Function.update x j δ) k 0)
                + g i a (Function.update (Function.update x j 0) k 0)| ≤ δ^2 * L := by
            intro i a x hx j k hj hk hjk
            have hz : (0 : ℝ) ∈ Set.Icc 0 δ := ⟨le_rfl, hδ.le⟩
            have hd : δ ∈ Set.Icc 0 δ := ⟨hδ.le, le_rfl⟩
            have hdpart : ∀ y, y ∈ interferenceBox δ → ∀ t ∈ Set.Icc 0 δ,
                HasDerivWithinAt
                  (fun t => fderivWithin ℝ (g i a) (interferenceBox δ)
                    (Function.update y k t) (Pi.single j 1))
                  (fderivWithin ℝ (fderivWithin ℝ (g i a) (interferenceBox δ))
                    (interferenceBox δ) (Function.update y k t) (Pi.single k 1) (Pi.single j 1))
                  (Set.Icc 0 δ) t := by
              intro y hy t ht
              have hh := (hg.2.2.1 i a _ (hupdate y hy k ht)).hasFDerivWithinAt.comp_hasDerivWithinAt t
                (hasDerivAt_update y k t).hasDerivWithinAt (hupdate y hy k)
              simpa using hh.clm_apply (hasDerivWithinAt_const t (Set.Icc 0 δ) (Pi.single j 1))
            have hb : ∀ s ∈ Set.Icc 0 δ,
                |fderivWithin ℝ (g i a) (interferenceBox δ)
                    (Function.update (Function.update x k δ) j s) (Pi.single j 1)
                  - fderivWithin ℝ (g i a) (interferenceBox δ)
                    (Function.update (Function.update x k 0) j s) (Pi.single j 1)| ≤ L * δ := by
              intro s hs
              have hy := hupdate x hx j hs
              have hb := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
                (hdpart (Function.update x j s) hy)
                (fun t ht => by
                  simpa only [Real.norm_eq_abs] using
                    (hg.2.2.2 i a _ (hupdate _ hy k ht) j k hj hk hjk))
                (convex_Icc (0 : ℝ) δ) hz hd
              simpa [Function.update_comm hjk, Real.norm_eq_abs, abs_of_pos hδ] using hb
            have hder : ∀ s ∈ Set.Icc 0 δ,
                HasDerivWithinAt
                  (fun s => g i a (Function.update (Function.update x k δ) j s)
                    - g i a (Function.update (Function.update x k 0) j s))
                  (fderivWithin ℝ (g i a) (interferenceBox δ)
                    (Function.update (Function.update x k δ) j s) (Pi.single j 1)
                  - fderivWithin ℝ (g i a) (interferenceBox δ)
                    (Function.update (Function.update x k 0) j s) (Pi.single j 1))
                  (Set.Icc 0 δ) s := by
              intro s hs
              exact (hpartial i a _ (hupdate x hx k hd) j s hs).sub
                (hpartial i a _ (hupdate x hx k hz) j s hs)
            have hb' := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder
              (fun s hs => by simpa only [Real.norm_eq_abs] using hb s hs)
              (convex_Icc (0 : ℝ) δ) hz hd
            rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_pos hδ] at hb'
            simp only [← Function.update_comm hjk] at hb'
            convert hb' using 1
            · congr 1 <;> ring
            · ring
          let ε := δ^2 * L
          have hε : 0 ≤ ε := mul_nonneg (sq_nonneg δ) hL
          have hscale : ∀ (z : ι → Bool) j b,
              (fun k => δ * ind (Function.update z j b k)) =
                Function.update (fun k => δ * ind (z k)) j (δ * ind b) := by
            intro z j b
            ext k
            by_cases h : k = j <;> simp [h, Function.update_of_ne, *]
          have hdisc : ∀ i a z j k, G.Adj i j → G.Adj i k → j ≠ k →
              |secondDiff (condOutcome f i a) j k z| ≤ ε := by
            intro i a z j k hj hk hjk
            have hx : (fun k => δ * ind (z k)) ∈ interferenceBox δ := by
              constructor <;> intro k <;> dsimp only [Pi.zero_apply] <;> simp only [ind]
              all_goals split_ifs <;> linarith
            unfold secondDiff
            simp_rw [hg.1]
            simp_rw [hscale]
            simpa [ind, ε] using hsecond i a _ hx j k hj hk hjk
          let U := fun (S : Finset ι) (z : ι → Bool) (a : Bool) (j : ι) =>
            if j ∈ S then a else z j
          let D := fun (h : (ι → Bool) → ℝ) j z =>
            h (Function.update z j true) - h (Function.update z j false)
          have hUempty : ∀ z a, U ∅ z a = z := by intros; funext j; simp [U]
          have hUinsert : ∀ S j z a, U (insert j S) z a = Function.update (U S z a) j a := by
            intro S j z a
            ext k
            by_cases hk : k = j <;> simp [U, hk, Function.update_of_ne]
          have hDstep : ∀ i a z j k b, G.Adj i j → G.Adj i k → j ≠ k →
              |D (condOutcome f i a) j (Function.update z k b) - D (condOutcome f i a) j z| ≤ ε := by
            intro i a z j k b hj hk hjk
            have hh := hdisc i a z j k hj hk hjk
            dsimp [D]
            simp only [secondDiff, Function.update_comm hjk] at hh
            have hz : Function.update z k (z k) = z := Function.update_eq_self k z
            cases hb : b <;> cases hzk : z k
            · simp only [hb, ← hzk, hz, sub_self, abs_zero]; exact hε
            · have ht : Function.update z k true = z := by rw [← hzk]; exact hz
              rw [ht] at hh
              convert hh using 1
              rw [show (condOutcome f i a (Function.update (Function.update z k false) j true) -
                condOutcome f i a (Function.update (Function.update z k false) j false) -
                (condOutcome f i a (Function.update z j true) - condOutcome f i a (Function.update z j false))) =
                -(condOutcome f i a (Function.update z j true) -
                condOutcome f i a (Function.update (Function.update z k false) j true) -
                condOutcome f i a (Function.update z j false) +
                condOutcome f i a (Function.update (Function.update z k false) j false)) by ring, abs_neg]
              congr 1 <;> ring
            · have hf : Function.update z k false = z := by rw [← hzk]; exact hz
              rw [hf] at hh
              convert hh using 1 <;> congr 1 <;> ring
            · simp only [hb, ← hzk, hz, sub_self, abs_zero]; exact hε
          have hDblock : ∀ i a S, S ⊆ G.neighborFinset i → ∀ j, G.Adj i j → j ∉ S → ∀ z b,
              |D (condOutcome f i a) j (U S z b) - D (condOutcome f i a) j z| ≤ (S.card : ℝ) * ε := by
            intro i a S
            induction S using Finset.induction_on with
            | empty => simp [hUempty, hε]
            | @insert k S hk ih =>
              intro hS j hj hjS z b
              have hSne : S ⊆ G.neighborFinset i := fun l hl => hS (Finset.mem_insert_of_mem hl)
              have hjk : j ≠ k := by intro heq; apply hjS; simp [heq]
              have hb := hDstep i a (U S z b) j k b hj
                (by simpa using hS (Finset.mem_insert_self k S)) hjk
              have hi := ih hSne j hj (fun h => hjS (Finset.mem_insert_of_mem h)) z b
              rw [hUinsert]
              calc
                _ ≤ |D (condOutcome f i a) j (Function.update (U S z b) k b) - D (condOutcome f i a) j (U S z b)| +
                  |D (condOutcome f i a) j (U S z b) - D (condOutcome f i a) j z| := abs_sub_le _ _ _
                _ ≤ ε + (S.card : ℝ) * ε := add_le_add hb hi
                _ = _ := by simp [Finset.card_insert_of_notMem hk]; ring
          have hbool : ∀ a b, |ind a - ind b| ≤ (1 : ℝ) := by
            intro a b; cases a <;> cases b <;> norm_num [ind]
          have hTaylor : ∀ i a S, S ⊆ G.neighborFinset i → ∀ z b,
              |condOutcome f i a (U S z b) - condOutcome f i a z -
                ∑ j ∈ S, (ind b - ind (z j)) * D (condOutcome f i a) j z| ≤
              (((S.card : ℝ)^2 - S.card) / 2) * ε := by
            intro i a S
            induction S using Finset.induction_on with
            | empty => intro hS z b; simp [hUempty]
            | @insert j S hj ih =>
              intro hS z b
              have hSne : S ⊆ G.neighborFinset i := fun l hl => hS (Finset.mem_insert_of_mem hl)
              have hjs : G.Adj i j := by simpa using hS (Finset.mem_insert_self j S)
              have hi := ih hSne z b
              have hb := hDblock i a S hSne j hjs hj z b
              have he : condOutcome f i a (Function.update (U S z b) j b) - condOutcome f i a (U S z b) =
                  (ind b - ind (z j)) * D (condOutcome f i a) j (U S z b) := by
                have hz : (U S z b) j = z j := by simp [U, hj]
                have hu : Function.update (U S z b) j (z j) = U S z b := by rw [← hz]; exact Function.update_eq_self _ _
                cases hb : b <;> cases hzz : z j
                · have hu' : Function.update (U S z false) j false = U S z false := by simpa [hzz, hb] using hu
                  simp only [hu', ind, Bool.false_eq_true, if_false, sub_self, zero_mul]
                · have hu' : Function.update (U S z false) j true = U S z false := by simpa [hzz, hb] using hu
                  dsimp only [D]
                  rw [hu']
                  simp only [ind, hzz, Bool.false_eq_true, if_false, if_true]
                  ring
                · have hu' : Function.update (U S z true) j false = U S z true := by simpa [hzz, hb] using hu
                  dsimp only [D]
                  rw [hu']
                  simp only [ind, hzz, Bool.false_eq_true, if_false, if_true]
                  ring
                · have hu' : Function.update (U S z true) j true = U S z true := by simpa [hzz, hb] using hu
                  simp only [hu', ind, if_true, sub_self, zero_mul]
              rw [hUinsert, Finset.sum_insert hj]
              have halg : condOutcome f i a (Function.update (U S z b) j b) - condOutcome f i a z -
                  ((ind b - ind (z j)) * D (condOutcome f i a) j z +
                    ∑ k ∈ S, (ind b - ind (z k)) * D (condOutcome f i a) k z) =
                  (condOutcome f i a (U S z b) - condOutcome f i a z -
                    ∑ k ∈ S, (ind b - ind (z k)) * D (condOutcome f i a) k z) +
                  (ind b - ind (z j)) * (D (condOutcome f i a) j (U S z b) - D (condOutcome f i a) j z) := by
                linarith [he]
              rw [halg]
              calc
                _ ≤ |condOutcome f i a (U S z b) - condOutcome f i a z -
                    ∑ k ∈ S, (ind b - ind (z k)) * D (condOutcome f i a) k z| +
                    |(ind b - ind (z j)) * (D (condOutcome f i a) j (U S z b) - D (condOutcome f i a) j z)| := abs_add_le _ _
                _ ≤ (((S.card : ℝ)^2 - S.card) / 2) * ε + (S.card : ℝ) * ε := by
                  apply add_le_add hi
                  rw [abs_mul]
                  exact (mul_le_mul_of_nonneg_right (hbool b (z j)) (abs_nonneg _)).trans (by simpa using hb)
                _ = _ := by simp [Finset.card_insert_of_notMem hj]; ring
          let W := fun z : ι → Bool => ∏ j, bernProb p (z j)
          let E := fun h : (ι → Bool) → ℝ => ∑ z, W z * h z
          have hE : ∀ h, E h = bernExp p h := by intro h; rfl
          have hWnonneg : ∀ z, 0 ≤ W z := by
            intro z; apply Finset.prod_nonneg; intro j hj; cases z j <;> simp [bernProb, hp0.le, sub_nonneg.mpr hp1.le]
          have hWsum : ∑ z, W z = 1 := by
            rw [show (∑ z, W z) = ∏ j : ι, ∑ b : Bool, bernProb p b by
              exact (Fintype.prod_sum (fun (_ : ι) b => bernProb p b)).symm]
            simp [Fintype.sum_bool, bernProb]
          have hEconst : ∀ c, E (fun _ => c) = c := by
            intro c; dsimp [E]; rw [← Finset.sum_mul, hWsum, one_mul]
          have hEadd : ∀ h k, E (fun z => h z + k z) = E h + E k := by
            intros; simp [E, mul_add, Finset.sum_add_distrib]
          have hEsub : ∀ h k, E (fun z => h z - k z) = E h - E k := by
            intros; simp [E, mul_sub, Finset.sum_sub_distrib]
          have hEmul : ∀ c h, E (fun z => c * h z) = c * E h := by
            intros; simp [E, ← Finset.mul_sum, mul_left_comm]
          have hEsum : ∀ (S : Finset ι) (h : ι → (ι → Bool) → ℝ),
              E (fun z => ∑ j ∈ S, h j z) = ∑ j ∈ S, E (h j) := by
            intros; simp only [E, Finset.mul_sum]; rw [Finset.sum_comm]
          have hEbound : ∀ h c, (∀ z, |h z| ≤ c) → |E h| ≤ c := by
            intro h c hc
            calc
              _ ≤ ∑ z, |W z * h z| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ z, W z * c := by
                apply Finset.sum_le_sum; intro z hz
                rw [abs_mul, abs_of_nonneg (hWnonneg z)]
                exact mul_le_mul_of_nonneg_left (hc z) (hWnonneg z)
              _ = c := by rw [← Finset.sum_mul, hWsum, one_mul]
          have hsplit : ∀ j (q : Bool → ℝ) (h : (ι → Bool) → ℝ),
              E (fun z => q (z j) * h z) =
                E (fun z => p * q true * h (Function.update z j true) +
                  (1-p) * q false * h (Function.update z j false)) := by
            intro j q h
            let flip := fun z : ι → Bool => Function.update z j (!(z j))
            have hinv : Function.Involutive flip := by
              intro z; ext k; by_cases hk : k = j <;> simp [flip, hk, Function.update_of_ne]
            have hswap : ∀ F : (ι → Bool) → ℝ, ∑ z, F (flip z) = ∑ z, F z := by
              intro F
              exact Fintype.sum_equiv ({ toFun := flip, invFun := flip, left_inv := hinv, right_inv := hinv } : (ι → Bool) ≃ (ι → Bool)) (fun z => F (flip z)) F (fun _ => rfl)
            have hw : ∀ z, W z = bernProb p (z j) * ∏ k ∈ Finset.univ.erase j, bernProb p (z k) := by
              intro z; exact (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
            have hr : ∀ z b, (∏ k ∈ Finset.univ.erase j, bernProb p (Function.update z j b k)) =
                ∏ k ∈ Finset.univ.erase j, bernProb p (z k) := by
              intro z b
              apply Finset.prod_congr rfl
              intro k hk
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
            let K := fun z => p * q true * h (Function.update z j true) +
              (1-p) * q false * h (Function.update z j false)
            have hpoint : ∀ z, W z * (q (z j) * h z) + W (flip z) * (q (flip z j) * h (flip z)) =
                W z * K z + W (flip z) * K (flip z) := by
              intro z
              rw [hw z, hw (flip z)]
              dsimp only [flip, K]
              rw [hr]
              simp only [Function.update_self, Function.update_idem]
              have hz := Function.update_eq_self j z
              cases hzj : z j
              · have hz' : Function.update z j false = z := by simpa only [hzj] using hz
                simp only [hzj, Bool.not_false, bernProb, Bool.false_eq_true, if_false, if_true, hz']
                ring
              · have hz' : Function.update z j true = z := by simpa only [hzj] using hz
                simp only [hzj, Bool.not_true, bernProb, Bool.false_eq_true, if_false, if_true, hz']
                ring
            have hs := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun z _ => hpoint z)
            simp only [Finset.sum_add_distrib] at hs
            rw [hswap (fun z => W z * (q (z j) * h z)), hswap (fun z => W z * K z)] at hs
            change E (fun z => q (z j) * h z) + E (fun z => q (z j) * h z) = E K + E K at hs
            linarith
          have hDind : ∀ h j z b, D h j (Function.update z j b) = D h j z := by
            intros; simp [D]
          have hDmean : ∀ h j b, E (fun z => (ind b - ind (z j)) * D h j z) =
              (ind b - p) * E (D h j) := by
            intro h j b
            rw [hsplit j (fun a => ind b - ind a) (D h j)]
            simp only [hDind]
            have heq : (fun z => p * (ind b - ind true) * D h j z + (1-p) * (ind b - ind false) * D h j z) =
                (fun z => (ind b - p) * D h j z) := by
              funext z
              change p * (ind b - 1) * D h j z + (1-p) * (ind b - 0) * D h j z = (ind b-p) * D h j z
              ring
            rw [heq, hEmul]
          have heta : ∀ h j, E (fun z => eta p z j * h z) = E (D h j) := by
            intro h j
            change E (fun z => (ind (z j) / p - (1-ind (z j))/(1-p)) * h z) = _
            rw [hsplit j (fun a => ind a / p - (1-ind a)/(1-p)) h]
            have heq : (fun z => p * (ind true / p - (1-ind true)/(1-p)) * h (Function.update z j true) +
                (1-p) * (ind false / p - (1-ind false)/(1-p)) * h (Function.update z j false)) = D h j := by
              funext z
              dsimp only [D]
              simp only [ind, if_true, Bool.false_eq_true, if_false]
              field_simp [ne_of_gt hp0, ne_of_gt (sub_pos.mpr hp1)]
              <;> ring
            rw [heq]
          have hxi : ∀ (h : (ι → Bool) → ℝ) j, E (fun z => xi p z j * h z) =
              (1-p) * E (fun z => h (Function.update z j true)) +
                p * E (fun z => h (Function.update z j false)) := by
            intro h j
            change E (fun z => (ind (z j)*(1-p)/p + (1-ind (z j))*p/(1-p)) * h z) = _
            rw [hsplit j (fun a => ind a*(1-p)/p + (1-ind a)*p/(1-p)) h]
            have heq : (fun z => p * (ind true*(1-p)/p + (1-ind true)*p/(1-p)) * h (Function.update z j true) +
                (1-p) * (ind false*(1-p)/p + (1-ind false)*p/(1-p)) * h (Function.update z j false)) =
                (fun z => (1-p)*h (Function.update z j true) + p*h (Function.update z j false)) := by
              funext z
              simp only [ind, if_true, Bool.false_eq_true, if_false]
              field_simp [ne_of_gt hp0, ne_of_gt (sub_pos.mpr hp1)]
              <;> ring
            rw [heq, hEadd, hEmul, hEmul]
          let T := fun i a => E (condOutcome f i a) +
            (ind a - p) * ∑ j ∈ G.neighborFinset i, E (D (condOutcome f i a) j)
          have hvertex : ∀ i a z, condOutcome f i a (U (G.neighborFinset i) z a) = f i (fun _ => a) := by
            intro i a z
            apply hNI
            intro j hj
            rcases hj with hji | hij
            · simp [condOutcome, hji]
            · by_cases hji : j = i
              · simp [hji]
              · simp [Function.update_of_ne hji, U, hij]
          have hunit : ∀ i a, |f i (fun _ => a) - T i a| ≤
              (((G.degree i : ℝ)^2 - G.degree i) / 2) * ε := by
            intro i a
            have hb := hEbound _ _ (hTaylor i a (G.neighborFinset i) (fun _ h => h) · a)
            simp_rw [hvertex] at hb
            rw [hEsub, hEsub, hEconst, hEsum] at hb
            simp_rw [hDmean] at hb
            rw [← Finset.mul_sum] at hb
            simpa only [T, sub_add_eq_sub_sub, G.card_neighborFinset_eq_degree] using hb
          have hswapN : ∀ H : ι → ι → ℝ,
              (∑ i, ∑ j ∈ G.neighborFinset i, H i j) = ∑ i, ∑ j ∈ G.neighborFinset i, H j i := by
            intro H
            simp_rw [G.neighborFinset_eq_filter, Finset.sum_filter]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro i hi
            apply Finset.sum_congr rfl
            intro j hj
            simp only [G.adj_comm j i]
          have hDNpoint : ∀ z, dnEstimator G p f z = (Fintype.card ι : ℝ)⁻¹ *
              ∑ i, (eta p z i * f i z + ∑ j ∈ G.neighborFinset i, eta p z j * (f i z * xi p z i)) := by
            intro z
            unfold dnEstimator
            congr 1
            simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
            rw [hswapN (fun i j => eta p z i * (f j z * xi p z j))]
            ring
          have hcross : ∀ i j, G.Adj i j →
              E (fun z => eta p z j * (f i z * xi p z i)) =
                (1-p) * E (D (condOutcome f i true) j) + p * E (D (condOutcome f i false) j) := by
            intro i j hij
            have hji : j ≠ i := (G.ne_of_adj hij).symm
            have heq : (fun z => eta p z j * (f i z * xi p z i)) =
                (fun z => xi p z i * (eta p z j * f i z)) := by funext z; ring
            rw [heq, hxi]
            have hc : ∀ a, (fun z => eta p (Function.update z i a) j * f i (Function.update z i a)) =
                (fun z => eta p z j * condOutcome f i a z) := by
              intro a; funext z
              simp [eta, condOutcome, Function.update_of_ne hji]
            simp_rw [hc, heta]
          have hDN : E (dnEstimator G p f) = (Fintype.card ι : ℝ)⁻¹ * ∑ i, (T i true - T i false) := by
            have heq : dnEstimator G p f = fun z => (Fintype.card ι : ℝ)⁻¹ *
                ∑ i, (eta p z i * f i z + ∑ j ∈ G.neighborFinset i, eta p z j * (f i z * xi p z i)) := funext hDNpoint
            rw [heq, hEmul, hEsum]
            congr 1
            apply Finset.sum_congr rfl
            intro i hi
            rw [hEadd, heta, hEsum]
            have hself : D (f i) i = fun z => condOutcome f i true z - condOutcome f i false z := rfl
            rw [hself, hEsub]
            have hc : (∑ j ∈ G.neighborFinset i, E (fun z => eta p z j * (f i z * xi p z i))) =
                ∑ j ∈ G.neighborFinset i,
                  ((1-p) * E (D (condOutcome f i true) j) + p * E (D (condOutcome f i false) j)) := by
              apply Finset.sum_congr rfl
              intro j hj
              exact hcross i j (by simpa using hj)
            rw [hc]
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
            dsimp only [T]
            simp only [ind, if_true, Bool.false_eq_true, if_false]
            ring
          have hper : ∀ i, |(f i (fun _ => true) - f i (fun _ => false)) - (T i true - T i false)| ≤
              (G.maxDegree : ℝ)^2 * ε := by
            intro i
            have ht := hunit i true
            have hf := hunit i false
            have hd : (G.degree i : ℝ) ≤ G.maxDegree := by exact_mod_cast G.degree_le_maxDegree i
            have hdn : (0 : ℝ) ≤ G.degree i := Nat.cast_nonneg _
            have hmn : (0 : ℝ) ≤ G.maxDegree := Nat.cast_nonneg _
            calc
              _ = |(f i (fun _ => true) - T i true) - (f i (fun _ => false) - T i false)| := by congr 1; ring
              _ ≤ |f i (fun _ => true) - T i true| + |f i (fun _ => false) - T i false| := abs_sub _ _
              _ ≤ (((G.degree i : ℝ)^2 - G.degree i) / 2) * ε +
                  (((G.degree i : ℝ)^2 - G.degree i) / 2) * ε := add_le_add ht hf
              _ ≤ (G.maxDegree : ℝ)^2 * ε := by
                have hs : (G.degree i : ℝ)^2 ≤ (G.maxDegree : ℝ)^2 := sq_le_sq₀ hdn hmn |>.mpr hd
                nlinarith [mul_nonneg hdn hε, mul_nonneg (sub_nonneg.mpr hs) hε]
          rw [← hE, hDN]
          unfold ate
          rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
          calc
            _ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i, |(f i (fun _ => true) - f i (fun _ => false)) - (T i true - T i false)| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))
            _ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ _i : ι, (G.maxDegree : ℝ)^2 * ε := by
              apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
              exact Finset.sum_le_sum (fun i hi => hper i)
            _ ≤ (G.maxDegree : ℝ)^2 * δ^2 * L := by
              by_cases hn : Fintype.card ι = 0
              · simp [hn, hL, mul_nonneg, sq_nonneg]
              · have hnr : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast hn
                simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                rw [← mul_assoc, inv_mul_cancel₀ hnr, one_mul]
                dsimp only [ε]
                ring_nf
                exact le_rfl

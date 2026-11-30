-- Prove2me | solution 1 for KellyLossNetworks.RevisedDual.Supplement.theorem_4_53
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:49:03.198632+00:00
-- url     : https://prove2.me/submissions/8241802d-90c1-40bc-b0e9-026ce51dcac5

import Definitions.hex_44.hex_33.Def_KellyLossNetworks_RevisedDual_Supplement_Repacking

open Filter Topology

open KellyLossNetworks
open KellyLossNetworks.RevisedDual
open KellyLossNetworks.RevisedDual.Supplement
set_option maxHeartbeats 0

/-- Kelly (1991), Theorem 4.53, p.361, (4.54)–(4.55): strict finite-network bound, exact
limit, and asymptotic optimality of the specified threshold strategy.
**Formalization Note.** The optimum ranges over all stationary randomized admissible
policies on the full repacking state space. All simple paths and divisible flows are
allowed. The strategy conclusion refers to the exact threshold from (4.52), including an
infinite supremum and ν=ν*. K≥2 is the domain in which network loss (per offered call) is
defined; sequences at K=0,1 are irrelevant to the limit. No single-link optimality assertion
or routing success conclusion is assumed. The reversed slack inequalities in the proof
on p.361 are not used as premises. -/
theorem solution (C : ℕ) (hC : 1 ≤ C) (nu : ℝ) (hnu : 0 < nu) :
    (∀ K : ℕ, 2 ≤ K → lowerRepackLoss C nu < optimalRepackLoss C nu K) ∧
    Tendsto (optimalRepackLoss C nu) atTop (𝓝 (lowerRepackLoss C nu)) ∧
    Tendsto (canonicalRepackLoss C nu) atTop (𝓝 (lowerRepackLoss C nu)) := by
      set_option maxHeartbeats 0 in
        focus
          classical
          have hzero : ∀ K : ℕ, RepackFeasible (K := K) C (fun _ => 0) := by
            intro K
            refine ⟨fun _ => 0, ?_, ?_, ?_⟩
            · simp
            · simp
            · simp
          have hempty : ∀ K : ℕ, ∃ x : RepackState K C, ∀ e, (x.1 e).val = 0 := by
            intro K
            exact ⟨⟨fun _ => ⟨0, Nat.succ_pos _⟩, hzero K⟩, fun _ => rfl⟩
          have hcard : ∀ K : ℕ, 2 ≤ K → 0 < Fintype.card (KellyLossNetworks.Routing.Edge K) := by
            intro K hK
            let i : Fin K := ⟨0, by omega⟩
            let j : Fin K := ⟨1, by omega⟩
            have hij : i ≠ j := by intro h; have := congrArg Fin.val h; simp [i, j] at this
            have he : ¬ (s(i, j)).IsDiag := by simpa using hij
            exact Fintype.card_pos_iff.mpr ⟨⟨s(i, j), he⟩⟩
          have hlossBounds : ∀ (K : ℕ), 2 ≤ K →
              ∀ (a : RepackState K C → KellyLossNetworks.Routing.Edge K → ℝ)
              (pi : RepackState K C → ℝ), IsRepackPolicy a →
              RepackStationary nu a pi → 0 ≤ repackLoss a pi ∧ repackLoss a pi ≤ 1 := by
            intro K hK a pi ha hpi
            have hn : 0 < (Fintype.card (KellyLossNetworks.Routing.Edge K) : ℝ) := by
              exact_mod_cast hcard K hK
            have hb : ∀ x, 0 ≤ ∑ e, (1 - a x e) ∧
                (∑ e, (1 - a x e)) ≤ Fintype.card (KellyLossNetworks.Routing.Edge K) := by
              intro x
              constructor
              · exact Finset.sum_nonneg (fun e _ => sub_nonneg.mpr (ha.1 x e).2)
              · calc
                  (∑ e, (1 - a x e)) ≤ ∑ _e : KellyLossNetworks.Routing.Edge K, (1 : ℝ) :=
                    Finset.sum_le_sum (fun e _ => by linarith [(ha.1 x e).1])
                  _ = _ := by simp
            unfold repackLoss
            constructor
            · exact div_nonneg (Finset.sum_nonneg (fun x _ => mul_nonneg (hpi.1 x) (hb x).1)) hn.le
            · apply (div_le_one hn).mpr
              calc
                (∑ x, pi x * ∑ e, (1 - a x e)) ≤
                    ∑ x, pi x * Fintype.card (KellyLossNetworks.Routing.Edge K) :=
                  Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hb x).2 (hpi.1 x))
                _ = _ := by rw [← Finset.sum_mul, hpi.2.1, one_mul]
          have hreject : ∀ K : ℕ, ∃ pi : RepackState K C → ℝ,
              IsRepackPolicy (fun (_ : RepackState K C) _ => 0) ∧
              RepackStationary nu (fun _ _ => 0) pi := by
            intro K
            obtain ⟨z, hz⟩ := hempty K
            have hq : ∀ y, repackGenerator nu (fun (_ : RepackState K C) _ => 0) z y = 0 := by
              intro y
              have hd : ∀ y e, ¬ RepackDeath z y e := by
                intro y e h
                simpa [hz e] using h.1
              simp [repackGenerator, hd]
            refine ⟨fun x => if x = z then 1 else 0, ?_, ?_⟩
            · constructor
              · intro x e; norm_num
              · intro x e h; rfl
            · refine ⟨?_, ?_, ?_⟩
              · intro x; dsimp; split_ifs <;> norm_num
              · simp
              · intro y; simp [hq]
          have hrejectLoss : ∀ K : ℕ, 2 ≤ K → ∃
              (a : RepackState K C → KellyLossNetworks.Routing.Edge K → ℝ)
              (pi : RepackState K C → ℝ), IsRepackPolicy a ∧ RepackStationary nu a pi ∧
              (1 : ℝ) = repackLoss a pi := by
            intro K hK
            obtain ⟨pi, ha, hpi⟩ := hreject K
            refine ⟨fun _ _ => 0, pi, ha, hpi, ?_⟩
            have hn : (Fintype.card (KellyLossNetworks.Routing.Edge K) : ℝ) ≠ 0 := by
              exact_mod_cast (hcard K hK).ne'
            unfold repackLoss
            simp only [sub_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
            rw [← Finset.sum_mul, hpi.2.1, one_mul, div_self hn]
          have hoptBounds : ∀ K : ℕ, 2 ≤ K →
              0 ≤ optimalRepackLoss C nu K ∧ optimalRepackLoss C nu K ≤ 1 := by
            intro K hK
            have hne : Set.Nonempty {l | ∃
                (a : RepackState K C → KellyLossNetworks.Routing.Edge K → ℝ)
                (pi : RepackState K C → ℝ), IsRepackPolicy a ∧ RepackStationary nu a pi ∧
                l = repackLoss a pi} := ⟨1, hrejectLoss K hK⟩
            have hb : BddBelow {l | ∃
                (a : RepackState K C → KellyLossNetworks.Routing.Edge K → ℝ)
                (pi : RepackState K C → ℝ), IsRepackPolicy a ∧ RepackStationary nu a pi ∧
                l = repackLoss a pi} := by
              refine ⟨0, ?_⟩
              rintro l ⟨a, pi, ha, hpi, rfl⟩
              exact (hlossBounds K hK a pi ha hpi).1
            constructor
            · apply le_csInf hne
              rintro l ⟨a, pi, ha, hpi, rfl⟩
              exact (hlossBounds K hK a pi ha hpi).1
            · exact csInf_le hb (hrejectLoss K hK)
          have halpha : 0 ≤ thresholdAlpha C nu ∧ thresholdAlpha C nu < 1 := by
            constructor
            · exact sub_nonneg.mpr (Nat.floor_le ENNReal.toReal_nonneg)
            · unfold thresholdAlpha thresholdS
              have h := Nat.lt_floor_add_one (thresholdHeight C nu).toReal
              linarith
          have hadmit : ∀ n, 0 ≤ provisionalAdmission C nu n ∧ provisionalAdmission C nu n ≤ 1 := by
            intro n
            unfold provisionalAdmission
            split_ifs <;> constructor <;> first | positivity | exact halpha.1 | exact halpha.2.le | norm_num
          have hcanonicalPolicy : ∀ K, IsRepackPolicy (canonicalRepackPolicy K C nu) := by
            intro K
            constructor
            · intro x e
              unfold canonicalRepackPolicy
              split_ifs
              · exact hadmit _
              · norm_num
            · intro x e h
              unfold canonicalRepackPolicy
              have hn : ¬ ∃ y : RepackState K C,
                  RepackBirth x y e ∧ RepackAim C (fun g => (y.1 g).val) := by
                rintro ⟨y, hy, _⟩
                exact h ⟨y, hy⟩
              simp [hn]
          have hweight : ∀ s alpha, 0 ≤ alpha → ∀ n, 0 ≤ thresholdWeight C s nu alpha n := by
            intro s alpha ha n
            unfold thresholdWeight
            split_ifs <;> positivity
          have hnormalizer : ∀ s alpha, 0 ≤ alpha →
              0 < ∑ k ∈ Finset.range (C+s+2), thresholdWeight C s nu alpha k := by
            intro s alpha ha
            apply Finset.sum_pos'
            · intro n hn; exact hweight s alpha ha n
            · refine ⟨0, by simp, ?_⟩
              simp [thresholdWeight]
          have hprob : ∀ s alpha, 0 ≤ alpha →
              (∀ n, 0 ≤ thresholdProb C s nu alpha n) ∧
              (∑ n ∈ Finset.range (C+s+2), thresholdProb C s nu alpha n) = 1 := by
            intro s alpha ha
            constructor
            · intro n
              exact div_nonneg (hweight s alpha ha n) (hnormalizer s alpha ha).le
            · simp only [thresholdProb, ← Finset.sum_div]
              exact div_self (hnormalizer s alpha ha).ne'
          have hcanonicalCompare : ∀ K, 2 ≤ K → ∀ pi,
              RepackStationary nu (canonicalRepackPolicy K C nu) pi →
              optimalRepackLoss C nu K ≤ repackLoss (canonicalRepackPolicy K C nu) pi := by
            intro K hK pi hpi
            apply csInf_le
            · refine ⟨0, ?_⟩
              rintro l ⟨a, rho, ha, hrho, rfl⟩
              exact (hlossBounds K hK a rho ha hrho).1
            · exact ⟨canonicalRepackPolicy K C nu, pi, hcanonicalPolicy K, hpi, rfl⟩
          have hpoissonRec : ∀ n : ℕ,
              ((n+1 : ℕ) : ℝ) * (nu^(n+1) / (Nat.factorial (n+1) : ℝ)) =
                nu * (nu^n / (Nat.factorial n : ℝ)) := by
            intro n
            rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
            have hn : ((n+1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp
            <;> ring
          have hweightRec : ∀ s alpha, 0 ≤ alpha → alpha ≤ 1 → ∀ n : ℕ,
              ((n+1 : ℕ) : ℝ) * thresholdWeight C s nu alpha (n+1) ≤
                nu * thresholdWeight C s nu alpha n := by
            intro s alpha ha hA n
            let b : ℕ → ℝ := fun k => if k ≤ C+s then 1 else if k = C+s+1 then alpha else 0
            have hb : b (n+1) ≤ b n := by
              by_cases h : n+1 ≤ C+s
              · have h' : n ≤ C+s := by omega
                simp [b, h, h']
              · by_cases he : n+1 = C+s+1
                · have h' : n ≤ C+s := by omega
                  simpa [b, h, he, h'] using hA
                · have hz : b (n+1) = 0 := by
                    change (if n+1 ≤ C+s then 1 else if n+1 = C+s+1 then alpha else 0) = 0
                    rw [if_neg h, if_neg he]
                  rw [hz]
                  dsimp [b]
                  split_ifs <;> positivity
            have hw : ∀ k, thresholdWeight C s nu alpha k = b k * (nu^k / (Nat.factorial k : ℝ)) := by
              intro k
              exact mul_div_assoc _ _ _
            calc
              ((n+1 : ℕ) : ℝ) * thresholdWeight C s nu alpha (n+1) =
                  b (n+1) * (((n+1 : ℕ) : ℝ) * (nu^(n+1) / (Nat.factorial (n+1) : ℝ))) := by rw [hw]; ring
              _ = b (n+1) * (nu * (nu^n / (Nat.factorial n : ℝ))) := by rw [hpoissonRec]
              _ ≤ b n * (nu * (nu^n / (Nat.factorial n : ℝ))) :=
                mul_le_mul_of_nonneg_right hb (by positivity)
              _ = nu * thresholdWeight C s nu alpha n := by rw [hw]; ring
          have hmeanBound : ∀ s alpha, 0 ≤ alpha → alpha ≤ 1 →
              (∑ n ∈ Finset.range (C+s+2), thresholdProb C s nu alpha n * n) ≤ nu := by
            intro s alpha ha hA
            have hnum : (∑ n ∈ Finset.range (C+s+2), thresholdWeight C s nu alpha n * n) ≤
                nu * (∑ n ∈ Finset.range (C+s+2), thresholdWeight C s nu alpha n) := by
              calc
                (∑ n ∈ Finset.range (C+s+2), thresholdWeight C s nu alpha n * n) =
                    ∑ n ∈ Finset.range (C+s+1), ((n+1 : ℕ) : ℝ) * thresholdWeight C s nu alpha (n+1) := by
                  rw [show C+s+2 = (C+s+1)+1 by omega, Finset.sum_range_succ']
                  simp only [Nat.cast_zero, mul_zero, add_zero]
                  apply Finset.sum_congr rfl
                  intro n hn; ring
                _ ≤ ∑ n ∈ Finset.range (C+s+1), nu * thresholdWeight C s nu alpha n :=
                  Finset.sum_le_sum (fun n _ => hweightRec s alpha ha hA n)
                _ ≤ ∑ n ∈ Finset.range (C+s+2), nu * thresholdWeight C s nu alpha n := by
                  apply Finset.sum_le_sum_of_subset_of_nonneg
                  · exact Finset.range_mono (by omega)
                  · intro n hn hn'; exact mul_nonneg hnu.le (hweight s alpha ha n)
                _ = _ := (Finset.mul_sum _ _ _).symm
            calc
              (∑ n ∈ Finset.range (C+s+2), thresholdProb C s nu alpha n * n) =
                  (∑ n ∈ Finset.range (C+s+2), thresholdWeight C s nu alpha n * n) /
                    (∑ n ∈ Finset.range (C+s+2), thresholdWeight C s nu alpha n) := by
                simp only [thresholdProb, ← mul_div_right_comm, Finset.sum_div]
              _ ≤ nu := (div_le_iff₀ (hnormalizer s alpha ha)).mpr hnum
          have hlowerBounds : 0 ≤ lowerRepackLoss C nu ∧ lowerRepackLoss C nu ≤ 1 := by
            unfold lowerRepackLoss
            split_ifs
            · norm_num
            · have hm := hmeanBound (thresholdS C nu) (thresholdAlpha C nu) halpha.1 halpha.2.le
              have hp := (hprob (thresholdS C nu) (thresholdAlpha C nu) halpha.1).1
              have hn : 0 ≤ ∑ n ∈ Finset.range (C+thresholdS C nu+2),
                  thresholdProb C (thresholdS C nu) nu (thresholdAlpha C nu) n * n := by
                exact Finset.sum_nonneg (fun n _ => mul_nonneg (hp n) (Nat.cast_nonneg n))
              unfold thresholdLoss
              constructor
              · have hd : (∑ n ∈ Finset.range (C+thresholdS C nu+2),
                    thresholdProb C (thresholdS C nu) nu (thresholdAlpha C nu) n * n) / nu ≤ 1 :=
                  (div_le_one hnu).mpr hm
                linarith
              · have hd := div_nonneg hn hnu.le
                linarith
          have hparts : ∀ s alpha, 0 ≤ alpha →
              thresholdSpare C s nu alpha - thresholdExcess C s nu alpha =
                (C : ℝ) - ∑ n ∈ Finset.range (C+s+2), thresholdProb C s nu alpha n * n := by
            intro s alpha ha
            have hid : ∀ n : ℕ, max ((C : ℝ)-n) 0 - max ((n : ℝ)-C) 0 = (C : ℝ)-n := by
              intro n
              by_cases h : (C : ℝ) ≤ n
              · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
              · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
            unfold thresholdSpare thresholdExcess
            calc
              (∑ n ∈ Finset.range (C+s+2), thresholdProb C s nu alpha n * max ((C : ℝ)-n) 0) -
                  (∑ n ∈ Finset.range (C+s+2), thresholdProb C s nu alpha n * max ((n : ℝ)-C) 0) =
                  ∑ n ∈ Finset.range (C+s+2), thresholdProb C s nu alpha n * ((C : ℝ)-n) := by
                rw [← Finset.sum_sub_distrib]
                apply Finset.sum_congr rfl
                intro n hn
                rw [← mul_sub, hid]
              _ = (C : ℝ) * (∑ n ∈ Finset.range (C+s+2), thresholdProb C s nu alpha n) -
                  ∑ n ∈ Finset.range (C+s+2), thresholdProb C s nu alpha n * n := by
                rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
                apply Finset.sum_congr rfl
                intro n hn; ring
              _ = _ := by rw [(hprob s alpha ha).2, mul_one]
          have hexcess : ∀ s alpha, 0 ≤ alpha →
              0 ≤ thresholdExcess C s nu alpha ∧ thresholdExcess C s nu alpha ≤
                ∑ n ∈ Finset.range (C+s+2), thresholdProb C s nu alpha n * n := by
            intro s alpha ha
            constructor
            · exact Finset.sum_nonneg (fun n _ => mul_nonneg ((hprob s alpha ha).1 n) (le_max_right _ _))
            · apply Finset.sum_le_sum
              intro n hn
              apply mul_le_mul_of_nonneg_left _ ((hprob s alpha ha).1 n)
              exact max_le (by have := Nat.cast_nonneg (α := ℝ) C; linarith) (Nat.cast_nonneg n)
          have hsmallHeight : 2 * nu < (C : ℝ) → thresholdHeight C nu = ⊤ := by
            intro hsmall
            have hs : ∀ s, thresholdSpare C s nu 0 > 2 * thresholdExcess C s nu 0 := by
              intro s
              have hm := hmeanBound s 0 (by norm_num) (by norm_num)
              have hg := (hexcess s 0 (by norm_num)).2
              have hh := hparts s 0 (by norm_num)
              linarith
            apply top_unique
            rw [← ENNReal.iSup_natCast]
            apply iSup_le
            intro s
            unfold thresholdHeight
            apply le_iSup_of_le s
            apply le_iSup_of_le 0
            apply le_iSup_of_le (show 0 ≤ (0 : ℝ) ∧ (0 : ℝ) < 1 ∧
              thresholdSpare C s nu 0 > 2 * thresholdExcess C s nu 0 from ⟨le_rfl, by norm_num, hs s⟩)
            simp
          have hsmallLower : 2 * nu < (C : ℝ) → lowerRepackLoss C nu = 0 := by
            intro hs
            simp [lowerRepackLoss, hsmallHeight hs]
          have hattained : ∀ K, 2 ≤ K → ∃
              (a : RepackState K C → KellyLossNetworks.Routing.Edge K → ℝ)
              (pi : RepackState K C → ℝ), IsRepackPolicy a ∧ RepackStationary nu a pi ∧
              optimalRepackLoss C nu K = repackLoss a pi := by
            intro K hK
            let P := (RepackState K C → KellyLossNetworks.Routing.Edge K → ℝ) × (RepackState K C → ℝ)
            let S : Set P := {v | IsRepackPolicy v.1 ∧ RepackStationary nu v.1 v.2}
            have hqcont : ∀ x y : RepackState K C,
                Continuous (fun v : P => ∑ e : KellyLossNetworks.Routing.Edge K,
                  ((if RepackBirth x y e then nu * v.1 x e else 0) +
                  (if RepackDeath x y e then ((x.1 e).val : ℝ) else 0))) := by
              intro x y
              apply continuous_finsetSum
              intro e he
              apply Continuous.add
              · by_cases h : RepackBirth x y e
                · simp only [h, if_true]
                  dsimp only [P]
                  fun_prop
                · simp only [h, if_false]
                  exact continuous_const
              · exact continuous_const
            have hgen : ∀ x y : RepackState K C,
                Continuous (fun v : P => repackGenerator nu v.1 x y) := by
              intro x y
              unfold repackGenerator
              by_cases h : x = y
              · simp only [if_pos h]
                apply Continuous.neg
                apply continuous_finsetSum
                intro z hz
                by_cases hh : z = x
                · simp only [if_pos hh]
                  exact continuous_const
                · simp only [if_neg hh]
                  exact hqcont x z
              · simp only [if_neg h]
                exact hqcont x y
            have hclosedA : IsClosed {v : P | IsRepackPolicy v.1} := by
              unfold IsRepackPolicy
              simp only [Set.ofPred_and, Set.ofPred_forall]
              apply IsClosed.inter
              · apply isClosed_iInter
                intro x
                apply isClosed_iInter
                intro e
                exact (isClosed_le (by dsimp only [P]; fun_prop) (by dsimp only [P]; fun_prop)).inter
                  (isClosed_le (by dsimp only [P]; fun_prop) (by dsimp only [P]; fun_prop))
              · apply isClosed_iInter
                intro x
                apply isClosed_iInter
                intro e
                apply isClosed_iInter
                intro h
                exact isClosed_eq (show Continuous (fun v : P => v.1 x e) by dsimp only [P]; fun_prop) continuous_const
            have hclosedPi : IsClosed {v : P | RepackStationary nu v.1 v.2} := by
              unfold RepackStationary
              simp only [Set.ofPred_and, Set.ofPred_forall]
              refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
              · exact isClosed_iInter (fun x => isClosed_le (by dsimp only [P]; fun_prop) (by dsimp only [P]; fun_prop))
              · exact isClosed_eq (by dsimp only [P]; fun_prop) continuous_const
              · apply isClosed_iInter
                intro y
                apply isClosed_eq _ continuous_const
                exact continuous_finsetSum _ (fun x _ => (by dsimp only [P]; fun_prop : Continuous (fun v : P => v.2 x)).mul (hgen x y))
            have hclosedS : IsClosed S := hclosedA.inter hclosedPi
            have hcompactS : IsCompact S := by
              apply (isCompact_Icc : IsCompact (Set.Icc (0 : P) 1)).of_isClosed_subset hclosedS
              rintro ⟨a, pi⟩ ⟨ha, hpi⟩
              have hp : ∀ x, pi x ≤ 1 := by
                intro x
                calc
                  pi x ≤ ∑ y, pi y := Finset.single_le_sum (fun y _ => hpi.1 y) (Finset.mem_univ x)
                  _ = 1 := hpi.2.1
              exact ⟨⟨fun x e => (ha.1 x e).1, hpi.1⟩, ⟨fun x e => (ha.1 x e).2, hp⟩⟩
            have hcont : Continuous (fun v : P => repackLoss v.1 v.2) := by
              unfold repackLoss
              dsimp only [P]
              fun_prop
            let V : Set ℝ := {l | ∃
              (a : RepackState K C → KellyLossNetworks.Routing.Edge K → ℝ)
              (pi : RepackState K C → ℝ), IsRepackPolicy a ∧ RepackStationary nu a pi ∧ l = repackLoss a pi}
            have hv : V = (fun v : P => repackLoss v.1 v.2) '' S := by
              ext l
              constructor
              · rintro ⟨a, pi, ha, hpi, rfl⟩
                exact ⟨(a, pi), ⟨ha, hpi⟩, rfl⟩
              · rintro ⟨⟨a, pi⟩, ⟨ha, hpi⟩, rfl⟩
                exact ⟨a, pi, ha, hpi, rfl⟩
            have hcompactV : IsCompact V := by rw [hv]; exact hcompactS.image hcont
            have hne : V.Nonempty := ⟨1, hrejectLoss K hK⟩
            exact hcompactV.sInf_mem hne
          have hbirthTotal : ∀ K (x y : RepackState K C) e, RepackBirth x y e →
              (∑ g, (y.1 g).val) = (∑ g, (x.1 g).val) + 1 := by
            intro K x y e hb
            calc
              (∑ g, (y.1 g).val) = ∑ g, ((x.1 g).val + if g = e then 1 else 0) :=
                Finset.sum_congr rfl (fun g _ => hb g)
              _ = _ := by rw [Finset.sum_add_distrib]; simp
          have hqnonneg : ∀ K
              (a : RepackState K C → KellyLossNetworks.Routing.Edge K → ℝ), IsRepackPolicy a →
              ∀ x y, x ≠ y → 0 ≤ repackGenerator nu a x y := by
            intro K a ha x y hxy
            unfold repackGenerator
            rw [if_neg hxy]
            apply Finset.sum_nonneg
            intro e he
            apply add_nonneg
            · split_ifs
              · exact mul_nonneg hnu.le (ha.1 x e).1
              · rfl
            · split_ifs <;> positivity
          have hbirthQpos : ∀ K
              (a : RepackState K C → KellyLossNetworks.Routing.Edge K → ℝ), IsRepackPolicy a →
              ∀ x y e, RepackBirth x y e → 0 < a x e → 0 < repackGenerator nu a x y := by
            intro K a ha x y e hb hap
            have hxy : x ≠ y := by
              intro hh
              have ht := hbirthTotal K x y e hb
              rw [hh] at ht
              omega
            unfold repackGenerator
            rw [if_neg hxy]
            have hterm : ∀ g : KellyLossNetworks.Routing.Edge K,
                0 ≤ ((if RepackBirth x y g then nu * a x g else 0) +
                (if RepackDeath x y g then ((x.1 g).val : ℝ) else 0)) := by
              intro g
              apply add_nonneg
              · split_ifs
                · exact mul_nonneg hnu.le (ha.1 x g).1
                · rfl
              · split_ifs <;> positivity
            apply Finset.sum_pos' (fun g _ => hterm g)
            refine ⟨e, Finset.mem_univ e, ?_⟩
            rw [if_pos hb]
            have hd : 0 ≤ (if RepackDeath x y e then ((x.1 e).val : ℝ) else 0) := by
              split_ifs <;> positivity
            exact add_pos_of_pos_of_nonneg (mul_pos hnu hap) hd
          have hsupport : ∀ K
              (a : RepackState K C → KellyLossNetworks.Routing.Edge K → ℝ)
              (pi : RepackState K C → ℝ), IsRepackPolicy a → RepackStationary nu a pi →
              ∀ x y, x ≠ y → 0 < pi x → 0 < repackGenerator nu a x y → 0 < pi y := by
            intro K a pi ha hpi x y hxy hpx hqxy
            by_contra h
            have hpy : pi y = 0 := le_antisymm (le_of_not_gt h) (hpi.1 y)
            have hsum : 0 < ∑ z, pi z * repackGenerator nu a z y := by
              apply Finset.sum_pos'
              · intro z hz
                by_cases hzy : z = y
                · subst z; simp [hpy]
                · exact mul_nonneg (hpi.1 z) (hqnonneg K a ha z y hzy)
              · exact ⟨x, Finset.mem_univ x, mul_pos hpx hqxy⟩
            rw [hpi.2.2 y] at hsum
            exact lt_irrefl 0 hsum
          have hpositiveLoss : ∀ K, 2 ≤ K →
              ∀ (a : RepackState K C → KellyLossNetworks.Routing.Edge K → ℝ)
              (pi : RepackState K C → ℝ), IsRepackPolicy a → RepackStationary nu a pi →
              0 < repackLoss a pi := by
            intro K hK a pi ha hpi
            let S := Finset.univ.filter (fun x : RepackState K C => 0 < pi x)
            have hs : S.Nonempty := by
              by_contra hn
              have hz : ∀ x, pi x = 0 := by
                intro x
                have hx : ¬ 0 < pi x := by
                  intro h
                  exact hn ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
                exact le_antisymm (le_of_not_gt hx) (hpi.1 x)
              have hp := hpi.2.1
              simp [hz] at hp
            obtain ⟨x, hx, hm⟩ := S.exists_max_image (fun y => ∑ g, (y.1 g).val) hs
            have hpx : 0 < pi x := (Finset.mem_filter.mp hx).2
            have hax : ∀ e, a x e = 0 := by
              intro e
              by_contra he
              have hap : 0 < a x e := lt_of_le_of_ne (ha.1 x e).1 (Ne.symm he)
              have hex : ∃ y, RepackBirth x y e := by
                by_contra hn
                exact he (ha.2 x e hn)
              obtain ⟨y, hbirth⟩ := hex
              have hxy : x ≠ y := by
                intro hh
                have ht := hbirthTotal K x y e hbirth
                rw [hh] at ht
                omega
              have hpy : 0 < pi y := hsupport K a pi ha hpi x y hxy hpx
                (hbirthQpos K a ha x y e hbirth hap)
              have hmy := hm y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpy⟩)
              have ht := hbirthTotal K x y e hbirth
              omega
            unfold repackLoss
            apply div_pos
            · apply Finset.sum_pos'
              · intro y hy
                exact mul_nonneg (hpi.1 y)
                  (Finset.sum_nonneg (fun e _ => sub_nonneg.mpr (ha.1 y e).2))
              · refine ⟨x, Finset.mem_univ x, ?_⟩
                apply mul_pos hpx
                simp only [hax, sub_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
                exact_mod_cast hcard K hK
            · exact_mod_cast hcard K hK
          have hpositiveOpt : ∀ K, 2 ≤ K → 0 < optimalRepackLoss C nu K := by
            intro K hK
            obtain ⟨a, pi, ha, hpi, heq⟩ := hattained K hK
            rw [heq]
            exact hpositiveLoss K hK a pi ha hpi
          have hstrictInfinite : thresholdHeight C nu = ⊤ →
              ∀ K, 2 ≤ K → lowerRepackLoss C nu < optimalRepackLoss C nu K := by
            intro hh K hK
            simpa [lowerRepackLoss, hh] using hpositiveOpt K hK
          have hrouteFor : ∀ K (p : RepackRoute K), ∃ e : KellyLossNetworks.Routing.Edge K,
              ∀ g, RouteFor p g ↔ g = e := by
            intro K p
            have hl : 2 ≤ p.1.val := p.2.2.2
            let i : Fin p.1.val := ⟨0, by omega⟩
            let j : Fin p.1.val := ⟨p.1.val-1, by omega⟩
            have hij : i ≠ j := by intro h; have := congrArg Fin.val h; dsimp [i, j] at this; omega
            have hpij : p.2.1 i ≠ p.2.1 j := fun h => hij (p.2.2.1 h)
            let e : KellyLossNetworks.Routing.Edge K := ⟨s(p.2.1 i, p.2.1 j), by simpa using hpij⟩
            refine ⟨e, ?_⟩
            intro g
            constructor
            · rintro ⟨i', j', hi, hj, hg⟩
              have hi' : i' = i := Fin.ext hi
              have hj' : j' = j := Fin.ext (by dsimp [j]; omega)
              subst i'; subst j'
              exact Subtype.ext hg
            · intro hg
              subst g
              exact ⟨i, j, rfl, by dsimp [j]; omega, rfl⟩
          have hforUses : ∀ K (p : RepackRoute K), p.1.val = 2 →
              ∀ e, RouteFor p e → RouteUses p e := by
            intro K p hl e he
            obtain ⟨i, j, hi, hj, he⟩ := he
            exact ⟨i, j, by omega, he⟩
          have hrouteUseCount : ∀ K (p : RepackRoute K) (v : ℝ), 0 ≤ v →
              (if p.1.val = 2 then v else 2 * v) ≤
                ∑ e : KellyLossNetworks.Routing.Edge K, if RouteUses p e then v else 0 := by
            intro K p v hv
            have hl : 2 ≤ p.1.val := p.2.2.2
            let i : Fin p.1.val := ⟨0, by omega⟩
            let j : Fin p.1.val := ⟨1, by omega⟩
            have hij : p.2.1 i ≠ p.2.1 j := by
              intro h
              have hh := congrArg Fin.val (p.2.2.1 h)
              dsimp [i, j] at hh
              omega
            let e : KellyLossNetworks.Routing.Edge K := ⟨s(p.2.1 i, p.2.1 j), by simpa using hij⟩
            have he : RouteUses p e := ⟨i, j, rfl, rfl⟩
            have ht : ∀ g : KellyLossNetworks.Routing.Edge K, 0 ≤ if RouteUses p g then v else 0 := by
              intro g; split_ifs <;> positivity
            by_cases htwo : p.1.val = 2
            · rw [if_pos htwo]
              calc
                v = (if RouteUses p e then v else 0) := by rw [if_pos he]
                _ ≤ _ := Finset.single_le_sum (fun g _ => ht g) (Finset.mem_univ _)
            · rw [if_neg htwo]
              have hthree : 3 ≤ p.1.val := by omega
              let k : Fin p.1.val := ⟨2, by omega⟩
              have hjk : p.2.1 j ≠ p.2.1 k := by
                intro h
                have hh := congrArg Fin.val (p.2.2.1 h)
                dsimp [j, k] at hh
                omega
              let g : KellyLossNetworks.Routing.Edge K := ⟨s(p.2.1 j, p.2.1 k), by simpa using hjk⟩
              have hg : RouteUses p g := ⟨j, k, rfl, rfl⟩
              have heg : e ≠ g := by
                intro h
                have hh := Sym2.eq_iff.mp (congrArg Subtype.val h)
                rcases hh with ⟨hh, _⟩ | ⟨hh, _⟩
                · exact hij hh
                · have hh' := congrArg Fin.val (p.2.2.1 hh)
                  dsimp [i, k] at hh'
                  omega
              calc
                2 * v = ∑ z ∈ ({e, g} : Finset (KellyLossNetworks.Routing.Edge K)),
                    if RouteUses p z then v else 0 := by simp [heg, he, hg]; ring
                _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun z _ _ => ht z)
          have hresource : ∀ K (n : KellyLossNetworks.Routing.Edge K → ℕ), RepackFeasible C n →
              (∑ e, ((n e : ℝ) + max ((n e : ℝ) - C) 0)) ≤
                (C : ℝ) * Fintype.card (KellyLossNetworks.Routing.Edge K) := by
            intro K n hn
            obtain ⟨f, hf, hdem, hcap⟩ := hn
            have hforSum : ∀ p : RepackRoute K, (∑ e, if RouteFor p e then f p else 0) = f p := by
              intro p
              obtain ⟨e, he⟩ := hrouteFor K p
              simp_rw [he]
              simp
            let D : KellyLossNetworks.Routing.Edge K → ℝ := fun e =>
              ∑ p : RepackRoute K, if p.1.val = 2 ∧ RouteFor p e then f p else 0
            have hdemand : (∑ e, (n e : ℝ)) = ∑ p, f p := by
              calc
                (∑ e, (n e : ℝ)) = ∑ e, ∑ p, if RouteFor p e then f p else 0 := by
                  apply Finset.sum_congr rfl
                  intro e he; exact (hdem e).symm
                _ = ∑ p, ∑ e, if RouteFor p e then f p else 0 := Finset.sum_comm
                _ = ∑ p, f p := Finset.sum_congr rfl (fun p _ => hforSum p)
            have hDtotal : (∑ e, D e) = ∑ p, if p.1.val = 2 then f p else 0 := by
              dsimp only [D]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro p hp
              by_cases h : p.1.val = 2
              · simp only [h, true_and, if_true]
                exact hforSum p
              · simp [h]
            have hDle : ∀ e, D e ≤ (n e : ℝ) ∧ D e ≤ (C : ℝ) := by
              intro e
              constructor
              · rw [← hdem e]
                apply Finset.sum_le_sum
                intro p hp
                by_cases h : p.1.val = 2 ∧ RouteFor p e
                · rw [if_pos h, if_pos h.2]
                · rw [if_neg h]
                  split_ifs
                  · exact hf p
                  · rfl
              · apply le_trans _ (hcap e)
                apply Finset.sum_le_sum
                intro p hp
                by_cases h : p.1.val = 2 ∧ RouteFor p e
                · rw [if_pos h, if_pos (hforUses K p h.1 e h.2)]
                · rw [if_neg h]
                  split_ifs
                  · exact hf p
                  · rfl
            have huse : 2 * (∑ e, (n e : ℝ)) - ∑ e, D e ≤
                (C : ℝ) * Fintype.card (KellyLossNetworks.Routing.Edge K) := by
              calc
                2 * (∑ e, (n e : ℝ)) - ∑ e, D e =
                    ∑ p : RepackRoute K, if p.1.val = 2 then f p else 2 * f p := by
                  rw [hdemand, hDtotal, Finset.mul_sum, ← Finset.sum_sub_distrib]
                  apply Finset.sum_congr rfl
                  intro p hp
                  split_ifs <;> ring
                _ ≤ ∑ p : RepackRoute K, ∑ e, if RouteUses p e then f p else 0 :=
                  Finset.sum_le_sum (fun p _ => hrouteUseCount K p (f p) (hf p))
                _ = ∑ e, ∑ p : RepackRoute K, if RouteUses p e then f p else 0 := Finset.sum_comm
                _ ≤ ∑ _e : KellyLossNetworks.Routing.Edge K, (C : ℝ) :=
                  Finset.sum_le_sum (fun e _ => hcap e)
                _ = _ := by simp [mul_comm]
            have hex : (∑ e, max ((n e : ℝ)-C) 0) ≤ (∑ e, (n e : ℝ)) - ∑ e, D e := by
              rw [← Finset.sum_sub_distrib]
              apply Finset.sum_le_sum
              intro e he
              exact max_le (by linarith [(hDle e).2]) (by linarith [(hDle e).1])
            rw [Finset.sum_add_distrib]
            linarith
          have hdownward : ∀ K (n m : KellyLossNetworks.Routing.Edge K → ℕ),
              RepackFeasible C n → (∀ e, m e ≤ n e) → RepackFeasible C m := by
            intro K n m hn hmn
            obtain ⟨f, hf, hdem, hcap⟩ := hn
            let ep : RepackRoute K → KellyLossNetworks.Routing.Edge K := fun p => (hrouteFor K p).choose
            have hep : ∀ p e, RouteFor p e ↔ e = ep p := fun p => (hrouteFor K p).choose_spec
            let r : KellyLossNetworks.Routing.Edge K → ℝ := fun e => if n e = 0 then 0 else (m e : ℝ) / n e
            have hr : ∀ e, 0 ≤ r e ∧ r e ≤ 1 := by
              intro e
              by_cases hn : n e = 0
              · simp [r, hn]
              · have hnp : 0 < (n e : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
                simp only [r, if_neg hn]
                constructor
                · exact div_nonneg (Nat.cast_nonneg _) hnp.le
                · exact (div_le_one hnp).mpr (by exact_mod_cast hmn e)
            have hrmul : ∀ e, r e * (n e : ℝ) = m e := by
              intro e
              by_cases hn : n e = 0
              · have hm : m e = 0 := by have := hmn e; omega
                simp [r, hn, hm]
              · have hnr : (n e : ℝ) ≠ 0 := by exact_mod_cast hn
                simp [r, hn, div_mul_cancel₀ _ hnr]
            refine ⟨fun p => f p * r (ep p), ?_, ?_, ?_⟩
            · intro p
              exact mul_nonneg (hf p) (hr _).1
            · intro e
              calc
                (∑ p, if RouteFor p e then f p * r (ep p) else 0) =
                    r e * (∑ p, if RouteFor p e then f p else 0) := by
                  rw [Finset.mul_sum]
                  apply Finset.sum_congr rfl
                  intro p hp
                  by_cases h : RouteFor p e
                  · have he : ep p = e := ((hep p e).mp h).symm
                    simp [h, he, mul_comm]
                  · simp [h]
                _ = r e * (n e : ℝ) := by rw [hdem]
                _ = _ := hrmul e
            · intro e
              apply le_trans _ (hcap e)
              apply Finset.sum_le_sum
              intro p hp
              by_cases h : RouteUses p e
              · simp only [if_pos h]
                exact mul_le_of_le_one_right (hf p) (hr _).2
              · simp only [if_neg h, le_refl]
          have hdeathExists : ∀ K (x : RepackState K C) e, 0 < (x.1 e).val →
              ∃ y : RepackState K C, RepackDeath x y e ∧ RepackBirth y x e := by
            intro K x e hx
            let z : KellyLossNetworks.Routing.Edge K → Fin (C * Fintype.card (KellyLossNetworks.Routing.Edge K) + 1) :=
              fun g => ⟨(x.1 g).val - if g = e then 1 else 0,
                lt_of_le_of_lt (Nat.sub_le _ _) (x.1 g).isLt⟩
            have hz : RepackFeasible C (fun g => (z g).val) :=
              hdownward K _ _ x.2 (fun g => Nat.sub_le _ _)
            let y : RepackState K C := ⟨z, hz⟩
            refine ⟨y, ⟨hx, fun g => rfl⟩, ?_⟩
            intro g
            change (x.1 g).val = ((x.1 g).val - if g = e then 1 else 0) + if g = e then 1 else 0
            by_cases hg : g = e
            · subst g
              simp
              omega
            · simp [hg]
          have hdeathQpos : ∀ K
              (a : RepackState K C → KellyLossNetworks.Routing.Edge K → ℝ), IsRepackPolicy a →
              ∀ x y e, RepackDeath x y e → RepackBirth y x e → 0 < repackGenerator nu a x y := by
            intro K a ha x y e hd hb
            have hxy : x ≠ y := by
              intro hh
              have ht := hbirthTotal K y x e hb
              rw [hh] at ht
              omega
            unfold repackGenerator
            rw [if_neg hxy]
            apply Finset.sum_pos'
            · intro g hg
              apply add_nonneg
              · split_ifs
                · exact mul_nonneg hnu.le (ha.1 x g).1
                · rfl
              · split_ifs <;> positivity
            · refine ⟨e, Finset.mem_univ _, ?_⟩
              rw [if_pos hd]
              have hp : 0 < ((x.1 e).val : ℝ) := by exact_mod_cast hd.1
              have hn : 0 ≤ (if RepackBirth x y e then nu * a x e else 0) := by
                split_ifs
                · exact mul_nonneg hnu.le (ha.1 x e).1
                · rfl
              linarith
          have hemptyPositive : ∀ K
              (a : RepackState K C → KellyLossNetworks.Routing.Edge K → ℝ)
              (pi : RepackState K C → ℝ), IsRepackPolicy a → RepackStationary nu a pi →
              ∃ z : RepackState K C, (∀ e, (z.1 e).val = 0) ∧ 0 < pi z := by
            intro K a pi ha hpi
            let S := Finset.univ.filter (fun x : RepackState K C => 0 < pi x)
            have hs : S.Nonempty := by
              by_contra hn
              have hz : ∀ x, pi x = 0 := by
                intro x
                have hx : ¬ 0 < pi x := by
                  intro h
                  exact hn ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
                exact le_antisymm (le_of_not_gt hx) (hpi.1 x)
              have hp := hpi.2.1
              simp [hz] at hp
            obtain ⟨x, hx, hm⟩ := S.exists_min_image (fun y => ∑ g, (y.1 g).val) hs
            have hpx : 0 < pi x := (Finset.mem_filter.mp hx).2
            refine ⟨x, ?_, hpx⟩
            intro e
            by_contra he
            have hpos : 0 < (x.1 e).val := Nat.pos_of_ne_zero he
            obtain ⟨y, hd, hb⟩ := hdeathExists K x e hpos
            have hxy : x ≠ y := by
              intro hh
              have ht := hbirthTotal K y x e hb
              rw [hh] at ht
              omega
            have hpy : 0 < pi y := hsupport K a pi ha hpi x y hxy hpx (hdeathQpos K a ha x y e hd hb)
            have ht := hbirthTotal K y x e hb
            have hmy := hm y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpy⟩)
            omega
          have hresourceStrict : ∀ K, 2 ≤ K →
              ∀ (a : RepackState K C → KellyLossNetworks.Routing.Edge K → ℝ)
              (pi : RepackState K C → ℝ), IsRepackPolicy a → RepackStationary nu a pi →
              (∑ x, pi x * ∑ e, (((x.1 e).val : ℝ) + max (((x.1 e).val : ℝ)-C) 0)) <
                (C : ℝ) * Fintype.card (KellyLossNetworks.Routing.Edge K) := by
            intro K hK a pi ha hpi
            obtain ⟨z, hz, hpz⟩ := hemptyPositive K a pi ha hpi
            have hT : 0 < (C : ℝ) * Fintype.card (KellyLossNetworks.Routing.Edge K) := by
              apply mul_pos
              · exact_mod_cast (show 0 < C by omega)
              · exact_mod_cast hcard K hK
            calc
              (∑ x, pi x * ∑ e, (((x.1 e).val : ℝ) + max (((x.1 e).val : ℝ)-C) 0)) <
                  ∑ x, pi x * ((C : ℝ) * Fintype.card (KellyLossNetworks.Routing.Edge K)) := by
                apply Finset.sum_lt_sum
                · intro x hx
                  exact mul_le_mul_of_nonneg_left (hresource K _ x.2) (hpi.1 x)
                · refine ⟨z, Finset.mem_univ _, ?_⟩
                  have hzero : (∑ e, (((z.1 e).val : ℝ) + max (((z.1 e).val : ℝ)-C) 0)) = 0 := by
                    simp [hz]
                  rw [hzero, mul_zero]
                  exact mul_pos hpz hT
              _ = _ := by rw [← Finset.sum_mul, hpi.2.1, one_mul]
          have hrowSum : ∀ K
              (a : RepackState K C → KellyLossNetworks.Routing.Edge K → ℝ) x,
              (∑ y, repackGenerator nu a x y) = 0 := by
            intro K a x
            let q : RepackState K C → RepackState K C → ℝ := fun x y =>
              ∑ e, ((if RepackBirth x y e then nu * a x e else 0) +
                (if RepackDeath x y e then ((x.1 e).val : ℝ) else 0))
            let T : ℝ := ∑ z, if z = x then 0 else q x z
            have heq : ∀ y, repackGenerator nu a x y =
                (if y = x then -T else 0) + (if y = x then 0 else q x y) := by
              intro y
              by_cases h : x = y
              · subst y; simp [repackGenerator, q, T]
              · have h' : y ≠ x := Ne.symm h
                simp [repackGenerator, q, T, h, h']
            simp_rw [heq]
            rw [Finset.sum_add_distrib]
            simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
            change -T + T = 0
            ring
          have hstationaryTest : ∀ K
              (a : RepackState K C → KellyLossNetworks.Routing.Edge K → ℝ)
              (pi : RepackState K C → ℝ), RepackStationary nu a pi → ∀ f : RepackState K C → ℝ,
              (∑ x, pi x * ∑ y, repackGenerator nu a x y * (f y - f x)) = 0 := by
            intro K a pi hpi f
            have hp : (∑ x, ∑ y, pi x * repackGenerator nu a x y * f y) = 0 := by
              rw [Finset.sum_comm]
              apply Finset.sum_eq_zero
              intro y hy
              rw [← Finset.sum_mul, hpi.2.2 y, zero_mul]
            have hn : (∑ x, ∑ y, pi x * repackGenerator nu a x y * f x) = 0 := by
              apply Finset.sum_eq_zero
              intro x hx
              calc
                (∑ y, pi x * repackGenerator nu a x y * f x) =
                    pi x * f x * (∑ y, repackGenerator nu a x y) := by
                  rw [Finset.mul_sum]
                  apply Finset.sum_congr rfl
                  intro y hy; ring
                _ = 0 := by rw [hrowSum, mul_zero]
            calc
              (∑ x, pi x * ∑ y, repackGenerator nu a x y * (f y - f x)) =
                  (∑ x, ∑ y, pi x * repackGenerator nu a x y * f y) -
                  (∑ x, ∑ y, pi x * repackGenerator nu a x y * f x) := by
                rw [← Finset.sum_sub_distrib]
                apply Finset.sum_congr rfl
                intro x hx
                rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
                apply Finset.sum_congr rfl
                intro y hy; ring
              _ = 0 := by rw [hp, hn]; ring
          have hbirthUnique : ∀ K (x y z : RepackState K C) e,
              RepackBirth x y e → RepackBirth x z e → y = z := by
            intro K x y z e hy hz
            apply Subtype.ext
            funext g
            apply Fin.ext
            exact (hy g).trans (hz g).symm
          have hdeathUnique : ∀ K (x y z : RepackState K C) e,
              RepackDeath x y e → RepackDeath x z e → y = z := by
            intro K x y z e hy hz
            apply Subtype.ext
            funext g
            apply Fin.ext
            exact (hy.2 g).trans (hz.2 g).symm
          have hbirthIncrement : ∀ K (x y : RepackState K C) e, RepackBirth x y e → ∀ g,
              ((y.1 g).val : ℝ) - (x.1 g).val = if g = e then 1 else 0 := by
            intro K x y e hb g
            have hh := hb g
            by_cases h : g = e
            · simp only [if_pos h] at hh ⊢
              have hh' : ((y.1 g).val : ℝ) = ((x.1 g).val : ℝ) + 1 := by exact_mod_cast hh
              linarith
            · simp only [if_neg h, Nat.add_zero] at hh ⊢
              rw [hh]; ring
          have hcoordGenerator : ∀ K
              (a : RepackState K C → KellyLossNetworks.Routing.Edge K → ℝ), IsRepackPolicy a →
              ∀ x g, (∑ y, repackGenerator nu a x y * (((y.1 g).val : ℝ) - (x.1 g).val)) =
                nu * a x g - (x.1 g).val := by
            intro K a ha x g
            let d : RepackState K C → ℝ := fun y => ((y.1 g).val : ℝ) - (x.1 g).val
            let B : KellyLossNetworks.Routing.Edge K → ℝ := fun e =>
              ∑ y, (if RepackBirth x y e then nu * a x e else 0) * d y
            let D : KellyLossNetworks.Routing.Edge K → ℝ := fun e =>
              ∑ y, (if RepackDeath x y e then ((x.1 e).val : ℝ) else 0) * d y
            have hB : ∀ e, B e = if g = e then nu * a x e else 0 := by
              intro e
              by_cases hex : ∃ y, RepackBirth x y e
              · obtain ⟨z, hz⟩ := hex
                have hi : ∀ y, RepackBirth x y e ↔ y = z := by
                  intro y
                  exact ⟨fun h => hbirthUnique K x y z e h hz, fun h => h ▸ hz⟩
                calc
                  B e = nu * a x e * d z := by dsimp only [B]; simp_rw [hi]; simp
                  _ = _ := by
                    dsimp only [d]
                    rw [hbirthIncrement K x z e hz g]
                    split_ifs <;> ring
              · have hz : a x e = 0 := ha.2 x e hex
                simp [B, hz]
            have hD : ∀ e, D e = if g = e then -((x.1 e).val : ℝ) else 0 := by
              intro e
              by_cases hn : 0 < (x.1 e).val
              · obtain ⟨z, hz, hb⟩ := hdeathExists K x e hn
                have hi : ∀ y, RepackDeath x y e ↔ y = z := by
                  intro y
                  exact ⟨fun h => hdeathUnique K x y z e h hz, fun h => h ▸ hz⟩
                calc
                  D e = ((x.1 e).val : ℝ) * d z := by dsimp only [D]; simp_rw [hi]; simp
                  _ = _ := by
                    dsimp only [d]
                    have hh := hbirthIncrement K z x e hb g
                    split_ifs at hh ⊢ <;> nlinarith
              · have hi : ∀ y, ¬ RepackDeath x y e := fun y h => hn h.1
                have hz : (x.1 e).val = 0 := Nat.eq_zero_of_not_pos hn
                simp [D, hi, hz]
            calc
              (∑ y, repackGenerator nu a x y * (((y.1 g).val : ℝ) - (x.1 g).val)) =
                  ∑ y, (∑ e : KellyLossNetworks.Routing.Edge K,
                    ((if RepackBirth x y e then nu * a x e else 0) +
                    (if RepackDeath x y e then ((x.1 e).val : ℝ) else 0))) * d y := by
                apply Finset.sum_congr rfl
                intro y hy
                by_cases hxy : x = y
                · subst y; simp [d]
                · simp only [repackGenerator, if_neg hxy]
                  rfl
              _ = ∑ e, (B e + D e) := by
                simp only [Finset.sum_mul, add_mul]
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl
                intro e he
                rw [Finset.sum_add_distrib]
              _ = _ := by
                simp_rw [hB, hD]
                rw [Finset.sum_add_distrib]
                simp [sub_eq_add_neg]
          have hcoordBalance : ∀ K
              (a : RepackState K C → KellyLossNetworks.Routing.Edge K → ℝ)
              (pi : RepackState K C → ℝ), IsRepackPolicy a → RepackStationary nu a pi → ∀ e,
              nu * (∑ x, pi x * a x e) = ∑ x, pi x * ((x.1 e).val : ℝ) := by
            intro K a pi ha hpi e
            have ht := hstationaryTest K a pi hpi (fun x => ((x.1 e).val : ℝ))
            simp_rw [hcoordGenerator K a ha] at ht
            simp_rw [mul_sub, Finset.sum_sub_distrib] at ht
            have heq : (∑ x, pi x * (nu * a x e)) = nu * (∑ x, pi x * a x e) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro x hx; ring
            rw [heq] at ht
            linarith
          have hlossIdentity : ∀ K, 2 ≤ K →
              ∀ (a : RepackState K C → KellyLossNetworks.Routing.Edge K → ℝ)
              (pi : RepackState K C → ℝ), IsRepackPolicy a → RepackStationary nu a pi →
              repackLoss a pi = 1 -
                (∑ x, pi x * ∑ e, ((x.1 e).val : ℝ)) /
                  (nu * Fintype.card (KellyLossNetworks.Routing.Edge K)) := by
            intro K hK a pi ha hpi
            have hN : (∑ x, pi x * ∑ e, ((x.1 e).val : ℝ)) =
                nu * (∑ x, pi x * ∑ e, a x e) := by
              calc
                (∑ x, pi x * ∑ e, ((x.1 e).val : ℝ)) = ∑ e, ∑ x, pi x * ((x.1 e).val : ℝ) := by
                  simp only [Finset.mul_sum]
                  rw [Finset.sum_comm]
                _ = ∑ e, nu * (∑ x, pi x * a x e) :=
                  Finset.sum_congr rfl (fun e _ => (hcoordBalance K a pi ha hpi e).symm)
                _ = _ := by
                  simp only [Finset.mul_sum]
                  rw [Finset.sum_comm]
            have hL : (∑ x, pi x * ∑ e, (1 - a x e)) =
                Fintype.card (KellyLossNetworks.Routing.Edge K) - ∑ x, pi x * ∑ e, a x e := by
              calc
                (∑ x, pi x * ∑ e, (1 - a x e)) =
                    ∑ x, (pi x * Fintype.card (KellyLossNetworks.Routing.Edge K) - pi x * ∑ e, a x e) := by
                  apply Finset.sum_congr rfl
                  intro x hx
                  rw [Finset.sum_sub_distrib]
                  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
                  ring
                _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hpi.2.1, one_mul]
            have hE : (Fintype.card (KellyLossNetworks.Routing.Edge K) : ℝ) ≠ 0 := by
              exact_mod_cast (hcard K hK).ne'
            unfold repackLoss
            rw [hL, hN]
            field_simp
            <;> ring
          have hcrudeLower : ∀ K, 2 ≤ K →
              1 - (C : ℝ) / nu < optimalRepackLoss C nu K := by
            intro K hK
            obtain ⟨a, pi, ha, hpi, heq⟩ := hattained K hK
            have hres := hresourceStrict K hK a pi ha hpi
            have hN : (∑ x, pi x * ∑ e, ((x.1 e).val : ℝ)) <
                (C : ℝ) * Fintype.card (KellyLossNetworks.Routing.Edge K) := by
              apply lt_of_le_of_lt _ hres
              apply Finset.sum_le_sum
              intro x hx
              apply mul_le_mul_of_nonneg_left _ (hpi.1 x)
              apply Finset.sum_le_sum
              intro e he
              exact le_add_of_nonneg_right (le_max_right _ _)
            rw [heq, hlossIdentity K hK a pi ha hpi]
            have hEp : 0 < (Fintype.card (KellyLossNetworks.Routing.Edge K) : ℝ) := by
              exact_mod_cast hcard K hK
            have hratio : (∑ x, pi x * ∑ e, ((x.1 e).val : ℝ)) /
                (nu * Fintype.card (KellyLossNetworks.Routing.Edge K)) < (C : ℝ) / nu := by
              apply (div_lt_iff₀ (mul_pos hnu hEp)).mpr
              have hEq : (C : ℝ) / nu * (nu * Fintype.card (KellyLossNetworks.Routing.Edge K)) =
                  (C : ℝ) * Fintype.card (KellyLossNetworks.Routing.Edge K) := by field_simp
              rw [hEq]
              exact hN
            linarith
          have haimDown : ∀ K (n m : KellyLossNetworks.Routing.Edge K → ℕ),
              RepackAim C n → (∀ e, m e ≤ n e) → RepackAim C m := by
            intro K n m hn hmn
            obtain ⟨f, hf, hend, hdem, hcap⟩ := hn
            let R : (KellyLossNetworks.Routing.Edge K → ℕ) → KellyLossNetworks.Routing.Edge K → ℝ :=
              fun n e => max ((n e : ℝ)-C) 0
            have hR : ∀ e, 0 ≤ R m e ∧ R m e ≤ R n e := by
              intro e
              refine ⟨le_max_right _ _, ?_⟩
              apply max_le_max _ le_rfl
              exact sub_le_sub_right (by exact_mod_cast hmn e) _
            let r : KellyLossNetworks.Routing.Edge K → ℝ := fun e => if R n e = 0 then 0 else R m e / R n e
            have hr : ∀ e, 0 ≤ r e ∧ r e ≤ 1 := by
              intro e
              by_cases hz : R n e = 0
              · simp [r, hz]
              · have hp : 0 < R n e := lt_of_le_of_ne (le_max_right _ _) (Ne.symm hz)
                simp only [r, if_neg hz]
                exact ⟨div_nonneg (hR e).1 hp.le, (div_le_one hp).mpr (hR e).2⟩
            have hrmul : ∀ e, r e * R n e = R m e := by
              intro e
              by_cases hz : R n e = 0
              · have hm : R m e = 0 := le_antisymm (by simpa [hz] using (hR e).2) (hR e).1
                simp [r, hz, hm]
              · simp [r, hz]
            refine ⟨fun e k => r e * f e k, ?_, ?_, ?_, ?_⟩
            · intro e k; exact mul_nonneg (hr e).1 (hf e k)
            · intro e k hk
              change r e * f e k = 0
              rw [hend e k hk, mul_zero]
            · intro e
              rw [← Finset.mul_sum, hdem e]
              exact hrmul e
            · intro g
              apply le_trans _ (hcap g)
              apply add_le_add
              · exact min_le_min (by exact_mod_cast hmn g) le_rfl
              · unfold KellyLossNetworks.Routing.detourLoad
                apply Finset.sum_le_sum
                intro e he
                apply Finset.sum_le_sum
                intro k hk
                split_ifs
                · exact mul_le_of_le_one_left (hf e k) (hr e).2
                · rfl
          have haimZero : ∀ K, RepackAim (K := K) C (fun _ => 0) := by
            intro K
            refine ⟨fun _ _ => 0, ?_, ?_, ?_, ?_⟩
            · simp
            · simp
            · simp
            · simp [KellyLossNetworks.Routing.detourLoad]
          have hdeathInv : ∀ K (x y : RepackState K C) e,
              RepackDeath x y e ↔ RepackBirth y x e := by
            intro K x y e
            constructor
            · intro hd
              obtain ⟨z, hz, hb⟩ := hdeathExists K x e hd.1
              have hh := hdeathUnique K x y z e hd hz
              simpa only [hh] using hb
            · intro hb
              constructor
              · have h := hb e
                simp at h
                omega
              · intro g
                have h := hb g
                by_cases hg : g = e
                · simp only [if_pos hg] at h ⊢
                  omega
                · simpa only [if_neg hg, Nat.add_zero, Nat.sub_zero] using h.symm
          let canonicalWeight : ℕ → ℝ := fun n =>
            if thresholdHeight C nu = ⊤ then nu^n / (Nat.factorial n : ℝ)
            else thresholdWeight C (thresholdS C nu) nu (thresholdAlpha C nu) n
          let canonicalNetworkWeight : ∀ K, RepackState K C → ℝ := fun K x =>
            if RepackAim C (fun e => (x.1 e).val) then ∏ e, canonicalWeight (x.1 e).val else 0
          have hcanonicalProductStationary : ∀ K,
              RepackStationary nu (canonicalRepackPolicy K C nu)
                (fun x => canonicalNetworkWeight K x / ∑ y, canonicalNetworkWeight K y) := by
            intro K
            let w : ℕ → ℝ := fun n => if thresholdHeight C nu = ⊤ then nu^n / (Nat.factorial n : ℝ)
              else thresholdWeight C (thresholdS C nu) nu (thresholdAlpha C nu) n
            have hw : ∀ n, 0 ≤ w n := by
              intro n
              dsimp only [w]
              split_ifs
              · positivity
              · exact hweight _ _ halpha.1 n
            have hw0 : w 0 = 1 := by simp [w, thresholdWeight]
            have hwrec : ∀ n, nu * provisionalAdmission C nu n * w n = ((n+1 : ℕ) : ℝ) * w (n+1) := by
              intro n
              by_cases ht : thresholdHeight C nu = ⊤
              · simp only [w, provisionalAdmission, if_pos ht]
                simpa only [mul_one] using (hpoissonRec n).symm
              · simp only [w, provisionalAdmission, if_neg ht]
                by_cases hn : n < C + thresholdS C nu
                · have hle : n ≤ C + thresholdS C nu := by omega
                  have hsucc : n+1 ≤ C + thresholdS C nu := by omega
                  simp only [if_pos hn, thresholdWeight, if_pos hle, if_pos hsucc, one_mul, mul_one]
                  exact (hpoissonRec n).symm
                · by_cases he : n = C + thresholdS C nu
                  · have hle : n ≤ C + thresholdS C nu := by omega
                    have hsucc : ¬ n+1 ≤ C + thresholdS C nu := by omega
                    have hsuccEq : n+1 = C+thresholdS C nu+1 := by omega
                    simp only [if_neg hn, if_pos he, thresholdWeight, if_pos hle, if_neg hsucc,
                      if_pos hsuccEq, one_mul]
                    have hh := hpoissonRec n
                    calc
                      nu * thresholdAlpha C nu * (nu ^ n / (Nat.factorial n : ℝ)) =
                          thresholdAlpha C nu * (nu * (nu ^ n / (Nat.factorial n : ℝ))) := by ring
                      _ = thresholdAlpha C nu * (((n+1 : ℕ) : ℝ) * (nu^(n+1) / (Nat.factorial (n+1) : ℝ))) := by rw [hh]
                      _ = _ := by ring
                  · have hsucc : ¬ n+1 ≤ C+thresholdS C nu := by omega
                    have hsuccEq : n+1 ≠ C+thresholdS C nu+1 := by omega
                    simp [if_neg hn, if_neg he, thresholdWeight, hsucc, hsuccEq]
            let W : RepackState K C → ℝ := fun x =>
              if RepackAim C (fun e => (x.1 e).val) then ∏ e, w (x.1 e).val else 0
            have hW : ∀ x, 0 ≤ W x := by
              intro x
              dsimp only [W]
              split_ifs
              · exact Finset.prod_nonneg (fun e _ => hw _)
              · rfl
            have hZ : 0 < ∑ x, W x := by
              apply Finset.sum_pos' (fun x _ => hW x)
              obtain ⟨z, hz⟩ := hempty K
              refine ⟨z, Finset.mem_univ _, ?_⟩
              have haim : RepackAim C (fun e => (z.1 e).val) := by simpa only [hz] using haimZero K
              simp [W, hz, hw0, haimZero K]
            have hbirthBalance : ∀ (x y : RepackState K C) e,
                W x * (if RepackBirth x y e then nu * canonicalRepackPolicy K C nu x e else 0) =
                  W y * (if RepackDeath y x e then ((y.1 e).val : ℝ) else 0) := by
              intro x y e
              by_cases hb : RepackBirth x y e
              · have hd : RepackDeath y x e := (hdeathInv K y x e).mpr hb
                rw [if_pos hb, if_pos hd]
                have ha : canonicalRepackPolicy K C nu x e =
                    if RepackAim C (fun g => (y.1 g).val) then provisionalAdmission C nu (x.1 e).val else 0 := by
                  unfold canonicalRepackPolicy
                  have hi : (∃ z : RepackState K C, RepackBirth x z e ∧ RepackAim C (fun g => (z.1 g).val)) ↔
                      RepackAim C (fun g => (y.1 g).val) := by
                    constructor
                    · rintro ⟨z, hz, haim⟩
                      simpa only [hbirthUnique K x z y e hz hb] using haim
                    · intro haim; exact ⟨y, hb, haim⟩
                  simp only [hi]
                rw [ha]
                by_cases hy : RepackAim C (fun g => (y.1 g).val)
                · have hx : RepackAim C (fun g => (x.1 g).val) :=
                    haimDown K _ _ hy (fun g => by have := hb g; omega)
                  simp only [W, if_pos hx, if_pos hy]
                  have he : (y.1 e).val = (x.1 e).val + 1 := by simpa using hb e
                  have hother : ∀ g ∈ Finset.univ.erase e, w (x.1 g).val = w (y.1 g).val := by
                    intro g hg
                    have hge : g ≠ e := (Finset.mem_erase.mp hg).1
                    have hh : (y.1 g).val = (x.1 g).val := by simpa [hge] using hb g
                    rw [hh]
                  have hp : (∏ g ∈ Finset.univ.erase e, w (x.1 g).val) =
                      ∏ g ∈ Finset.univ.erase e, w (y.1 g).val := Finset.prod_congr rfl hother
                  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e),
                    ← Finset.mul_prod_erase _ _ (Finset.mem_univ e), ← hp, he]
                  have hh := hwrec (x.1 e).val
                  linear_combination (∏ g ∈ Finset.univ.erase e, w (x.1 g).val) * hh
                · simp [hy, W]
              · have hd : ¬ RepackDeath y x e := fun hd => hb ((hdeathInv K y x e).mp hd)
                simp [hb, hd]
            have hbalance : ∀ x y : RepackState K C,
                W x * repackGenerator nu (canonicalRepackPolicy K C nu) x y =
                  W y * repackGenerator nu (canonicalRepackPolicy K C nu) y x := by
              intro x y
              by_cases hxy : x = y
              · subst y; rfl
              · have hyx : y ≠ x := Ne.symm hxy
                simp only [repackGenerator, if_neg hxy, if_neg hyx, Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro e he
                rw [mul_add, mul_add, hbirthBalance x y e, hbirthBalance y x e]
                ring
            change RepackStationary nu (canonicalRepackPolicy K C nu) (fun x => W x / ∑ y, W y)
            refine ⟨fun x => div_nonneg (hW x) hZ.le, ?_, ?_⟩
            · rw [← Finset.sum_div, div_self hZ.ne']
            · intro y
              calc
                (∑ x, W x / (∑ z, W z) * repackGenerator nu (canonicalRepackPolicy K C nu) x y) =
                    (W y / (∑ z, W z)) * ∑ x, repackGenerator nu (canonicalRepackPolicy K C nu) y x := by
                  rw [Finset.mul_sum]
                  apply Finset.sum_congr rfl
                  intro x hx
                  have hh := hbalance x y
                  simpa only [div_mul_eq_mul_div] using congrArg (fun t => t / (∑ z, W z)) hh
                _ = 0 := by rw [hrowSum, mul_zero]
          have hcanonicalStationary : ∀ K, ∃ pi : RepackState K C → ℝ,
              RepackStationary nu (canonicalRepackPolicy K C nu) pi := by
            intro K
            exact ⟨_, hcanonicalProductStationary K⟩
          have hcanonicalBounds : ∀ K, 2 ≤ K →
              optimalRepackLoss C nu K ≤ canonicalRepackLoss C nu K ∧ canonicalRepackLoss C nu K ≤ 1 := by
            intro K hK
            obtain ⟨pi, hpi⟩ := hcanonicalStationary K
            have hne : Set.Nonempty {l | ∃ rho, RepackStationary nu (canonicalRepackPolicy K C nu) rho ∧
                l = repackLoss (canonicalRepackPolicy K C nu) rho} := ⟨_, pi, hpi, rfl⟩
            have hb : BddBelow {l | ∃ rho, RepackStationary nu (canonicalRepackPolicy K C nu) rho ∧
                l = repackLoss (canonicalRepackPolicy K C nu) rho} := by
              refine ⟨0, ?_⟩
              rintro l ⟨rho, hrho, rfl⟩
              exact (hlossBounds K hK _ rho (hcanonicalPolicy K) hrho).1
            constructor
            · apply le_csInf hne
              rintro l ⟨rho, hrho, rfl⟩
              exact hcanonicalCompare K hK rho hrho
            · exact (csInf_le hb ⟨pi, hpi, rfl⟩).trans
                (hlossBounds K hK _ pi (hcanonicalPolicy K) hpi).2
          have hsqueeze : (∀ K, 2 ≤ K → lowerRepackLoss C nu < optimalRepackLoss C nu K) →
              Tendsto (canonicalRepackLoss C nu) atTop (𝓝 (lowerRepackLoss C nu)) →
              Tendsto (optimalRepackLoss C nu) atTop (𝓝 (lowerRepackLoss C nu)) := by
            intro hs hc
            apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
            · exact Filter.eventually_atTop.mpr ⟨2, fun K hK => (hs K hK).le⟩
            · exact Filter.eventually_atTop.mpr ⟨2, fun K hK => (hcanonicalBounds K hK).1⟩
          have htestGenerator : ∀ K
              (a : RepackState K C → KellyLossNetworks.Routing.Edge K → ℝ), IsRepackPolicy a →
              ∀ x g (F : ℕ → ℝ), (∑ y, repackGenerator nu a x y * (F (y.1 g).val - F (x.1 g).val)) =
                nu * a x g * (F ((x.1 g).val+1)-F (x.1 g).val) +
                ((x.1 g).val : ℝ) * (F ((x.1 g).val-1)-F (x.1 g).val) := by
            intro K a ha x g F
            let d : RepackState K C → ℝ := fun y => F (y.1 g).val - F (x.1 g).val
            let B : KellyLossNetworks.Routing.Edge K → ℝ := fun e =>
              ∑ y, (if RepackBirth x y e then nu * a x e else 0) * d y
            let D : KellyLossNetworks.Routing.Edge K → ℝ := fun e =>
              ∑ y, (if RepackDeath x y e then ((x.1 e).val : ℝ) else 0) * d y
            have hB : ∀ e, B e = if g = e then nu * a x e * (F ((x.1 g).val+1)-F (x.1 g).val) else 0 := by
              intro e
              by_cases hex : ∃ y, RepackBirth x y e
              · obtain ⟨z, hz⟩ := hex
                have hi : ∀ y, RepackBirth x y e ↔ y = z := by
                  intro y
                  exact ⟨fun h => hbirthUnique K x y z e h hz, fun h => h ▸ hz⟩
                calc
                  B e = nu * a x e * d z := by dsimp only [B]; simp_rw [hi]; simp
                  _ = _ := by
                    dsimp only [d]
                    have hh := hz g
                    by_cases hg : g = e
                    · simp only [if_pos hg] at hh ⊢
                      rw [hh]
                    · simp only [if_neg hg, Nat.add_zero] at hh ⊢
                      rw [hh]; ring
              · have hz : a x e = 0 := ha.2 x e hex
                simp [B, hz]
            have hD : ∀ e, D e = if g = e then ((x.1 e).val : ℝ) * (F ((x.1 g).val-1)-F (x.1 g).val) else 0 := by
              intro e
              by_cases hn : 0 < (x.1 e).val
              · obtain ⟨z, hz, hb⟩ := hdeathExists K x e hn
                have hi : ∀ y, RepackDeath x y e ↔ y = z := by
                  intro y
                  exact ⟨fun h => hdeathUnique K x y z e h hz, fun h => h ▸ hz⟩
                calc
                  D e = ((x.1 e).val : ℝ) * d z := by dsimp only [D]; simp_rw [hi]; simp
                  _ = _ := by
                    dsimp only [d]
                    have hh := hz.2 g
                    by_cases hg : g = e
                    · simp only [if_pos hg] at hh ⊢
                      rw [hh]
                    · simp only [if_neg hg, Nat.sub_zero] at hh ⊢
                      rw [hh]; ring
              · have hi : ∀ y, ¬ RepackDeath x y e := fun y h => hn h.1
                have hz : (x.1 e).val = 0 := Nat.eq_zero_of_not_pos hn
                simp [D, hi, hz]
            calc
              (∑ y, repackGenerator nu a x y * (F (y.1 g).val - F (x.1 g).val)) =
                  ∑ y, (∑ e : KellyLossNetworks.Routing.Edge K,
                    ((if RepackBirth x y e then nu * a x e else 0) +
                    (if RepackDeath x y e then ((x.1 e).val : ℝ) else 0))) * d y := by
                apply Finset.sum_congr rfl
                intro y hy
                by_cases hxy : x = y
                · subst y; simp [d]
                · simp only [repackGenerator, if_neg hxy]
                  rfl
              _ = ∑ e, (B e + D e) := by
                simp only [Finset.sum_mul, add_mul]
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl
                intro e he
                rw [Finset.sum_add_distrib]
              _ = _ := by
                simp_rw [hB, hD]
                rw [Finset.sum_add_distrib]
                simp
          have hcutBalance : ∀ K
              (a : RepackState K C → KellyLossNetworks.Routing.Edge K → ℝ)
              (pi : RepackState K C → ℝ), IsRepackPolicy a → RepackStationary nu a pi → ∀ e m,
              nu * (∑ x, if (x.1 e).val = m then pi x * a x e else 0) =
                ((m+1 : ℕ) : ℝ) * (∑ x, if (x.1 e).val = m+1 then pi x else 0) := by
            intro K a pi ha hpi e m
            let F : ℕ → ℝ := fun n => if m < n then 1 else 0
            have hB : ∀ n : ℕ, F (n+1)-F n = if n = m then 1 else 0 := by
              intro n
              dsimp only [F]
              split_ifs <;> norm_num <;> omega
            have hD : ∀ n : ℕ, (n : ℝ) * (F (n-1)-F n) =
                if n = m+1 then -((m+1 : ℕ) : ℝ) else 0 := by
              intro n
              by_cases he : n = m+1
              · subst n
                have h1 : ¬ m < m+1-1 := by omega
                have h2 : m < m+1 := by omega
                simp [F, h1, h2]
              · by_cases hn : m < n
                · have h1 : m < n-1 := by omega
                  simp [F, he, hn, h1]
                · have h1 : ¬ m < n-1 := by omega
                  simp [F, he, hn, h1]
            have ht := hstationaryTest K a pi hpi (fun x => F (x.1 e).val)
            simp_rw [htestGenerator K a ha, hB, hD] at ht
            have heq : (∑ x, pi x * (nu * a x e * (if (x.1 e).val = m then 1 else 0) +
                (if (x.1 e).val = m+1 then -((m+1 : ℕ) : ℝ) else 0))) =
                nu * (∑ x, if (x.1 e).val = m then pi x * a x e else 0) -
                ((m+1 : ℕ) : ℝ) * (∑ x, if (x.1 e).val = m+1 then pi x else 0) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl
              intro x hx
              split_ifs <;> ring
            rw [heq] at ht
            linarith
          have hcutInequality : ∀ K
              (a : RepackState K C → KellyLossNetworks.Routing.Edge K → ℝ)
              (pi : RepackState K C → ℝ), IsRepackPolicy a → RepackStationary nu a pi → ∀ e m,
              ((m+1 : ℕ) : ℝ) * (∑ x, if (x.1 e).val = m+1 then pi x else 0) ≤
                nu * (∑ x, if (x.1 e).val = m then pi x else 0) := by
            intro K a pi ha hpi e m
            rw [← hcutBalance K a pi ha hpi e m]
            apply mul_le_mul_of_nonneg_left _ hnu.le
            apply Finset.sum_le_sum
            intro x hx
            split_ifs
            · exact mul_le_of_le_one_right (hpi.1 x) (ha.1 x e).2
            · rfl
          have hpotentialBound : ∀ K
              (a : RepackState K C → KellyLossNetworks.Routing.Edge K → ℝ)
              (pi : RepackState K C → ℝ), IsRepackPolicy a → RepackStationary nu a pi →
              ∀ (z : ℕ → ℝ), (∀ n, 0 ≤ z n) → ∀ e,
              (∑ x, pi x * (((x.1 e).val : ℝ) * z ((x.1 e).val-1) - nu * z (x.1 e).val)) ≤ 0 := by
            intro K a pi ha hpi z hz e
            let F : ℕ → ℝ := fun n => ∑ k ∈ Finset.range n, z k
            have hF : ∀ n, F (n+1)-F n = z n := by
              intro n
              dsimp only [F]
              rw [Finset.sum_range_succ]
              ring
            have hFb : ∀ n : ℕ, (n : ℝ) * (F (n-1)-F n) = -((n : ℝ) * z (n-1)) := by
              intro n
              cases n with
              | zero => simp
              | succ n =>
                simp only [Nat.add_sub_cancel, Nat.succ_eq_add_one]
                have hh := hF n
                nlinarith
            have ht := hstationaryTest K a pi hpi (fun x => F (x.1 e).val)
            simp_rw [htestGenerator K a ha, hF, hFb] at ht
            calc
              (∑ x, pi x * (((x.1 e).val : ℝ) * z ((x.1 e).val-1) - nu * z (x.1 e).val)) ≤
                  ∑ x, pi x * -(nu * a x e * z (x.1 e).val - ((x.1 e).val : ℝ) * z ((x.1 e).val-1)) := by
                apply Finset.sum_le_sum
                intro x hx
                apply mul_le_mul_of_nonneg_left _ (hpi.1 x)
                have hh : nu * a x e * z (x.1 e).val ≤ nu * z (x.1 e).val :=
                  mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hnu.le (ha.1 x e).2) (hz _)
                linarith
              _ = -(∑ x, pi x * (nu * a x e * z (x.1 e).val + -(((x.1 e).val : ℝ) * z ((x.1 e).val-1)))) := by
                rw [← Finset.sum_neg_distrib]
                apply Finset.sum_congr rfl
                intro x hx; ring
              _ = 0 := by rw [ht]; ring
          have hdualBound : ∀ (lam beta : ℝ) (z : ℕ → ℝ), 0 < lam → (∀ n, 0 ≤ z n) →
              (∀ n : ℕ, (n : ℝ) ≤ lam * ((n : ℝ) + max ((n : ℝ)-C) 0) + beta +
                ((n : ℝ) * z (n-1)-nu*z n)) →
              beta + lam * C = nu * (1-lowerRepackLoss C nu) →
              ∀ K, 2 ≤ K → lowerRepackLoss C nu < optimalRepackLoss C nu K := by
            intro lam beta z hlam hz hcert heq K hK
            obtain ⟨a, pi, ha, hpi, heqopt⟩ := hattained K hK
            let R : RepackState K C → ℝ := fun x =>
              ∑ e, (((x.1 e).val : ℝ) + max (((x.1 e).val : ℝ)-C) 0)
            let Z : RepackState K C → ℝ := fun x =>
              ∑ e, (((x.1 e).val : ℝ) * z ((x.1 e).val-1)-nu*z (x.1 e).val)
            have hcertX : ∀ x : RepackState K C, (∑ e, ((x.1 e).val : ℝ)) ≤
                lam * R x + beta * Fintype.card (KellyLossNetworks.Routing.Edge K) + Z x := by
              intro x
              calc
                (∑ e, ((x.1 e).val : ℝ)) ≤ ∑ e, (lam * (((x.1 e).val : ℝ) + max (((x.1 e).val : ℝ)-C) 0) +
                    beta + (((x.1 e).val : ℝ) * z ((x.1 e).val-1)-nu*z (x.1 e).val)) :=
                  Finset.sum_le_sum (fun e _ => hcert _)
                _ = _ := by
                  dsimp only [R, Z]
                  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                  ring
            have hZ : (∑ x, pi x * Z x) ≤ 0 := by
              dsimp only [Z]
              simp only [Finset.mul_sum]
              rw [Finset.sum_comm]
              exact Finset.sum_nonpos (fun e _ => hpotentialBound K a pi ha hpi z hz e)
            have hN : (∑ x, pi x * ∑ e, ((x.1 e).val : ℝ)) ≤
                lam * (∑ x, pi x * R x) + beta * Fintype.card (KellyLossNetworks.Routing.Edge K) := by
              have hh : (∑ x, pi x * ∑ e, ((x.1 e).val : ℝ)) ≤
                  lam * (∑ x, pi x * R x) + beta * Fintype.card (KellyLossNetworks.Routing.Edge K) + ∑ x, pi x * Z x := by
                calc
                  (∑ x, pi x * ∑ e, ((x.1 e).val : ℝ)) ≤
                      ∑ x, pi x * (lam * R x + beta * Fintype.card (KellyLossNetworks.Routing.Edge K) + Z x) :=
                    Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hcertX x) (hpi.1 x))
                  _ = _ := by
                    simp only [mul_add, Finset.sum_add_distrib]
                    have h1 : (∑ x, pi x * (lam * R x)) = lam * (∑ x, pi x * R x) := by
                      rw [Finset.mul_sum]
                      apply Finset.sum_congr rfl
                      intro x hx; ring
                    rw [h1, ← Finset.sum_mul, hpi.2.1, one_mul]
              linarith
            have hE : 0 < (Fintype.card (KellyLossNetworks.Routing.Edge K) : ℝ) := by exact_mod_cast hcard K hK
            have hstrict : (∑ x, pi x * ∑ e, ((x.1 e).val : ℝ)) <
                (1-lowerRepackLoss C nu) * (nu * Fintype.card (KellyLossNetworks.Routing.Edge K)) := by
              calc
                (∑ x, pi x * ∑ e, ((x.1 e).val : ℝ)) ≤
                    lam * (∑ x, pi x * R x) + beta * Fintype.card (KellyLossNetworks.Routing.Edge K) := hN
                _ < lam * ((C : ℝ) * Fintype.card (KellyLossNetworks.Routing.Edge K)) +
                    beta * Fintype.card (KellyLossNetworks.Routing.Edge K) :=
                  by
                    have hh := mul_lt_mul_of_pos_left (hresourceStrict K hK a pi ha hpi) hlam
                    change lam * (∑ x, pi x * R x) < lam * ((C : ℝ) * Fintype.card (KellyLossNetworks.Routing.Edge K)) at hh
                    linarith
                _ = _ := by
                  calc
                    _ = (beta + lam * C) * Fintype.card (KellyLossNetworks.Routing.Edge K) := by ring
                    _ = _ := by rw [heq]; ring
            have hratio := (div_lt_iff₀ (mul_pos hnu hE)).mpr hstrict
            rw [heqopt, hlossIdentity K hK a pi ha hpi]
            linarith
          have hbaseThreshold : thresholdSpare C 0 nu 0 > 2 * thresholdExcess C 0 nu 0 := by
            have hg : thresholdExcess C 0 nu 0 = 0 := by
              unfold thresholdExcess
              apply Finset.sum_eq_zero
              intro n hn
              by_cases h : n ≤ C
              · have hh : (n : ℝ)-C ≤ 0 := by
                  have hnC : (n : ℝ) ≤ C := by exact_mod_cast h
                  linarith
                rw [max_eq_right hh, mul_zero]
              · have hw : thresholdWeight C 0 nu 0 n = 0 := by simp [thresholdWeight, h]
                simp [thresholdProb, hw]
            rw [hg, mul_zero]
            unfold thresholdSpare
            apply Finset.sum_pos'
            · intro n hn
              exact mul_nonneg ((hprob 0 0 (by norm_num)).1 n) (le_max_right _ _)
            · refine ⟨0, by simp, ?_⟩
              have hp : 0 < thresholdProb C 0 nu 0 0 := by
                unfold thresholdProb
                apply div_pos
                · simp [thresholdWeight]
                · exact hnormalizer 0 0 (by norm_num)
              have hCr : 0 < (C : ℝ) := by exact_mod_cast (show 0 < C by omega)
              simpa using mul_pos hp hCr
          have hheightBound : thresholdHeight C nu ≠ ⊤ → ∀ s alpha,
              0 ≤ alpha ∧ alpha < 1 ∧ thresholdSpare C s nu alpha > 2 * thresholdExcess C s nu alpha →
              (s : ℝ)+alpha ≤ (thresholdHeight C nu).toReal := by
            intro ht s alpha ha
            apply (ENNReal.ofReal_le_iff_le_toReal ht).mp
            unfold thresholdHeight
            exact le_iSup_of_le s (le_iSup_of_le alpha (le_iSup_of_le ha le_rfl))
          have hheightLUB : thresholdHeight C nu ≠ ⊤ →
              IsLUB {x : ℝ | ∃ s : ℕ, ∃ alpha : ℝ,
                0 ≤ alpha ∧ alpha < 1 ∧ thresholdSpare C s nu alpha > 2 * thresholdExcess C s nu alpha ∧
                x = (s : ℝ)+alpha} (thresholdHeight C nu).toReal := by
            intro ht
            constructor
            · rintro x ⟨s, alpha, ha, hA, hc, rfl⟩
              exact hheightBound ht s alpha ⟨ha, hA, hc⟩
            · intro u hu
              have hu0 : 0 ≤ u := hu ⟨0, 0, le_rfl, by norm_num, hbaseThreshold, by simp⟩
              apply ENNReal.toReal_le_of_le_ofReal hu0
              unfold thresholdHeight
              apply iSup_le
              intro s
              apply iSup_le
              intro alpha
              apply iSup_le
              intro ha
              apply ENNReal.ofReal_le_ofReal
              exact hu ⟨s, alpha, ha.1, ha.2.1, ha.2.2, rfl⟩
          have hweightContinuous : ∀ s n, Continuous (fun alpha : ℝ => thresholdWeight C s nu alpha n) := by
            intro s n
            unfold thresholdWeight
            by_cases h : n ≤ C+s
            · simp only [if_pos h]
              fun_prop
            · simp only [if_neg h]
              by_cases he : n = C+s+1
              · simp only [if_pos he]
                fun_prop
              · simp only [if_neg he]
                fun_prop
          have hslackContinuous : ∀ s alpha, 0 ≤ alpha →
              ContinuousAt (fun a : ℝ => thresholdSpare C s nu a - 2 * thresholdExcess C s nu a) alpha := by
            intro s alpha ha
            have hZ : Continuous (fun a : ℝ => ∑ n ∈ Finset.range (C+s+2), thresholdWeight C s nu a n) := by
              exact continuous_finsetSum _ (fun n _ => hweightContinuous s n)
            have hP : ∀ n, ContinuousAt (fun a : ℝ => thresholdProb C s nu a n) alpha := by
              intro n
              exact (hweightContinuous s n).continuousAt.div hZ.continuousAt (hnormalizer s alpha ha).ne'
            unfold thresholdSpare thresholdExcess
            fun_prop
          have hslackNonpos : thresholdHeight C nu ≠ ⊤ →
              thresholdSpare C (thresholdS C nu) nu (thresholdAlpha C nu) ≤
                2 * thresholdExcess C (thresholdS C nu) nu (thresholdAlpha C nu) := by
            intro ht
            by_contra hn
            have hp : 0 < thresholdSpare C (thresholdS C nu) nu (thresholdAlpha C nu) -
                2 * thresholdExcess C (thresholdS C nu) nu (thresholdAlpha C nu) := by linarith
            have he : ∀ᶠ a in 𝓝 (thresholdAlpha C nu),
                0 < thresholdSpare C (thresholdS C nu) nu a - 2 * thresholdExcess C (thresholdS C nu) nu a ∧ a < 1 :=
              ((continuousAt_const.eventually_lt (hslackContinuous _ _ halpha.1) hp)).and
                (eventually_lt_nhds halpha.2)
            obtain ⟨a, ha, hpos, ha1⟩ := ((frequently_gt_nhds (thresholdAlpha C nu)).and_eventually he).exists
            have habound := hheightBound ht (thresholdS C nu) a
              ⟨halpha.1.trans ha.le, ha1, by linarith⟩
            have hh : (thresholdHeight C nu).toReal = (thresholdS C nu : ℝ) + thresholdAlpha C nu := by
              unfold thresholdAlpha; ring
            linarith
          have hslackNonnegInterior : thresholdHeight C nu ≠ ⊤ → 0 < thresholdAlpha C nu →
              2 * thresholdExcess C (thresholdS C nu) nu (thresholdAlpha C nu) ≤
                thresholdSpare C (thresholdS C nu) nu (thresholdAlpha C nu) := by
            intro ht hapos
            by_contra hn
            let s := thresholdS C nu
            let alpha := thresholdAlpha C nu
            let H := (thresholdHeight C nu).toReal
            have hh : H = (s : ℝ) + alpha := by dsimp [H, s, alpha]; unfold thresholdAlpha; ring
            have hneg : thresholdSpare C s nu alpha - 2 * thresholdExcess C s nu alpha < 0 := by
              dsimp only [s, alpha]
              linarith
            have hev : ∀ᶠ a in 𝓝 alpha,
                thresholdSpare C s nu a - 2 * thresholdExcess C s nu a < 0 :=
              (hslackContinuous s alpha halpha.1).eventually_lt continuousAt_const hneg
            obtain ⟨delta, hd, hdelta⟩ := Metric.eventually_nhds_iff.mp hev
            let eps : ℝ := min (alpha/2) (delta/2)
            have heps : 0 < eps := lt_min (by dsimp [alpha]; linarith) (by linarith)
            have hepsa : eps < alpha := lt_of_le_of_lt (min_le_left _ _) (by dsimp [alpha]; linarith)
            have hepsd : eps < delta := lt_of_le_of_lt (min_le_right _ _) (by linarith)
            have hbound : ∀ x : ℝ, (∃ t : ℕ, ∃ a : ℝ, 0 ≤ a ∧ a < 1 ∧
                thresholdSpare C t nu a > 2 * thresholdExcess C t nu a ∧ x = (t : ℝ)+a) → x ≤ H-eps := by
              rintro x ⟨t, a, ha0, ha1, hgood, rfl⟩
              by_contra hx
              have hx' : H-eps < (t : ℝ)+a := lt_of_not_ge hx
              have hupper : (t : ℝ)+a ≤ H := hheightBound ht t a ⟨ha0, ha1, hgood⟩
              have hts : t = s := by
                have htlt : (t : ℝ) < ((s+1 : ℕ) : ℝ) := by
                  push_cast
                  dsimp only [alpha] at hh
                  have := halpha.2
                  linarith
                have hst : (s : ℝ) < ((t+1 : ℕ) : ℝ) := by push_cast; linarith
                have htlt' : t < s+1 := by exact_mod_cast htlt
                have hst' : s < t+1 := by exact_mod_cast hst
                omega
              subst t
              have hdist : dist a alpha < delta := by
                rw [Real.dist_eq]
                apply abs_lt.mpr
                constructor <;> linarith
              have hbad := hdelta hdist
              linarith
            have hleast : H ≤ H-eps := (hheightLUB ht).2 hbound
            linarith
          have hshiftSlack : ∀ s, thresholdSpare C (s+1) nu 0 - 2 * thresholdExcess C (s+1) nu 0 =
              thresholdSpare C s nu 1 - 2 * thresholdExcess C s nu 1 := by
            intro s
            have hw : ∀ n, thresholdWeight C (s+1) nu 0 n = thresholdWeight C s nu 1 n := by
              intro n
              unfold thresholdWeight
              by_cases h : n ≤ C+s
              · have h' : n ≤ C+(s+1) := by omega
                simp [h, h']
              · by_cases he : n = C+s+1
                · have h' : n ≤ C+(s+1) := by omega
                  simp [h, h', he]
                · have h' : ¬ n ≤ C+(s+1) := by omega
                  simp [h, h', he]
            have hz : thresholdWeight C s nu 1 (C+s+2) = 0 := by simp [thresholdWeight]
            have hZ : (∑ n ∈ Finset.range (C+(s+1)+2), thresholdWeight C (s+1) nu 0 n) =
                ∑ n ∈ Finset.range (C+s+2), thresholdWeight C s nu 1 n := by
              simp_rw [hw]
              rw [show C+(s+1)+2 = (C+s+2)+1 by omega, Finset.sum_range_succ, hz, add_zero]
            have hp : ∀ n, thresholdProb C (s+1) nu 0 n = thresholdProb C s nu 1 n := by
              intro n
              unfold thresholdProb
              rw [hw, hZ]
            have hprobzero : thresholdProb C s nu 1 (C+s+2) = 0 := by simp [thresholdProb, hz]
            unfold thresholdSpare thresholdExcess
            simp_rw [hp]
            rw [show C+(s+1)+2 = (C+s+2)+1 by omega]
            simp only [Finset.sum_range_succ, hprobzero, zero_mul, add_zero]
          have hslackNonnegBoundary : thresholdHeight C nu ≠ ⊤ → thresholdAlpha C nu = 0 →
              2 * thresholdExcess C (thresholdS C nu) nu (thresholdAlpha C nu) ≤
                thresholdSpare C (thresholdS C nu) nu (thresholdAlpha C nu) := by
            intro ht ha0
            by_contra hn
            have hnp := hslackNonpos ht
            rw [ha0] at hn hnp
            have hs : 0 < thresholdS C nu := by
              by_contra h
              have hs0 : thresholdS C nu = 0 := Nat.eq_zero_of_not_pos h
              rw [hs0] at hnp
              linarith [hbaseThreshold]
            obtain ⟨s, hsEq⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
            have hh : (thresholdHeight C nu).toReal = ((s+1 : ℕ) : ℝ) := by
              have hsplit : (thresholdHeight C nu).toReal = (thresholdS C nu : ℝ) + thresholdAlpha C nu := by
                unfold thresholdAlpha; ring
              rw [ha0, hsEq] at hsplit
              simpa only [Nat.succ_eq_add_one, add_zero] using hsplit
            have hneg : thresholdSpare C s nu 1 - 2 * thresholdExcess C s nu 1 < 0 := by
              rw [hsEq] at hn
              have hshift := hshiftSlack s
              simp only [Nat.succ_eq_add_one] at hn
              linarith
            have hev : ∀ᶠ a in 𝓝 (1 : ℝ), thresholdSpare C s nu a - 2 * thresholdExcess C s nu a < 0 :=
              (hslackContinuous s 1 (by norm_num)).eventually_lt continuousAt_const hneg
            obtain ⟨delta, hd, hdelta⟩ := Metric.eventually_nhds_iff.mp hev
            let eps : ℝ := min (1/2) (delta/2)
            have heps : 0 < eps := lt_min (by norm_num) (by linarith)
            have heps1 : eps < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
            have hepsd : eps < delta := lt_of_le_of_lt (min_le_right _ _) (by linarith)
            have hbound : ∀ x : ℝ, (∃ t : ℕ, ∃ a : ℝ, 0 ≤ a ∧ a < 1 ∧
                thresholdSpare C t nu a > 2 * thresholdExcess C t nu a ∧ x = (t : ℝ)+a) →
                x ≤ ((s+1 : ℕ) : ℝ)-eps := by
              rintro x ⟨t, a, ha, hA, hgood, rfl⟩
              by_contra hx
              have hx' : ((s+1 : ℕ) : ℝ)-eps < (t : ℝ)+a := lt_of_not_ge hx
              have hupper : (t : ℝ)+a ≤ ((s+1 : ℕ) : ℝ) := by
                rw [← hh]
                exact hheightBound ht t a ⟨ha, hA, hgood⟩
              have htbound : t ≤ s+1 := by
                have hr : (t : ℝ) ≤ ((s+1 : ℕ) : ℝ) := by linarith
                exact_mod_cast hr
              have htne : t ≠ s+1 := by
                intro he
                subst t
                have ha' : a = 0 := by linarith
                rw [ha'] at hgood
                linarith [hneg, hshiftSlack s]
              have htlt : t ≤ s := by omega
              have hst : s ≤ t := by
                have hr : (s : ℝ) < ((t+1 : ℕ) : ℝ) := by push_cast at hx' ⊢; linarith
                have hn : s < t+1 := by exact_mod_cast hr
                omega
              have he : t = s := Nat.le_antisymm htlt hst
              subst t
              have hdist : dist a (1 : ℝ) < delta := by
                rw [Real.dist_eq]
                apply abs_lt.mpr
                push_cast at hx' hupper
                constructor <;> linarith
              have hbad := hdelta hdist
              linarith
            have hleast := (hheightLUB ht).2 hbound
            rw [hh] at hleast
            linarith
          have hcritical : thresholdHeight C nu ≠ ⊤ →
              thresholdSpare C (thresholdS C nu) nu (thresholdAlpha C nu) =
                2 * thresholdExcess C (thresholdS C nu) nu (thresholdAlpha C nu) := by
            intro ht
            apply le_antisymm (hslackNonpos ht)
            by_cases ha : thresholdAlpha C nu = 0
            · exact hslackNonnegBoundary ht ha
            · exact hslackNonnegInterior ht (lt_of_le_of_ne halpha.1 (Ne.symm ha))
          have hcriticalResource : thresholdHeight C nu ≠ ⊤ →
              (∑ n ∈ Finset.range (C+thresholdS C nu+2),
                thresholdProb C (thresholdS C nu) nu (thresholdAlpha C nu) n *
                  ((n : ℝ)+max ((n : ℝ)-C) 0)) = C := by
            intro ht
            have hh := hcritical ht
            have hp := hparts (thresholdS C nu) (thresholdAlpha C nu) halpha.1
            have hdist : (∑ n ∈ Finset.range (C+thresholdS C nu+2),
                thresholdProb C (thresholdS C nu) nu (thresholdAlpha C nu) n *
                  ((n : ℝ)+max ((n : ℝ)-C) 0)) =
                (∑ n ∈ Finset.range (C+thresholdS C nu+2),
                  thresholdProb C (thresholdS C nu) nu (thresholdAlpha C nu) n * n) +
                  thresholdExcess C (thresholdS C nu) nu (thresholdAlpha C nu) := by
              simp only [mul_add, Finset.sum_add_distrib, thresholdExcess]
            rw [hdist]
            linarith
          have hpotentialConstruction : ∀ (t : ℕ) (lam beta : ℝ), C ≤ t → (1 : ℝ) ≤ 2*lam →
              beta + lam * (2*((t+1 : ℕ) : ℝ)-C) = ((t+1 : ℕ) : ℝ) →
              (∀ n, n ≤ t → 0 ≤ ∑ k ∈ Finset.range (n+1), (nu^k / (Nat.factorial k : ℝ)) *
                (lam * ((k : ℝ)+max ((k : ℝ)-C) 0)+beta-(k : ℝ))) →
              (∑ k ∈ Finset.range (t+1), (nu^k / (Nat.factorial k : ℝ)) *
                (lam * ((k : ℝ)+max ((k : ℝ)-C) 0)+beta-(k : ℝ))) = 0 →
              ∃ z : ℕ → ℝ, (∀ n, 0 ≤ z n) ∧ ∀ n : ℕ,
                (n : ℝ) ≤ lam * ((n : ℝ)+max ((n : ℝ)-C) 0)+beta+((n : ℝ)*z (n-1)-nu*z n) := by
            intro t lam beta hCt hlam hbeta hprefix htotal
            let q : ℕ → ℝ := fun n => nu^n / (Nat.factorial n : ℝ)
            let A : ℕ → ℝ := fun n => lam * ((n : ℝ)+max ((n : ℝ)-C) 0)+beta-(n : ℝ)
            let P : ℕ → ℝ := fun n => ∑ k ∈ Finset.range (n+1), q k * A k
            let z : ℕ → ℝ := fun n => if n ≤ t then P n / (nu * q n) else 0
            have hq : ∀ n, 0 < q n := by intro n; dsimp only [q]; positivity
            have hpt : P t = 0 := htotal
            have hzt : z t = 0 := by simp [z, hpt]
            have hz : ∀ n, 0 ≤ z n := by
              intro n
              by_cases hn : n ≤ t
              · simp only [z, if_pos hn]
                exact div_nonneg (hprefix n hn) (mul_pos hnu (hq n)).le
              · simp [z, hn]
            refine ⟨z, hz, ?_⟩
            intro n
            by_cases hn : n ≤ t
            · have hrec : nu * z n - (n : ℝ) * z (n-1) = A n := by
                cases n with
                | zero =>
                  simp only [z, if_pos hn, Nat.cast_zero, zero_mul, sub_zero]
                  have hp : P 0 = q 0 * A 0 := by simp [P]
                  rw [hp]
                  field_simp
                  <;> ring
                | succ n =>
                  have hn' : n ≤ t := by omega
                  have hp : P (n+1) = P n + q (n+1) * A (n+1) := by
                    dsimp only [P]
                    rw [Finset.sum_range_succ]
                  have hratio : (((n+1 : ℕ) : ℝ) / (nu*q n)) = 1 / q (n+1) := by
                    apply (div_eq_div_iff (mul_pos hnu (hq n)).ne' (hq (n+1)).ne').mpr
                    simpa only [one_mul, q] using hpoissonRec n
                  change nu * z (n+1) - ((n+1 : ℕ) : ℝ) * z n = A (n+1)
                  simp only [z, if_pos hn, if_pos hn']
                  have hleft : nu * (P (n+1) / (nu*q (n+1))) = P (n+1) / q (n+1) := by field_simp
                  have hright : ((n+1 : ℕ) : ℝ) * (P n / (nu*q n)) = P n / q (n+1) := by
                    calc
                      _ = P n * (((n+1 : ℕ) : ℝ) / (nu*q n)) := by ring
                      _ = _ := by rw [hratio]; ring
                  rw [hleft, hright, hp]
                  field_simp [(hq (n+1)).ne']
                  <;> ring
              dsimp only [A] at hrec
              linarith
            · have hz0 : z n = 0 := by simp [z, hn]
              have hzprev : z (n-1) = 0 := by
                by_cases he : n = t+1
                · rw [he, Nat.add_sub_cancel]
                  exact hzt
                · have hn' : ¬ n-1 ≤ t := by omega
                  simp [z, hn']
              rw [hz0, hzprev, mul_zero, mul_zero, sub_zero, add_zero]
              have hlarge : (C : ℝ) ≤ n := by exact_mod_cast (show C ≤ n by omega)
              have hnlarge : ((t+1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show t+1 ≤ n by omega)
              rw [max_eq_left (by linarith)]
              nlinarith
          have hprefixSign : ∀ (t : ℕ) (lam beta : ℝ), C ≤ t → lam ≤ 1 → (1 : ℝ) < 2*lam →
              beta + lam * (2*((t+1 : ℕ) : ℝ)-C) = ((t+1 : ℕ) : ℝ) →
              (∑ k ∈ Finset.range (t+1), (nu^k / (Nat.factorial k : ℝ)) *
                (lam * ((k : ℝ)+max ((k : ℝ)-C) 0)+beta-(k : ℝ))) = 0 →
              ∀ n, n ≤ t → 0 ≤ ∑ k ∈ Finset.range (n+1), (nu^k / (Nat.factorial k : ℝ)) *
                (lam * ((k : ℝ)+max ((k : ℝ)-C) 0)+beta-(k : ℝ)) := by
            intro t lam beta hCt hlam hhalf hb htotal n hn
            let A : ℕ → ℝ := fun k => lam * ((k : ℝ)+max ((k : ℝ)-C) 0)+beta-(k : ℝ)
            let q : ℕ → ℝ := fun k => nu^k / (Nat.factorial k : ℝ)
            have hq : ∀ k, 0 ≤ q k := by intro k; dsimp only [q]; positivity
            have htail : ∀ k, C ≤ k → k ≤ t → A k < 0 := by
              intro k hCk hkt
              have hCkr : (C : ℝ) ≤ k := by exact_mod_cast hCk
              have hktr : (k : ℝ) < ((t+1 : ℕ) : ℝ) := by exact_mod_cast (show k < t+1 by omega)
              dsimp only [A]
              rw [max_eq_left (by linarith)]
              nlinarith
            have hmono : ∀ i j : ℕ, i ≤ j → j ≤ C → A j ≤ A i := by
              intro i j hij hjC
              have hijr : (i : ℝ) ≤ j := by exact_mod_cast hij
              have hjCr : (j : ℝ) ≤ C := by exact_mod_cast hjC
              dsimp only [A]
              rw [max_eq_right (by linarith), max_eq_right (by linarith)]
              nlinarith
            change 0 ≤ ∑ k ∈ Finset.range (n+1), q k * A k
            by_cases hAn : 0 ≤ A n
            · have hnC : n < C := by
                by_contra h
                have hh := htail n (by omega) hn
                linarith
              apply Finset.sum_nonneg
              intro k hk
              have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
              exact mul_nonneg (hq k) (hAn.trans (hmono k n hkn hnC.le))
            · have hnonpos : ∀ k, n < k → k ≤ t → q k * A k ≤ 0 := by
                intro k hnk hkt
                apply mul_nonpos_of_nonneg_of_nonpos (hq k)
                by_cases hCk : C ≤ k
                · exact (htail k hCk hkt).le
                · have hh := hmono n k hnk.le (by omega)
                  linarith
              have hsum : (∑ k ∈ Finset.range (n+1), q k * A k) +
                  (∑ k ∈ Finset.range (t-n), q (n+1+k) * A (n+1+k)) = 0 := by
                have hh := htotal
                change (∑ k ∈ Finset.range (t+1), q k * A k) = 0 at hh
                rw [show t+1 = (n+1)+(t-n) by omega, Finset.sum_range_add] at hh
                exact hh
              have hneg : (∑ k ∈ Finset.range (t-n), q (n+1+k) * A (n+1+k)) ≤ 0 := by
                apply Finset.sum_nonpos
                intro k hk
                exact hnonpos _ (by omega) (by have := Finset.mem_range.mp hk; omega)
              linarith
          have hscalarCoefficients : ∀ t : ℕ, C ≤ t → ∃ lam beta : ℝ,
              0 < lam ∧ lam ≤ 1 ∧ 1 < 2*lam ∧
              beta + lam * (2*((t+1 : ℕ) : ℝ)-C) = ((t+1 : ℕ) : ℝ) ∧
              (∑ k ∈ Finset.range (t+1), (nu^k / (Nat.factorial k : ℝ)) *
                (lam * ((k : ℝ)+max ((k : ℝ)-C) 0)+beta-(k : ℝ))) = 0 := by
            intro t hCt
            let T : ℝ := ((t+1 : ℕ) : ℝ)
            let r : ℕ → ℝ := fun k => (k : ℝ)+max ((k : ℝ)-C) 0
            let q : ℕ → ℝ := fun k => nu^k / (Nat.factorial k : ℝ)
            let D : ℝ := ∑ k ∈ Finset.range (t+1), q k * (T-k)
            let B : ℝ := ∑ k ∈ Finset.range (t+1), q k * (r (t+1)-r k)
            have hq : ∀ k, 0 < q k := by intro k; dsimp only [q]; positivity
            have hTC : (C : ℝ) < T := by dsimp only [T]; exact_mod_cast (show C < t+1 by omega)
            have hrT : r (t+1) = 2*T-C := by
              dsimp only [r, T]
              rw [max_eq_left (by have hh := hTC; dsimp only [T] at hh; linarith)]
              ring
            have hinc : ∀ k, k ≤ t → T-k ≤ r (t+1)-r k ∧ r (t+1)-r k ≤ 2*(T-k) := by
              intro k hk
              have hkT : (k : ℝ) < T := by dsimp only [T]; exact_mod_cast (show k < t+1 by omega)
              rw [hrT]
              dsimp only [r]
              by_cases h : (k : ℝ) ≤ C
              · rw [max_eq_right (by linarith)]
                constructor <;> linarith
              · rw [max_eq_left (by linarith)]
                constructor <;> linarith
            have hDp : 0 < D := by
              apply Finset.sum_pos
              · intro k hk
                apply mul_pos (hq k)
                have hk' := Finset.mem_range.mp hk
                have hkT : (k : ℝ) < T := by dsimp only [T]; exact_mod_cast hk'
                linarith
              · exact ⟨0, by simp⟩
            have hDB : D ≤ B := Finset.sum_le_sum (fun k hk =>
              mul_le_mul_of_nonneg_left (hinc k (by have := Finset.mem_range.mp hk; omega)).1 (hq k).le)
            have hBp : 0 < B := hDp.trans_le hDB
            have hBlt : B < 2*D := by
              change (∑ k ∈ Finset.range (t+1), q k * (r (t+1)-r k)) < 2 * (∑ k ∈ Finset.range (t+1), q k * (T-k))
              rw [Finset.mul_sum]
              apply Finset.sum_lt_sum
              · intro k hk
                have hh := mul_le_mul_of_nonneg_left (hinc k (by have := Finset.mem_range.mp hk; omega)).2 (hq k).le
                nlinarith
              · refine ⟨0, by simp, ?_⟩
                have hCr : 0 < (C : ℝ) := by exact_mod_cast (show 0 < C by omega)
                rw [hrT]
                have hr0 : r 0 = 0 := by simp [r]
                rw [hr0]
                have hq0 : q 0 = 1 := by simp [q]
                rw [hq0]
                norm_num
                linarith
            let lam : ℝ := D/B
            let beta : ℝ := T-lam*r (t+1)
            have hlp : 0 < lam := div_pos hDp hBp
            have hl1 : lam ≤ 1 := (div_le_one hBp).mpr hDB
            have hlB : lam * B = D := div_mul_cancel₀ _ hBp.ne'
            have hlhalf : 1 < 2*lam := by nlinarith
            have hbeta : beta + lam * (2*((t+1 : ℕ) : ℝ)-C) = ((t+1 : ℕ) : ℝ) := by
              dsimp only [beta, T]
              rw [hrT]
              ring
            refine ⟨lam, beta, hlp, hl1, hlhalf, hbeta, ?_⟩
            change (∑ k ∈ Finset.range (t+1), q k * (lam*r k+beta-(k : ℝ))) = 0
            calc
              (∑ k ∈ Finset.range (t+1), q k * (lam*r k+beta-(k : ℝ))) = D-lam*B := by
                dsimp only [D, B]
                rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
                apply Finset.sum_congr rfl
                intro k hk
                dsimp only [beta]
                ring
              _ = 0 := by rw [hlB]; ring
          have hstrict : ∀ K : ℕ, 2 ≤ K → lowerRepackLoss C nu < optimalRepackLoss C nu K := by
            by_cases ht : thresholdHeight C nu = ⊤
            · exact hstrictInfinite ht
            · let s := thresholdS C nu
              let alpha := thresholdAlpha C nu
              let t := C+s
              obtain ⟨lam, beta, hlp, hl1, hlhalf, hbeta, htotal⟩ := hscalarCoefficients t (by dsimp [t]; omega)
              have hpre := hprefixSign t lam beta (by dsimp [t]; omega) hl1 hlhalf hbeta htotal
              obtain ⟨z, hz, hcert⟩ := hpotentialConstruction t lam beta (by dsimp [t]; omega) hlhalf.le hbeta hpre htotal
              have hAzero : lam * (((t+1 : ℕ) : ℝ)+max (((t+1 : ℕ) : ℝ)-C) 0)+beta-((t+1 : ℕ) : ℝ) = 0 := by
                have hlarge : (C : ℝ) ≤ ((t+1 : ℕ) : ℝ) := by exact_mod_cast (show C ≤ t+1 by dsimp [t]; omega)
                rw [max_eq_left (by linarith)]
                linarith
              have hweightzero : (∑ n ∈ Finset.range (C+s+2), thresholdWeight C s nu alpha n *
                  (lam * ((n : ℝ)+max ((n : ℝ)-C) 0)+beta-(n : ℝ))) = 0 := by
                rw [show C+s+2 = (t+1)+1 by rfl, Finset.sum_range_succ]
                have hfirst : (∑ n ∈ Finset.range (t+1), thresholdWeight C s nu alpha n *
                    (lam * ((n : ℝ)+max ((n : ℝ)-C) 0)+beta-(n : ℝ))) = 0 := by
                  convert htotal using 1
                  apply Finset.sum_congr rfl
                  intro n hn
                  have hn' : n ≤ C+s := by have := Finset.mem_range.mp hn; dsimp [t] at this; omega
                  simp [thresholdWeight, hn']
                rw [hfirst, hAzero, mul_zero, add_zero]
              have hprobzero : (∑ n ∈ Finset.range (C+s+2), thresholdProb C s nu alpha n *
                  (lam * ((n : ℝ)+max ((n : ℝ)-C) 0)+beta-(n : ℝ))) = 0 := by
                simp only [thresholdProb, ← mul_div_right_comm, ← Finset.sum_div]
                rw [hweightzero, zero_div]
              have hmean : beta + lam*C = ∑ n ∈ Finset.range (C+s+2), thresholdProb C s nu alpha n * n := by
                have hresource := hcriticalResource ht
                have hmass := (hprob s alpha halpha.1).2
                have hdist : (∑ n ∈ Finset.range (C+s+2), thresholdProb C s nu alpha n *
                    (lam * ((n : ℝ)+max ((n : ℝ)-C) 0)+beta-(n : ℝ))) =
                    lam * (∑ n ∈ Finset.range (C+s+2), thresholdProb C s nu alpha n * ((n : ℝ)+max ((n : ℝ)-C) 0)) +
                    beta * (∑ n ∈ Finset.range (C+s+2), thresholdProb C s nu alpha n) -
                    (∑ n ∈ Finset.range (C+s+2), thresholdProb C s nu alpha n * n) := by
                  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
                  apply Finset.sum_congr rfl
                  intro n hn; ring
                rw [hdist, hmass, mul_one] at hprobzero
                change (∑ n ∈ Finset.range (C+s+2), thresholdProb C s nu alpha n * ((n : ℝ)+max ((n : ℝ)-C) 0)) = C at hresource
                rw [hresource] at hprobzero
                linarith
              apply hdualBound lam beta z hlp hz hcert
              rw [hmean]
              unfold lowerRepackLoss
              rw [if_neg ht]
              unfold thresholdLoss
              change _ = nu * (1-(1-(∑ n ∈ Finset.range (C+s+2), thresholdProb C s nu alpha n * n)/nu))
              field_simp
              <;> ring
          have hcanonicalWeightNonneg : ∀ n, 0 ≤ canonicalWeight n := by
            intro n
            dsimp only [canonicalWeight]
            split_ifs
            · positivity
            · exact hweight _ _ halpha.1 n
          have hcanonicalNetworkWeightNonneg : ∀ K x, 0 ≤ canonicalNetworkWeight K x := by
            intro K x
            dsimp only [canonicalNetworkWeight]
            split_ifs
            · exact Finset.prod_nonneg (fun e _ => hcanonicalWeightNonneg _)
            · rfl
          have hcanonicalPartitionPos : ∀ K, 0 < ∑ x, canonicalNetworkWeight K x := by
            intro K
            have hmass := (hcanonicalProductStationary K).2.1
            rw [← Finset.sum_div] at hmass
            have hne : (∑ x, canonicalNetworkWeight K x) ≠ 0 := by
              intro hz
              simp [hz] at hmass
            exact lt_of_le_of_ne (Finset.sum_nonneg (fun x _ => hcanonicalNetworkWeightNonneg K x))
              (Ne.symm hne)
          have hcanonicalProductUpper : ∀ K, 2 ≤ K → canonicalRepackLoss C nu K ≤
              1 - ((∑ x, canonicalNetworkWeight K x *
                ((∑ e, (x.1 e).val : ℕ) : ℝ)) / (∑ x, canonicalNetworkWeight K x)) /
                  (nu * Fintype.card (KellyLossNetworks.Routing.Edge K)) := by
            intro K hK
            let pi : RepackState K C → ℝ := fun x =>
              canonicalNetworkWeight K x / ∑ y, canonicalNetworkWeight K y
            have hpi : RepackStationary nu (canonicalRepackPolicy K C nu) pi :=
              hcanonicalProductStationary K
            have hb : BddBelow {l | ∃ rho, RepackStationary nu (canonicalRepackPolicy K C nu) rho ∧
                l = repackLoss (canonicalRepackPolicy K C nu) rho} := by
              refine ⟨0, ?_⟩
              rintro l ⟨rho, hrho, rfl⟩
              exact (hlossBounds K hK _ rho (hcanonicalPolicy K) hrho).1
            calc
              canonicalRepackLoss C nu K ≤ repackLoss (canonicalRepackPolicy K C nu) pi :=
                csInf_le hb ⟨pi, hpi, rfl⟩
              _ = _ := by
                rw [hlossIdentity K hK _ pi (hcanonicalPolicy K) hpi]
                simp only [pi, Nat.cast_sum, div_mul_eq_mul_div, Finset.sum_div]
          have haimOfReservations : ∀ K (n : KellyLossNetworks.Routing.Edge K → ℕ)
              (F : KellyLossNetworks.Routing.Edge K → Fin K → ℝ),
              (∀ e k, 0 ≤ F e k) → (∀ e k, k ∈ e.1 → F e k = 0) →
              (∀ e, max ((n e : ℝ)-C) 0 ≤ ∑ k, F e k) →
              (∀ g, KellyLossNetworks.Routing.detourLoad F g ≤ max ((C : ℝ)-n g) 0) →
              RepackAim C n := by
            intro K n F hF hend hdem hcap
            let R : KellyLossNetworks.Routing.Edge K → ℝ := fun e => max ((n e : ℝ)-C) 0
            let S : KellyLossNetworks.Routing.Edge K → ℝ := fun e => ∑ k, F e k
            let r : KellyLossNetworks.Routing.Edge K → ℝ := fun e => R e / S e
            have hS : ∀ e, 0 ≤ S e := fun e => Finset.sum_nonneg (fun k _ => hF e k)
            have hr : ∀ e, 0 ≤ r e ∧ r e ≤ 1 := by
              intro e
              refine ⟨div_nonneg (le_max_right _ _) (hS e), ?_⟩
              by_cases hz : S e = 0
              · simp [r, hz]
              · exact (div_le_one (lt_of_le_of_ne (hS e) (Ne.symm hz))).mpr (hdem e)
            have hrS : ∀ e, r e * S e = R e := by
              intro e
              by_cases hz : S e = 0
              · have hd : R e ≤ S e := hdem e
                rw [hz] at hd
                have hR : R e = 0 := le_antisymm hd (le_max_right _ _)
                simp [r, hz, hR]
              · exact div_mul_cancel₀ _ hz
            refine ⟨fun e k => r e * F e k, ?_, ?_, ?_, ?_⟩
            · intro e k
              exact mul_nonneg (hr e).1 (hF e k)
            · intro e k hk
              change r e * F e k = 0
              rw [hend e k hk, mul_zero]
            · intro e
              rw [← Finset.mul_sum]
              exact hrS e
            · intro g
              have hload : KellyLossNetworks.Routing.detourLoad (fun e k => r e * F e k) g ≤
                  KellyLossNetworks.Routing.detourLoad F g := by
                unfold KellyLossNetworks.Routing.detourLoad
                apply Finset.sum_le_sum
                intro e he
                apply Finset.sum_le_sum
                intro k hk
                split_ifs
                · exact mul_le_of_le_one_left (hF e k) (hr e).2
                · rfl
              apply (add_le_add le_rfl (hload.trans (hcap g))).trans
              rcases le_total (n g : ℝ) (C : ℝ) with h | h
              · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]
                linarith
              · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h)]
                simp
          have hweightedCovariance : ∀ {ι : Type} [Fintype ι]
              (p f g : ι → ℝ), (∀ i, 0 ≤ p i) →
              (∀ i j, 0 ≤ (f i - f j) * (g i - g j)) →
              (∑ i, p i * f i) * (∑ i, p i * g i) ≤
                (∑ i, p i) * (∑ i, p i * f i * g i) := by
            intro ι _ p f g hp hfg
            have hsep (a b : ι → ℝ) : (∑ i, ∑ j, a i * b j) = (∑ i, a i) * ∑ j, b j := by
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro i hi
              rw [Finset.mul_sum]
            have hnon : 0 ≤ ∑ i, ∑ j, p i * p j * ((f i-f j)*(g i-g j)) := by
              exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
                mul_nonneg (mul_nonneg (hp i) (hp j)) (hfg i j)
            have heq : (∑ i, ∑ j, p i * p j * ((f i-f j)*(g i-g j))) =
                2 * ((∑ i, p i) * (∑ i, p i*f i*g i) -
                  (∑ i, p i*f i)*(∑ i, p i*g i)) := by
              calc
                _ = (∑ i, ∑ j, ((p i*f i*g i)*p j - (p i*f i)*(p j*g j) -
                    (p i*g i)*(p j*f j) + p i*(p j*f j*g j))) := by
                  apply Finset.sum_congr rfl
                  intro i hi
                  apply Finset.sum_congr rfl
                  intro j hj
                  ring
                _ = _ := by
                  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
                  rw [hsep, hsep, hsep, hsep]
                  ring
            rw [heq] at hnon
            linarith
          have htiltMean : ∀ {ι : Type} [Fintype ι] (p : ι → ℝ) (N : ι → ℕ)
              (r : ℝ), (∀ i, 0 ≤ p i) → 1 ≤ r → 0 < ∑ i, p i →
              (∑ i, p i * (N i : ℝ)) / (∑ i, p i) ≤
                (∑ i, p i * r^(N i) * (N i : ℝ)) / (∑ i, p i * r^(N i)) := by
            intro ι _ p N r hp hr hmass
            have hrpow : ∀ n : ℕ, 1 ≤ r^n := fun n => one_le_pow₀ hr
            have hmass' : 0 < ∑ i, p i*r^(N i) := by
              apply hmass.trans_le
              apply Finset.sum_le_sum
              intro i hi
              nlinarith [hrpow (N i), hp i]
            apply (div_le_div_iff₀ hmass hmass').mpr
            have hc := hweightedCovariance p (fun i => (N i : ℝ)) (fun i => r^(N i)) hp
              (fun i j => by
                rcases le_total (N i) (N j) with h | h
                · exact mul_nonneg_of_nonpos_of_nonpos
                    (sub_nonpos.mpr (by exact_mod_cast h))
                    (sub_nonpos.mpr (pow_le_pow_right₀ hr h))
                · exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast h))
                    (sub_nonneg.mpr (pow_le_pow_right₀ hr h)))
            calc
              _ ≤ (∑ i, p i) * (∑ i, p i * (N i : ℝ) * r^(N i)) := hc
              _ = _ := by
                rw [mul_comm]
                congr 1
                apply Finset.sum_congr rfl
                intro i hi
                ring
          have htiltMeanDown : ∀ {ι : Type} [Fintype ι] (p : ι → ℝ) (N : ι → ℕ)
              (r : ℝ), (∀ i, 0 ≤ p i) → 0 < r → r ≤ 1 → 0 < ∑ i, p i →
              (∑ i, p i * r^(N i) * (N i : ℝ)) / (∑ i, p i * r^(N i)) ≤
                (∑ i, p i * (N i : ℝ)) / (∑ i, p i) := by
            intro ι _ p N r hp hr hr1 hmass
            have hp' : ∀ i, 0 ≤ p i*r^(N i) := fun i => mul_nonneg (hp i) (pow_pos hr _).le
            have hmass' : 0 < ∑ i, p i*r^(N i) := by
              obtain ⟨i, hi, hpi⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ => hp i)).mp hmass
              apply Finset.sum_pos' (fun i _ => hp' i)
              exact ⟨i, hi, mul_pos hpi (pow_pos hr _)⟩
            have hh := htiltMean (fun i => p i*r^(N i)) N r⁻¹ hp'
              (one_le_inv₀ hr |>.mpr hr1) hmass'
            have hcancel : ∀ i, p i*r^(N i)*r⁻¹^(N i) = p i := by
              intro i
              rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hr.ne', one_pow, mul_one]
            simpa only [hcancel] using hh
          have hcanonicalTiltUpper : ∀ K, 2 ≤ K → ∀ r : ℝ, 0 < r → r ≤ 1 →
              canonicalRepackLoss C nu K ≤
                1 - ((∑ x : RepackState K C, canonicalNetworkWeight K x *
                    r^(∑ e, (x.1 e).val) * ((∑ e, (x.1 e).val : ℕ) : ℝ)) /
                  (∑ x : RepackState K C, canonicalNetworkWeight K x * r^(∑ e, (x.1 e).val))) /
                  (nu * Fintype.card (KellyLossNetworks.Routing.Edge K)) := by
            intro K hK r hr hr1
            apply (hcanonicalProductUpper K hK).trans
            apply sub_le_sub_left
            apply div_le_div_of_nonneg_right _ (mul_nonneg hnu.le (Nat.cast_nonneg _))
            exact htiltMeanDown (canonicalNetworkWeight K) (fun x => ∑ e, (x.1 e).val) r
              (hcanonicalNetworkWeightNonneg K) hr hr1 (hcanonicalPartitionPos K)
          have hpathDirect : ∀ K, 2 ≤ K → ∀ e : KellyLossNetworks.Routing.Edge K,
              ∃ p : RepackRoute K, (∀ g, RouteFor p g ↔ g = e) ∧
                (∀ g, RouteUses p g ↔ g = e) := by
            intro K hK e
            obtain ⟨⟨a, b⟩, hab⟩ := Sym2.mk_surjective e.1
            change s(a, b) = e.1 at hab
            have hne : a ≠ b := by simpa only [← hab, Sym2.mk_isDiag_iff] using e.2
            let f : Fin 2 → Fin K := ![a, b]
            have hf : Function.Injective f := by
              intro i j hij
              fin_cases i <;> fin_cases j <;> simp [f, hne, Ne.symm hne] at hij ⊢
            let p : RepackRoute K := ⟨⟨2, by omega⟩, ⟨f, hf, by norm_num⟩⟩
            refine ⟨p, ?_, ?_⟩
            · intro g
              constructor
              · rintro ⟨i, j, hi, hj, hg⟩
                have hi' : i = (0 : Fin 2) := Fin.ext hi
                have hj' : j = (1 : Fin 2) := by
                  apply Fin.ext
                  change j.val = 1
                  change j.val + 1 = 2 at hj
                  omega
                apply Subtype.ext
                simpa only [hi', hj', p, f, Matrix.cons_val_zero, Matrix.cons_val_one,
                  Matrix.head_cons, hab] using hg
              · intro hg
                subst g
                exact ⟨0, 1, rfl, rfl, hab.symm⟩
            · intro g
              constructor
              · rintro ⟨i, j, hij, hg⟩
                have hi : i = (0 : Fin 2) := by
                  apply Fin.ext
                  change i.val = 0
                  have hjlt : j.val < 2 := j.isLt
                  omega
                have hj : j = (1 : Fin 2) := by
                  apply Fin.ext
                  change j.val = 1
                  have hjlt : j.val < 2 := j.isLt
                  have hilt : i.val < 2 := i.isLt
                  omega
                apply Subtype.ext
                simpa only [hi, hj, p, f, Matrix.cons_val_zero, Matrix.cons_val_one,
                  Matrix.head_cons, hab] using hg
              · intro hg
                subst g
                exact ⟨0, 1, rfl, hab.symm⟩
          have hpathDetour : ∀ K, ∀ e : KellyLossNetworks.Routing.Edge K,
              ∀ k : Fin K, k ∉ e.1 → ∃ p : RepackRoute K,
                (∀ g, RouteFor p g ↔ g = e) ∧
                (∀ g, RouteUses p g ↔ KellyLossNetworks.Routing.OnDetour e k g) := by
            intro K e k hk
            obtain ⟨⟨a, b⟩, hab⟩ := Sym2.mk_surjective e.1
            change s(a, b) = e.1 at hab
            have hne : a ≠ b := by simpa only [← hab, Sym2.mk_isDiag_iff] using e.2
            have hka : k ≠ a := by intro h; apply hk; rw [← hab, h]; exact Sym2.mem_mk_left _ _
            have hkb : k ≠ b := by intro h; apply hk; rw [← hab, h]; exact Sym2.mem_mk_right _ _
            let f : Fin 3 → Fin K := ![a, k, b]
            have hf : Function.Injective f := by
              intro i j hij
              fin_cases i <;> fin_cases j <;> simp [f, hne, Ne.symm hne, hka, Ne.symm hka, hkb, Ne.symm hkb] at hij ⊢
            have hK : 3 ≤ K := by simpa using Fintype.card_le_of_injective f hf
            let p : RepackRoute K := ⟨⟨3, by omega⟩, ⟨f, hf, by norm_num⟩⟩
            refine ⟨p, ?_, ?_⟩
            · intro g
              constructor
              · rintro ⟨i, j, hi, hj, hg⟩
                have hi' : i = (0 : Fin 3) := Fin.ext hi
                have hj' : j = (2 : Fin 3) := by
                  apply Fin.ext
                  change j.val = 2
                  change j.val + 1 = 3 at hj
                  omega
                apply Subtype.ext
                simpa [hi', hj', p, f, hab] using hg
              · intro hg
                subst g
                exact ⟨0, 2, rfl, rfl, hab.symm⟩
            · intro g
              constructor
              · rintro ⟨i, j, hij, hg⟩
                refine ⟨hk, ?_⟩
                have hij' : (i = (0 : Fin 3) ∧ j = (1 : Fin 3)) ∨
                    (i = (1 : Fin 3) ∧ j = (2 : Fin 3)) := by
                  have hi : i.val < 3 := i.isLt
                  have hj : j.val < 3 := j.isLt
                  rcases (show i.val = 0 ∨ i.val = 1 by omega) with h | h
                  · exact Or.inl ⟨Fin.ext h, by apply Fin.ext; change j.val = 1; omega⟩
                  · exact Or.inr ⟨Fin.ext h, by apply Fin.ext; change j.val = 2; omega⟩
                rcases hij' with ⟨hi, hj⟩ | ⟨hi, hj⟩
                · refine ⟨a, ?_, ?_⟩
                  · rw [← hab]; exact Sym2.mem_mk_left _ _
                  · simpa [hi, hj, p, f] using hg
                · refine ⟨b, ?_, ?_⟩
                  · rw [← hab]; exact Sym2.mem_mk_right _ _
                  · simpa [hi, hj, p, f, Sym2.eq_swap] using hg
              · rintro ⟨_, v, hv, hg⟩
                rw [← hab, Sym2.mem_iff] at hv
                rcases hv with rfl | rfl
                · exact ⟨0, 1, rfl, by simpa [p, f] using hg⟩
                · exact ⟨1, 2, rfl, by simpa [p, f, Sym2.eq_swap] using hg⟩
          have hsumPush : ∀ {ι α : Type} [Fintype ι] [Fintype α]
              (v : ι → α) (a : ι → ℝ) (P : α → Prop),
              (∑ p : α, if P p then (∑ i, if v i = p then a i else 0) else 0) =
                ∑ i, if P (v i) then a i else 0 := by
            intro ι α _ _ v a P
            calc
              _ = ∑ p : α, ∑ i, if v i = p then (if P p then a i else 0) else 0 := by
                apply Finset.sum_congr rfl
                intro p hp
                by_cases hP : P p
                · simp only [if_pos hP]
                · simp [hP]
              _ = ∑ i, ∑ p : α, if v i = p then (if P p then a i else 0) else 0 :=
                Finset.sum_comm
              _ = _ := by simp
          have hsumSubtypeZero : ∀ {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] (a : α → ℝ),
              (∀ x, ¬ P x → a x = 0) → (∑ x : {x // P x}, a x.1) = ∑ x, a x := by
            intro α _ P _ a ha
            have h := Fintype.sum_subtype_add_sum_subtype P a
            have hz : (∑ x : {x // ¬ P x}, a x.1) = 0 :=
              Finset.sum_eq_zero (fun x _ => ha x.1 x.2)
            simpa only [hz, add_zero] using h
          have haimFeasible : ∀ K, 2 ≤ K → ∀ n : KellyLossNetworks.Routing.Edge K → ℕ,
              RepackAim C n → RepackFeasible C n := by
            intro K hK n hn
            obtain ⟨f, hf, hend, hdem, hcap⟩ := hn
            choose d hdfor hduse using hpathDirect K hK
            let D := (e : KellyLossNetworks.Routing.Edge K) × {k : Fin K // k ∉ e.1}
            let t : D → RepackRoute K := fun r => (hpathDetour K r.1 r.2.1 r.2.2).choose
            have htfor : ∀ r : D, ∀ g, RouteFor (t r) g ↔ g = r.1 := by
              intro r
              exact (hpathDetour K r.1 r.2.1 r.2.2).choose_spec.1
            have htuse : ∀ r : D, ∀ g, RouteUses (t r) g ↔
                KellyLossNetworks.Routing.OnDetour r.1 r.2.1 g := by
              intro r
              exact (hpathDetour K r.1 r.2.1 r.2.2).choose_spec.2
            let I := KellyLossNetworks.Routing.Edge K ⊕ D
            let v : I → RepackRoute K := Sum.elim d t
            let a : I → ℝ := Sum.elim (fun e => min (n e : ℝ) C) (fun r => f r.1 r.2.1)
            let F : RepackRoute K → ℝ := fun p => ∑ i, if v i = p then a i else 0
            have hsubsum : ∀ e, (∑ k : {k : Fin K // k ∉ e.1}, f e k.1) = ∑ k, f e k := by
              intro e
              exact hsumSubtypeZero (fun k => k ∉ e.1) (f e)
                (fun k hk => hend e k (not_not.mp hk))
            refine ⟨F, ?_, ?_, ?_⟩
            · intro p
              apply Finset.sum_nonneg
              intro i hi
              split_ifs
              · cases i with
                | inl e => exact le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
                | inr r => exact hf _ _
              · rfl
            · intro g
              rw [hsumPush v a (fun p => RouteFor p g)]
              rw [Fintype.sum_sum_type]
              change (∑ e, if RouteFor (d e) g then min (n e : ℝ) C else 0) +
                (∑ r : D, if RouteFor (t r) g then f r.1 r.2.1 else 0) = _
              simp_rw [hdfor, htfor]
              have ht : (∑ r : D, if g = r.1 then f r.1 r.2.1 else 0) = ∑ k, f g k := by
                rw [Fintype.sum_sigma]
                simp_rw [Finset.sum_ite_irrel, Finset.sum_const_zero]
                simpa using hsubsum g
              rw [ht]
              simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
              rw [hdem]
              rcases le_total (n g : ℝ) (C : ℝ) with h | h
              · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h)]
                simp
              · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
                ring
            · intro g
              rw [hsumPush v a (fun p => RouteUses p g)]
              rw [Fintype.sum_sum_type]
              change (∑ e, if RouteUses (d e) g then min (n e : ℝ) C else 0) +
                (∑ r : D, if RouteUses (t r) g then f r.1 r.2.1 else 0) ≤ _
              simp_rw [hduse, htuse]
              simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
              have ht : (∑ r : D, if KellyLossNetworks.Routing.OnDetour r.1 r.2.1 g then
                  f r.1 r.2.1 else 0) = KellyLossNetworks.Routing.detourLoad f g := by
                rw [Fintype.sum_sigma]
                unfold KellyLossNetworks.Routing.detourLoad
                apply Finset.sum_congr rfl
                intro e he
                change (∑ k : {k : Fin K // k ∉ e.1},
                  if KellyLossNetworks.Routing.OnDetour e k.1 g then f e k.1 else 0) = _
                apply hsumSubtypeZero (fun k : Fin K => k ∉ e.1)
                  (fun k => if KellyLossNetworks.Routing.OnDetour e k g then f e k else 0)
                intro k hk
                simp [KellyLossNetworks.Routing.OnDetour, hk]
              rw [ht]
              exact hcap g
          have haimOfReserve : ∀ K, 3 ≤ K → ∀ D : ℝ, 0 < D →
              ∀ n : KellyLossNetworks.Routing.Edge K → ℕ,
              (∀ e, (C : ℝ) < n e → (n e : ℝ)-C ≤ ∑ k,
                KellyLossNetworks.Routing.reserve C D (fun e => (n e : ℝ)) e k) →
              (∀ g, (n g : ℝ) < C →
                KellyLossNetworks.Routing.detourLoad
                  (KellyLossNetworks.Routing.reserve C D (fun e => (n e : ℝ))) g ≤ C-n g) →
              RepackAim C n := by
            intro K hK D hD n hdem hcap
            let F := KellyLossNetworks.Routing.reserve (K := K) C D (fun e => (n e : ℝ))
            have hF : ∀ e k, 0 ≤ F e k := by
              intro e k
              dsimp only [F, KellyLossNetworks.Routing.reserve]
              split_ifs
              · rfl
              · apply div_nonneg
                · exact mul_nonneg (le_max_right _ _) (Finset.prod_nonneg (fun g _ => le_max_right _ _))
                · have hK' : 2 < (K : ℝ) := by exact_mod_cast (show 2 < K by omega)
                  exact mul_nonneg (by linarith) hD.le
            apply haimOfReservations K n F hF
            · intro e k hk
              simp [F, KellyLossNetworks.Routing.reserve, hk]
            · intro e
              by_cases he : (C : ℝ) < n e
              · rw [max_eq_left (by linarith)]
                exact hdem e he
              · rw [max_eq_right (by linarith)]
                exact Finset.sum_nonneg (fun k _ => hF e k)
            · intro g
              by_cases hg : (n g : ℝ) < C
              · rw [max_eq_left (by linarith)]
                exact hcap g hg
              · have hzero : KellyLossNetworks.Routing.detourLoad F g = 0 := by
                  unfold KellyLossNetworks.Routing.detourLoad
                  apply Finset.sum_eq_zero
                  intro e he
                  apply Finset.sum_eq_zero
                  intro k hk
                  split_ifs with hon
                  · have hp : (∏ u ∈ Finset.univ.filter (KellyLossNetworks.Routing.OnDetour e k),
                        max ((C : ℝ)-n u) 0) = 0 := by
                      apply Finset.prod_eq_zero (i := g)
                      · simp [hon]
                      · exact max_eq_right (by linarith)
                    dsimp only [F, KellyLossNetworks.Routing.reserve]
                    rw [hp]
                    split_ifs <;> simp
                  · rfl
                rw [hzero]
                exact le_max_right _ _
          have hsubGaussianTail : ∀ {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι]
              (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
              (X : ι → Ω → ℝ) (c : NNReal) (ε : ℝ), 0 < c → 0 ≤ ε →
              ProbabilityTheory.iIndepFun X μ →
              (∀ i, ProbabilityTheory.HasSubgaussianMGF (X i) c μ) →
              μ.real {ω | ε * (Fintype.card ι : ℝ) ≤ ∑ i, X i ω} ≤
                Real.exp (-(ε^2 / (2*(c : ℝ))) * (Fintype.card ι : ℝ)) := by
            intro Ω ι _ _ μ _ X c ε hc hε hi hs
            by_cases hn : Fintype.card ι = 0
            · haveI : IsEmpty ι := Fintype.card_eq_zero_iff.mp hn
              simp [hn]
            have hn' : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast hn
            have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
            have h := ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
              (s := Finset.univ) (c := fun _ => c) (ε := ε * (Fintype.card ι : ℝ)) hi (fun i _ => hs i)
              (mul_nonneg hε (Nat.cast_nonneg _))
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast] at h
            have he : -(ε * (Fintype.card ι : ℝ))^2 / (2*((Fintype.card ι : ℝ)*c)) =
                -(ε^2/(2*(c : ℝ))) * (Fintype.card ι : ℝ) := by
              field_simp
              <;> ring
            simpa only [he] using h
          have hsubGaussianUnionTail : ∀ {Ω ι J : Type} [MeasurableSpace Ω]
              [Fintype ι] [Fintype J]
              (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
              (X : J → ι → Ω → ℝ) (c : NNReal) (ε : ℝ), 0 < c → 0 ≤ ε →
              (∀ j, ProbabilityTheory.iIndepFun (X j) μ) →
              (∀ j i, ProbabilityTheory.HasSubgaussianMGF (X j i) c μ) →
              μ.real {ω | ∃ j, ε * (Fintype.card ι : ℝ) ≤ ∑ i, X j i ω} ≤
                (Fintype.card J : ℝ) * Real.exp (-(ε^2 / (2*(c : ℝ))) * (Fintype.card ι : ℝ)) := by
            intro Ω ι J _ _ _ μ _ X c ε hc hε hi hs
            calc
              _ = μ.real (⋃ j : J, {ω | ε * (Fintype.card ι : ℝ) ≤ ∑ i, X j i ω}) := by
                congr 1
                ext ω
                simp
              _ ≤ ∑ j : J, μ.real {ω | ε * (Fintype.card ι : ℝ) ≤ ∑ i, X j i ω} :=
                MeasureTheory.measureReal_iUnion_fintype_le _
              _ ≤ ∑ j : J, Real.exp (-(ε^2 / (2*(c : ℝ))) * (Fintype.card ι : ℝ)) :=
                Finset.sum_le_sum (fun j _ => hsubGaussianTail μ (X j) c ε hc hε (hi j) (hs j))
              _ = _ := by simp
          have hquadraticExponentialDecay : ∀ a : ℝ, 0 < a →
              Tendsto (fun K : ℕ => (K : ℝ)^2 * Real.exp (-a * ((K-2 : ℕ) : ℝ)))
                atTop (𝓝 0) := by
            intro a ha
            have ht : Tendsto (fun K : ℕ => (K : ℝ)^2 * Real.exp (-a * (K : ℝ)))
                atTop (𝓝 0) := by
              have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 : ℝ) a ha).comp
                tendsto_natCast_atTop_atTop
              simpa only [Function.comp_def, Real.rpow_two] using h
            have hh := ht.mul_const (Real.exp (2*a))
            simp only [zero_mul] at hh
            apply hh.congr'
            filter_upwards [Filter.eventually_atTop.mpr ⟨2, fun K hK => hK⟩] with K hK
            rw [Nat.cast_sub hK]
            simp only [Nat.cast_ofNat]
            rw [mul_assoc, ← Real.exp_add]
            congr 2
            ring
          have hconditionalMeanBound : ∀ {ι : Type} [Fintype ι]
              (p f : ι → ℝ) (A : ι → Prop) (B : ℝ),
              (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
              (∀ i, 0 ≤ f i ∧ f i ≤ B) →
              0 < (∑ i, if A i then p i else 0) →
              |(∑ i, if A i then p i*f i else 0) / (∑ i, if A i then p i else 0) -
                (∑ i, p i*f i)| ≤ B * (1-(∑ i, if A i then p i else 0)) := by
            intro ι _ p f A B hp hmass hf hA
            let z : ℝ := ∑ i, if A i then p i else 0
            let u : ℝ := ∑ i, if A i then p i*f i else 0
            let v : ℝ := ∑ i, if A i then 0 else p i*f i
            have hz : 0 < z := hA
            have hz1 : z ≤ 1 := by
              rw [← hmass]
              exact Finset.sum_le_sum (fun i _ => by split_ifs; exact le_rfl; exact hp i)
            have hu : 0 ≤ u ∧ u ≤ B*z := by
              constructor
              · exact Finset.sum_nonneg (fun i _ => by split_ifs; exact mul_nonneg (hp i) (hf i).1; rfl)
              · dsimp only [u, z]
                rw [Finset.mul_sum]
                apply Finset.sum_le_sum
                intro i hi
                split_ifs
                · nlinarith [hp i, (hf i).2]
                · simp
            have hm : (∑ i, if A i then 0 else p i) = 1-z := by
              have he : (∑ i, p i) = z + ∑ i, if A i then 0 else p i := by
                dsimp only [z]
                rw [← Finset.sum_add_distrib]
                apply Finset.sum_congr rfl
                intro i hi
                split_ifs <;> simp
              linarith
            have hv : 0 ≤ v ∧ v ≤ B*(1-z) := by
              constructor
              · exact Finset.sum_nonneg (fun i _ => by split_ifs; rfl; exact mul_nonneg (hp i) (hf i).1)
              · rw [← hm, Finset.mul_sum]
                apply Finset.sum_le_sum
                intro i hi
                split_ifs
                · simp
                · nlinarith [hp i, (hf i).2]
            have huv : (∑ i, p i*f i) = u+v := by
              dsimp only [u, v]
              rw [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl
              intro i hi
              split_ifs <;> simp
            change |u/z-(∑ i, p i*f i)| ≤ B*(1-z)
            rw [huv]
            have hdiv : 0 ≤ u/z ∧ u/z ≤ B :=
              ⟨div_nonneg hu.1 hz.le, (div_le_iff₀ hz).mpr (by nlinarith [hu.2])⟩
            have heq : u/z-(u+v) = (1-z)*(u/z)-v := by field_simp; ring
            rw [heq]
            apply abs_le.mpr
            constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hz1) hdiv.1,
              mul_le_mul_of_nonneg_left hdiv.2 (sub_nonneg.mpr hz1)]
          have hindepGroups : ∀ {Ω ι κ : Type} [MeasurableSpace Ω]
              (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
              (X : ι → κ → Ω → ℝ), (∀ i j, Measurable (X i j)) →
              ProbabilityTheory.iIndepFun (fun p : ι × κ => X p.1 p.2) μ →
              ProbabilityTheory.iIndepFun (fun i ω j => X i j ω) μ := by
            intro Ω ι κ _ μ _ X hm hi
            have hmflat : Measurable (fun ω (p : ι × κ) => X p.1 p.2 ω) :=
              measurable_pi_lambda _ (fun p : ι × κ => hm p.1 p.2)
            have hmr : ∀ i, Measurable (fun ω j => X i j ω) :=
              fun i => measurable_pi_lambda _ (hm i)
            haveI hprob : ∀ i j, MeasureTheory.IsProbabilityMeasure (μ.map (X i j)) :=
              fun i j => MeasureTheory.Measure.isProbabilityMeasure_map (hm i j).aemeasurable
            have hflat := hi.map_fun_eq_infinitePi_map (fun p : ι × κ => hm p.1 p.2)
            have hrow : ∀ i, μ.map (fun ω j => X i j ω) =
                MeasureTheory.Measure.infinitePi (fun j => μ.map (X i j)) := by
              intro i
              have hir : ProbabilityTheory.iIndepFun (fun j => X i j) μ := by
                exact ProbabilityTheory.iIndepFun.precomp
                  (g := fun j : κ => (i, j)) (by intro j k h; exact (Prod.mk.inj h).2) hi
              exact hir.map_fun_eq_infinitePi_map (hm i)
            apply (ProbabilityTheory.iIndepFun_iff_map_fun_eq_infinitePi_map hmr).mpr
            calc
              μ.map (fun ω i j => X i j ω) =
                  (μ.map (fun ω (p : ι × κ) => X p.1 p.2 ω)).map
                    (MeasurableEquiv.curry ι κ ℝ) := by
                rw [MeasureTheory.Measure.map_map (by fun_prop) hmflat]
                rfl
              _ = (MeasureTheory.Measure.infinitePi (fun p : ι × κ => μ.map (X p.1 p.2))).map
                    (MeasurableEquiv.curry ι κ ℝ) := by rw [hflat]
              _ = MeasureTheory.Measure.infinitePi (fun i =>
                    MeasureTheory.Measure.infinitePi (fun j => μ.map (X i j))) :=
                MeasureTheory.Measure.infinitePi_map_curry (fun i j => μ.map (X i j))
              _ = _ := by simp_rw [hrow]
          let edgeOf : ∀ {K : ℕ} (a b : Fin K), a ≠ b → KellyLossNetworks.Routing.Edge K :=
            fun a b hab => ⟨s(a, b), by simpa only [Sym2.mk_isDiag_iff] using hab⟩
          have hedgePairInjection : ∀ K (a b : Fin K), a ≠ b →
              Function.Injective (fun p : {k : Fin K // k ≠ a ∧ k ≠ b} × Fin 2 =>
                if p.2 = 0 then edgeOf a p.1.1 p.1.2.1.symm
                else edgeOf b p.1.1 p.1.2.2.symm) := by
            intro K a b hab
            rintro ⟨k, i⟩ ⟨l, j⟩ hij
            have hk := k.2
            have hl := l.2
            fin_cases i <;> fin_cases j
            · have he : s(a, k.1) = s(a, l.1) := by
                simpa [edgeOf] using congrArg Subtype.val hij
              have hkl : k.1 = l.1 := (Sym2.congr_right.mp he)
              exact Prod.ext (Subtype.ext hkl) rfl
            · have he : s(a, k.1) = s(b, l.1) := by
                simpa [edgeOf] using congrArg Subtype.val hij
              rw [Sym2.eq_iff] at he
              rcases he with ⟨h, _⟩ | ⟨h, h'⟩
              · exact (hab h).elim
              · exact (hl.1 h.symm).elim
            · have he : s(b, k.1) = s(a, l.1) := by
                simpa [edgeOf] using congrArg Subtype.val hij
              rw [Sym2.eq_iff] at he
              rcases he with ⟨h, _⟩ | ⟨h, h'⟩
              · exact (hab h.symm).elim
              · exact (hl.2 h.symm).elim
            · have he : s(b, k.1) = s(b, l.1) := by
                simpa [edgeOf] using congrArg Subtype.val hij
              have hkl : k.1 = l.1 := (Sym2.congr_right.mp he)
              exact Prod.ext (Subtype.ext hkl) rfl
          have hpairFunctionIndependent : ∀ K (a b : Fin K) (hab : a ≠ b)
              (μ : MeasureTheory.Measure ℕ) [MeasureTheory.IsProbabilityMeasure μ]
              (g : (Fin 2 → ℝ) → ℝ), Measurable g →
              ProbabilityTheory.iIndepFun
                (fun k : {k : Fin K // k ≠ a ∧ k ≠ b} => fun x : KellyLossNetworks.Routing.Edge K → ℕ =>
                  g (fun i => (x (if i = 0 then edgeOf a k.1 k.2.1.symm
                    else edgeOf b k.1 k.2.2.symm) : ℝ)))
                (MeasureTheory.Measure.pi (fun _ : KellyLossNetworks.Routing.Edge K => μ)) := by
            intro K a b hab μ _ g hg
            let P := MeasureTheory.Measure.pi (fun _ : KellyLossNetworks.Routing.Edge K => μ)
            let J := {k : Fin K // k ≠ a ∧ k ≠ b}
            let v : J × Fin 2 → KellyLossNetworks.Routing.Edge K := fun p =>
              if p.2 = 0 then edgeOf a p.1.1 p.1.2.1.symm else edgeOf b p.1.1 p.1.2.2.symm
            let X : J → Fin 2 → (KellyLossNetworks.Routing.Edge K → ℕ) → ℝ :=
              fun k i x => (x (v (k, i)) : ℝ)
            have hflat : ProbabilityTheory.iIndepFun (fun p : J × Fin 2 => X p.1 p.2) P := by
              have hi : ProbabilityTheory.iIndepFun
                  (fun e : KellyLossNetworks.Routing.Edge K => fun x : KellyLossNetworks.Routing.Edge K → ℕ =>
                    (x e : ℝ)) P := by
                exact ProbabilityTheory.iIndepFun_pi (μ := fun _ : KellyLossNetworks.Routing.Edge K => μ) (X := fun _ n => (n : ℝ)) (fun _ => by fun_prop)
              exact ProbabilityTheory.iIndepFun.precomp (hedgePairInjection K a b hab) hi
            have hgroups := hindepGroups P X (fun k i => by dsimp [X]; fun_prop) hflat
            exact hgroups.comp (fun _ => g) (fun _ => hg)
          have hreserveFormula : ∀ K (a b : Fin K) (hab : a ≠ b)
              (k : Fin K) (hka : k ≠ a) (hkb : k ≠ b)
              (x : KellyLossNetworks.Routing.Edge K → ℝ) (D : ℝ),
              KellyLossNetworks.Routing.reserve C D x (edgeOf a b hab) k =
                max (x (edgeOf a b hab)-C) 0 *
                  (max ((C : ℝ)-x (edgeOf a k hka.symm)) 0 *
                    max ((C : ℝ)-x (edgeOf b k hkb.symm)) 0) /
                  (((K : ℝ)-2)*D) := by
            intro K a b hab k hka hkb x D
            have hk : k ∉ (edgeOf a b hab).1 := by simp [edgeOf, Sym2.mem_iff, hka, hkb]
            have he : edgeOf a k hka.symm ≠ edgeOf b k hkb.symm := by
              intro h
              apply hab
              have h' := congrArg Subtype.val h
              exact Sym2.congr_left.mp h'
            have hset : Finset.univ.filter
                (KellyLossNetworks.Routing.OnDetour (edgeOf a b hab) k) =
                  {edgeOf a k hka.symm, edgeOf b k hkb.symm} := by
              ext g
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Finset.mem_singleton, KellyLossNetworks.Routing.OnDetour, hk, not_false_eq_true, true_and]
              constructor
              · rintro ⟨v, hv, hgv⟩
                have hv' : v = a ∨ v = b := by simpa only [edgeOf, Sym2.mem_iff] using hv
                rcases hv' with rfl | rfl
                · exact Or.inl (Subtype.ext hgv)
                · exact Or.inr (Subtype.ext hgv)
              · rintro (rfl | rfl)
                · exact ⟨a, by simp [edgeOf], rfl⟩
                · exact ⟨b, by simp [edgeOf], rfl⟩
            simp only [KellyLossNetworks.Routing.reserve, if_neg hk, hset]
            rw [Finset.prod_pair he]
          have hreserveSumFormula : ∀ K (a b : Fin K) (hab : a ≠ b)
              (x : KellyLossNetworks.Routing.Edge K → ℝ) (D : ℝ),
              (∑ k, KellyLossNetworks.Routing.reserve C D x (edgeOf a b hab) k) =
                max (x (edgeOf a b hab)-C) 0 /
                  (((K : ℝ)-2)*D) *
                  ∑ k : {k : Fin K // k ≠ a ∧ k ≠ b},
                    max ((C : ℝ)-x (edgeOf a k.1 k.2.1.symm)) 0 *
                      max ((C : ℝ)-x (edgeOf b k.1 k.2.2.symm)) 0 := by
            intro K a b hab x D
            have hs := hsumSubtypeZero (fun k : Fin K => k ≠ a ∧ k ≠ b)
              (fun k => KellyLossNetworks.Routing.reserve C D x (edgeOf a b hab) k)
              (fun k hk => by
                have hk' : k ∈ (edgeOf a b hab).1 := by
                  simpa only [edgeOf, Sym2.mem_iff, not_and_or, not_not] using hk
                simp [KellyLossNetworks.Routing.reserve, hk'])
            rw [← hs, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k hk
            rw [hreserveFormula K a b hab k.1 k.2.1 k.2.2 x D]
            ring
          have hedgeOfSymm : ∀ K (a b : Fin K) (hab : a ≠ b),
              edgeOf a b hab = edgeOf b a hab.symm := by
            intro K a b hab
            exact Subtype.ext Sym2.eq_swap
          have hincidenceSum : ∀ K (a b : Fin K) (hab : a ≠ b)
              (F : KellyLossNetworks.Routing.Edge K → ℝ),
              (∑ e, if KellyLossNetworks.Routing.OnDetour e a (edgeOf a b hab) then F e else 0) =
                ∑ k : {k : Fin K // k ≠ a ∧ k ≠ b}, F (edgeOf b k.1 k.2.2.symm) := by
            intro K a b hab F
            let J := {k : Fin K // k ≠ a ∧ k ≠ b}
            let E := {e : KellyLossNetworks.Routing.Edge K //
              KellyLossNetworks.Routing.OnDetour e a (edgeOf a b hab)}
            let v : J → E := fun k => ⟨edgeOf b k.1 k.2.2.symm, by
              constructor
              · simp [edgeOf, Sym2.mem_iff, hab, k.2.1.symm]
              · refine ⟨b, ?_, ?_⟩
                · simp [edgeOf]
                · exact Sym2.eq_swap⟩
            have hv : Function.Bijective v := by
              constructor
              · intro k l h
                apply Subtype.ext
                have he : s(b, k.1) = s(b, l.1) := congrArg (fun z : E => z.1.1) h
                exact Sym2.congr_right.mp he
              · intro e
                have he := e.2
                obtain ⟨hna, z, hz, hgz⟩ := he
                have hz' : z = b := by
                  have hh : s(a, b) = s(z, a) := hgz
                  rw [Sym2.eq_iff] at hh
                  rcases hh with ⟨h, h'⟩ | ⟨h, h'⟩
                  · exact (hab h'.symm).elim
                  · exact h'.symm
                subst z
                obtain ⟨k, hek⟩ := Sym2.mem_iff_exists.mp hz
                have hka : k ≠ a := by
                  intro h
                  apply hna
                  rw [hek, h]
                  exact Sym2.mem_mk_right _ _
                have hkb : k ≠ b := by
                  intro h
                  apply e.1.2
                  rw [hek, h]
                  simp
                refine ⟨⟨k, hka, hkb⟩, ?_⟩
                apply Subtype.ext
                apply Subtype.ext
                exact hek.symm
            have hs := hsumSubtypeZero
              (fun e : KellyLossNetworks.Routing.Edge K =>
                KellyLossNetworks.Routing.OnDetour e a (edgeOf a b hab))
              (fun e => if KellyLossNetworks.Routing.OnDetour e a (edgeOf a b hab) then F e else 0)
              (fun e he => if_neg he)
            rw [← hs]
            calc
              _ = ∑ e : E, F e.1 := by
                apply Finset.sum_congr rfl
                intro e he
                exact if_pos e.2
              _ = ∑ k : J, F (v k).1 := (Fintype.sum_bijective v hv _ _ (fun _ => rfl)).symm
              _ = _ := rfl
          have hdetourNodeSum : ∀ K (a b : Fin K) (hab : a ≠ b)
              (F : KellyLossNetworks.Routing.Edge K → Fin K → ℝ),
              KellyLossNetworks.Routing.detourLoad F (edgeOf a b hab) =
                (∑ e, if KellyLossNetworks.Routing.OnDetour e a (edgeOf a b hab) then F e a else 0) +
                (∑ e, if KellyLossNetworks.Routing.OnDetour e b (edgeOf a b hab) then F e b else 0) := by
            intro K a b hab F
            unfold KellyLossNetworks.Routing.detourLoad
            rw [Finset.sum_comm]
            have hs : (∑ k, ∑ e, if KellyLossNetworks.Routing.OnDetour e k (edgeOf a b hab)
                then F e k else 0) =
                ∑ k ∈ ({a, b} : Finset (Fin K)), ∑ e,
                  if KellyLossNetworks.Routing.OnDetour e k (edgeOf a b hab) then F e k else 0 := by
              symm
              apply Finset.sum_subset (by simp)
              intro k hk hnot
              apply Finset.sum_eq_zero
              intro e he
              apply if_neg
              rintro ⟨hne, z, hz, heq⟩
              have hmem : k ∈ (edgeOf a b hab).1 := by rw [heq]; exact Sym2.mem_mk_right _ _
              apply hnot
              simpa only [Finset.mem_insert, Finset.mem_singleton, edgeOf, Sym2.mem_iff] using hmem
            rw [hs, Finset.sum_pair hab]
          have haimOfPairSums : ∀ K, 3 ≤ K → ∀ D : ℝ, 0 < D →
              ∀ n : KellyLossNetworks.Routing.Edge K → ℕ,
              (∀ (a b : Fin K) (hab : a ≠ b),
                ((K : ℝ)-2)*D ≤ ∑ k : {k : Fin K // k ≠ a ∧ k ≠ b},
                  max ((C : ℝ)-(n (edgeOf a k.1 k.2.1.symm) : ℝ)) 0 *
                    max ((C : ℝ)-(n (edgeOf b k.1 k.2.2.symm) : ℝ)) 0) →
              (∀ (a b : Fin K) (hab : a ≠ b),
                (∑ k : {k : Fin K // k ≠ a ∧ k ≠ b},
                  max ((n (edgeOf b k.1 k.2.2.symm) : ℝ)-C) 0 *
                    max ((C : ℝ)-(n (edgeOf a k.1 k.2.1.symm) : ℝ)) 0) ≤ ((K : ℝ)-2)*D/2) →
              RepackAim C n := by
            intro K hK D hD n hdem hspare
            have hK' : 2 < (K : ℝ) := by exact_mod_cast (show 2 < K by omega)
            have hden : 0 < ((K : ℝ)-2)*D := mul_pos (by linarith) hD
            let x : KellyLossNetworks.Routing.Edge K → ℝ := fun e => (n e : ℝ)
            let F := KellyLossNetworks.Routing.reserve C D x
            have hside : ∀ (a b : Fin K) (hab : a ≠ b),
                (∑ e, if KellyLossNetworks.Routing.OnDetour e a (edgeOf a b hab) then F e a else 0) ≤
                  max ((C : ℝ)-x (edgeOf a b hab)) 0 / 2 := by
              intro a b hab
              rw [hincidenceSum K a b hab (fun e => F e a)]
              have heq : (∑ k : {k : Fin K // k ≠ a ∧ k ≠ b},
                  F (edgeOf b k.1 k.2.2.symm) a) =
                  max ((C : ℝ)-x (edgeOf a b hab)) 0 / (((K : ℝ)-2)*D) *
                    ∑ k : {k : Fin K // k ≠ a ∧ k ≠ b},
                      max (x (edgeOf b k.1 k.2.2.symm)-C) 0 *
                        max ((C : ℝ)-x (edgeOf a k.1 k.2.1.symm)) 0 := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro k hk
                change KellyLossNetworks.Routing.reserve C D x (edgeOf b k.1 k.2.2.symm) a = _
                rw [hreserveFormula K b k.1 k.2.2.symm a hab k.2.1.symm x D]
                rw [← hedgeOfSymm K a b hab, ← hedgeOfSymm K a k.1 k.2.1.symm]
                ring
              rw [heq]
              calc
                _ ≤ (max ((C : ℝ)-x (edgeOf a b hab)) 0 / (((K : ℝ)-2)*D)) *
                    (((K : ℝ)-2)*D/2) :=
                  mul_le_mul_of_nonneg_left (hspare a b hab)
                    (div_nonneg (le_max_right _ _) hden.le)
                _ = _ := by field_simp [hD.ne', sub_ne_zero.mpr (ne_of_gt hK')] <;> ring
            apply haimOfReserve K hK D hD n
            · intro e he
              obtain ⟨⟨a, b⟩, hab⟩ := Sym2.mk_surjective e.1
              change s(a, b) = e.1 at hab
              have hne : a ≠ b := by simpa only [← hab, Sym2.mk_isDiag_iff] using e.2
              have heq : e = edgeOf a b hne := Subtype.ext hab.symm
              subst e
              rw [hreserveSumFormula K a b hne (fun e => (n e : ℝ)) D]
              have hx : 0 ≤ max (x (edgeOf a b hne)-C) 0 := le_max_right _ _
              have hh := mul_le_mul_of_nonneg_left (hdem a b hne)
                (div_nonneg hx hden.le)
              have hc : max (x (edgeOf a b hne)-C) 0 / (((K : ℝ)-2)*D) * (((K : ℝ)-2)*D) =
                  max (x (edgeOf a b hne)-C) 0 := div_mul_cancel₀ _ hden.ne'
              rw [hc] at hh
              exact (le_max_left _ _).trans hh
            · intro e he
              obtain ⟨⟨a, b⟩, hab⟩ := Sym2.mk_surjective e.1
              change s(a, b) = e.1 at hab
              have hne : a ≠ b := by simpa only [← hab, Sym2.mk_isDiag_iff] using e.2
              have heq : e = edgeOf a b hne := Subtype.ext hab.symm
              subst e
              have h1 := hside a b hne
              have h2 := hside b a hne.symm
              rw [← hedgeOfSymm K a b hne] at h2
              change KellyLossNetworks.Routing.detourLoad F (edgeOf a b hne) ≤ _
              rw [hdetourNodeSum K a b hne F]
              have hzero : max ((C : ℝ)-x (edgeOf a b hne)) 0 = C-x (edgeOf a b hne) :=
                max_eq_left (by dsimp [x]; linarith)
              calc
                _ ≤ max ((C : ℝ)-x (edgeOf a b hne)) 0 / 2 +
                    max ((C : ℝ)-x (edgeOf a b hne)) 0 / 2 := add_le_add h1 h2
                _ = _ := by rw [hzero]; dsimp only [x]; ring
          have hevalMean : ∀ K (μ : MeasureTheory.Measure ℕ) [MeasureTheory.IsProbabilityMeasure μ]
              (e : KellyLossNetworks.Routing.Edge K) (f : ℕ → ℝ),
              (∫ x : KellyLossNetworks.Routing.Edge K → ℕ, f (x e)
                ∂MeasureTheory.Measure.pi (fun _ : KellyLossNetworks.Routing.Edge K => μ)) =
                  ∫ n, f n ∂μ := by
            intro K μ _ e f
            have hm : Measurable f := measurable_of_countable _
            rw [← MeasureTheory.integral_map (by fun_prop : Measurable (Function.eval e)).aemeasurable
              hm.aestronglyMeasurable]
            rw [(MeasureTheory.measurePreserving_eval (fun _ : KellyLossNetworks.Routing.Edge K => μ) e).map_eq]
          have htwoEdgeMean : ∀ K (μ : MeasureTheory.Measure ℕ) [MeasureTheory.IsProbabilityMeasure μ]
              (e g : KellyLossNetworks.Routing.Edge K), e ≠ g → ∀ f h : ℕ → ℝ,
              (∫ x : KellyLossNetworks.Routing.Edge K → ℕ, f (x e) * h (x g)
                ∂MeasureTheory.Measure.pi (fun _ : KellyLossNetworks.Routing.Edge K => μ)) =
                  (∫ n, f n ∂μ) * ∫ n, h n ∂μ := by
            intro K μ _ e g heg f h
            let P := MeasureTheory.Measure.pi (fun _ : KellyLossNetworks.Routing.Edge K => μ)
            have hi : ProbabilityTheory.iIndepFun
                (fun e : KellyLossNetworks.Routing.Edge K => fun x : KellyLossNetworks.Routing.Edge K → ℕ => x e) P :=
              ProbabilityTheory.iIndepFun_pi (μ := fun _ : KellyLossNetworks.Routing.Edge K => μ)
                (X := fun _ n => n) (fun _ => measurable_id.aemeasurable)
            have hf : Measurable f := measurable_of_countable _
            have hh : Measurable h := measurable_of_countable _
            have hind : ProbabilityTheory.IndepFun (fun x => f (x e)) (fun x => h (x g)) P :=
              (hi.indepFun heg).comp hf hh
            rw [hind.integral_fun_mul_eq_mul_integral
              (by fun_prop : Measurable (fun x : KellyLossNetworks.Routing.Edge K → ℕ => f (x e))).aestronglyMeasurable
              (by fun_prop : Measurable (fun x : KellyLossNetworks.Routing.Edge K → ℕ => h (x g))).aestronglyMeasurable]
            rw [hevalMean K μ e f, hevalMean K μ g h]
          have hotherNodesCard : ∀ K (a b : Fin K), a ≠ b →
              Fintype.card {k : Fin K // k ≠ a ∧ k ≠ b} = K-2 := by
            intro K a b hab
            rw [Fintype.card_subtype]
            have hs : (Finset.univ.filter (fun k : Fin K => k ≠ a ∧ k ≠ b)) =
                Finset.univ \ {a,b} := by
              ext k
              simp
            rw [hs, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
              Finset.card_pair hab]
          have hpairObservableTail : ∀ K (a b : Fin K) (hab : a ≠ b)
              (μ : MeasureTheory.Measure ℕ) [MeasureTheory.IsProbabilityMeasure μ]
              (g : (Fin 2 → ℝ) → ℝ) (m L U ε : ℝ), Measurable g →
              0 < ((‖U-L‖₊ / 2)^2 : NNReal) → 0 ≤ ε →
              (∀ k : {k : Fin K // k ≠ a ∧ k ≠ b},
                (∫ x : KellyLossNetworks.Routing.Edge K → ℕ,
                  g (fun i => (x (if i = 0 then edgeOf a k.1 k.2.1.symm
                    else edgeOf b k.1 k.2.2.symm) : ℝ))
                  ∂MeasureTheory.Measure.pi (fun _ : KellyLossNetworks.Routing.Edge K => μ)) = m) →
              (∀ k : {k : Fin K // k ≠ a ∧ k ≠ b},
                ∀ᵐ x : KellyLossNetworks.Routing.Edge K → ℕ
                  ∂MeasureTheory.Measure.pi (fun _ : KellyLossNetworks.Routing.Edge K => μ),
                  g (fun i => (x (if i = 0 then edgeOf a k.1 k.2.1.symm
                    else edgeOf b k.1 k.2.2.symm) : ℝ)) ∈ Set.Icc L U) →
              (MeasureTheory.Measure.pi (fun _ : KellyLossNetworks.Routing.Edge K => μ)).real
                {x | ε * ((K-2 : ℕ) : ℝ) ≤
                  ∑ k : {k : Fin K // k ≠ a ∧ k ≠ b},
                    (g (fun i => (x (if i = 0 then edgeOf a k.1 k.2.1.symm
                      else edgeOf b k.1 k.2.2.symm) : ℝ))-m)} ≤
                Real.exp (-(ε^2/(2*((((‖U-L‖₊ / 2)^2 : NNReal) : ℝ)))) * ((K-2 : ℕ) : ℝ)) := by
            intro K a b hab μ _ g m L U ε hg hc hε hmean hbound
            let P := MeasureTheory.Measure.pi (fun _ : KellyLossNetworks.Routing.Edge K => μ)
            let J := {k : Fin K // k ≠ a ∧ k ≠ b}
            let Y : J → (KellyLossNetworks.Routing.Edge K → ℕ) → ℝ := fun k x =>
              g (fun i => (x (if i = 0 then edgeOf a k.1 k.2.1.symm
                else edgeOf b k.1 k.2.2.symm) : ℝ))
            have hi : ProbabilityTheory.iIndepFun Y P := hpairFunctionIndependent K a b hab μ g hg
            have hmY : ∀ k, Measurable (Y k) := fun k => hg.comp (by dsimp [Y]; fun_prop)
            have hs : ∀ k, ProbabilityTheory.HasSubgaussianMGF (fun x => Y k x-m)
                ((‖U-L‖₊ / 2)^2) P := by
              intro k
              have h := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (hmY k).aemeasurable (hbound k)
              have hmk : (∫ x, Y k x ∂P) = m := hmean k
              rw [hmk] at h
              exact h
            have hic : ProbabilityTheory.iIndepFun (fun k x => Y k x-m) P :=
              hi.comp (fun _ y => y-m) (fun _ => by fun_prop)
            have h := hsubGaussianTail P (fun k x => Y k x-m) ((‖U-L‖₊/2)^2) ε hc hε hic hs
            have hcardJ : Fintype.card J = K-2 := hotherNodesCard K a b hab
            simpa only [hcardJ] using h
          have hboundedRouting : ∀ (μ : MeasureTheory.Measure ℕ) [MeasureTheory.IsProbabilityMeasure μ]
              (M : ℝ), 1 ≤ M → (∀ᵐ n : ℕ ∂μ, (n : ℝ) ≤ M) →
              2 * (∫ n : ℕ, max ((n : ℝ)-C) 0 ∂μ) < (∫ n : ℕ, max ((C : ℝ)-n) 0 ∂μ) →
              Tendsto (fun K : ℕ => (MeasureTheory.Measure.pi
                (fun _ : KellyLossNetworks.Routing.Edge K => μ)).real {n | RepackAim C n}) atTop (𝓝 1) := by
            intro μ _ M hM hbound hslack
            let S : ℝ → ℝ := fun n => max ((C : ℝ)-n) 0
            let R : ℝ → ℝ := fun n => max (n-C) 0
            let H : ℝ := ∫ n : ℕ, S n ∂μ
            let G : ℝ := ∫ n : ℕ, R n ∂μ
            have hG : 0 ≤ G := MeasureTheory.integral_nonneg (fun n => le_max_right _ _)
            have hH : 0 < H := by change 2*G < H at hslack; linarith
            have hmul : 2*G*H < H^2 := by
              have h := mul_lt_mul_of_pos_right hslack hH
              change (2*G)*H < H*H at h
              nlinarith
            let D : ℝ := (2*G*H+H^2)/2
            have hD : 0 < D := by dsimp [D]; nlinarith
            let ε : ℝ := min (H^2-D) (D/2-G*H)
            have hε : 0 < ε := by dsimp [ε, D]; apply lt_min <;> nlinarith
            have hεY : ε ≤ H^2-D := min_le_left _ _
            have hεZ : ε ≤ D/2-G*H := min_le_right _ _
            have hC' : 0 < (C : ℝ) := by exact_mod_cast (show 0 < C by omega)
            let B : ℝ := (M+C+1)^2
            have hB : 0 < B := by dsimp [B]; positivity
            have hBC : (C : ℝ)^2 ≤ B := by dsimp [B]; nlinarith
            have hBM : M*C ≤ B := by dsimp [B]; nlinarith [sq_nonneg (M-(C : ℝ))]
            let c : NNReal := (‖B-(-B)‖₊/2)^2
            have hc : 0 < c := by
              have hn : 0 < ‖B-(-B)‖ := norm_pos_iff.mpr (by linarith)
              have hn' : (0 : NNReal) < ‖B-(-B)‖₊ := by exact_mod_cast hn
              dsimp only [c]
              positivity
            let A : ℝ := ε^2/(2*(c : ℝ))
            have hA : 0 < A := div_pos (sq_pos_of_pos hε) (by exact_mod_cast (show 0 < 2*c by positivity))
            let P (K : ℕ) := MeasureTheory.Measure.pi (fun _ : KellyLossNetworks.Routing.Edge K => μ)
            haveI hP : ∀ K, MeasureTheory.IsProbabilityMeasure (P K) := fun K => by dsimp [P]; infer_instance
            let J (K : ℕ) (a b : Fin K) := {k : Fin K // k ≠ a ∧ k ≠ b}
            let Y : ∀ K (a b : Fin K), J K a b → (KellyLossNetworks.Routing.Edge K → ℕ) → ℝ :=
              fun K a b k x => S (x (edgeOf a k.1 k.2.1.symm)) * S (x (edgeOf b k.1 k.2.2.symm))
            let Z : ∀ K (a b : Fin K), J K a b → (KellyLossNetworks.Routing.Edge K → ℕ) → ℝ :=
              fun K a b k x => R (x (edgeOf b k.1 k.2.2.symm)) * S (x (edgeOf a k.1 k.2.1.symm))
            have hmeanY : ∀ K (a b : Fin K), a ≠ b → ∀ k : J K a b,
                (∫ x, Y K a b k x ∂P K) = H^2 := by
              intro K a b hab k
              have he : edgeOf a k.1 k.2.1.symm ≠ edgeOf b k.1 k.2.2.symm := by
                intro h
                exact hab (Sym2.congr_left.mp (congrArg Subtype.val h))
              rw [htwoEdgeMean K μ _ _ he (fun n => S n) (fun n => S n)]
              ring
            have hmeanZ : ∀ K (a b : Fin K), a ≠ b → ∀ k : J K a b,
                (∫ x, Z K a b k x ∂P K) = G*H := by
              intro K a b hab k
              have he : edgeOf b k.1 k.2.2.symm ≠ edgeOf a k.1 k.2.1.symm := by
                intro h
                exact hab (Sym2.congr_left.mp (congrArg Subtype.val h)).symm
              exact htwoEdgeMean K μ _ _ he (fun n => R n) (fun n => S n)
            have hS : ∀ n : ℕ, 0 ≤ S n ∧ S n ≤ C := by
              intro n
              exact ⟨le_max_right _ _, max_le (by have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith) hC'.le⟩
            have hY : ∀ K (a b : Fin K) (k : J K a b) x, 0 ≤ Y K a b k x ∧ Y K a b k x ≤ B := by
              intro K a b k x
              have h1 := hS (x (edgeOf a k.1 k.2.1.symm))
              have h2 := hS (x (edgeOf b k.1 k.2.2.symm))
              exact ⟨mul_nonneg h1.1 h2.1,
                (mul_le_mul h1.2 h2.2 h2.1 hC'.le).trans (by simpa [pow_two] using hBC)⟩
            have hZ : ∀ K (a b : Fin K) (k : J K a b),
                ∀ᵐ x ∂P K, 0 ≤ Z K a b k x ∧ Z K a b k x ≤ B := by
              intro K a b k
              have h := (MeasureTheory.measurePreserving_eval
                (fun _ : KellyLossNetworks.Routing.Edge K => μ) (edgeOf b k.1 k.2.2.symm)).quasiMeasurePreserving.ae hbound
              filter_upwards [h] with x hx
              have h1 : 0 ≤ R (x (edgeOf b k.1 k.2.2.symm)) ∧
                  R (x (edgeOf b k.1 k.2.2.symm)) ≤ M := by
                refine ⟨le_max_right _ _, max_le ?_ (by linarith)⟩
                have hCnon : 0 ≤ (C : ℝ) := hC'.le
                linarith
              have h2 := hS (x (edgeOf a k.1 k.2.1.symm))
              exact ⟨mul_nonneg h1.1 h2.1, (mul_le_mul h1.2 h2.2 h2.1 (by linarith)).trans hBM⟩
            have htailY : ∀ K (a b : Fin K) (hab : a ≠ b),
                (P K).real {x | (∑ k : J K a b, Y K a b k x) < ((K-2 : ℕ) : ℝ)*D} ≤
                  Real.exp (-A*((K-2 : ℕ) : ℝ)) := by
              intro K a b hab
              have hm : ∀ k : J K a b, (∫ x, -Y K a b k x ∂P K) = -(H^2) := by
                intro k
                rw [MeasureTheory.integral_neg, hmeanY K a b hab k]
              have hb : ∀ k : J K a b, ∀ᵐ x ∂P K, -Y K a b k x ∈ Set.Icc (-B) B := by
                intro k
                exact MeasureTheory.ae_of_all _ (fun x => by obtain ⟨hl, hu⟩ := hY K a b k x; constructor <;> linarith)
              have ht := hpairObservableTail K a b hab μ
                (fun v => -(S (v 0)*S (v 1))) (-(H^2)) (-B) B ε (by dsimp [S]; fun_prop) hc hε.le hm hb
              apply le_trans ?_ ht
              refine MeasureTheory.measureReal_mono ?_ (MeasureTheory.measure_ne_top _ _)
              intro x hx
              change ε * ((K-2 : ℕ) : ℝ) ≤ ∑ k : J K a b, (-Y K a b k x-(-(H^2)))
              simp only [sub_neg_eq_add, Finset.sum_add_distrib, Finset.sum_neg_distrib,
                Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              have hcard : Fintype.card (J K a b) = K-2 := hotherNodesCard K a b hab
              rw [hcard]
              have hN : 0 ≤ ((K-2 : ℕ) : ℝ) := Nat.cast_nonneg _
              change (∑ k : J K a b, Y K a b k x) < ((K-2 : ℕ) : ℝ)*D at hx
              have hm := mul_le_mul_of_nonneg_left hεY hN
              nlinarith only [hx, hm]
            have htailZ : ∀ K (a b : Fin K) (hab : a ≠ b),
                (P K).real {x | ((K-2 : ℕ) : ℝ)*D/2 < ∑ k : J K a b, Z K a b k x} ≤
                  Real.exp (-A*((K-2 : ℕ) : ℝ)) := by
              intro K a b hab
              have hb : ∀ k : J K a b, ∀ᵐ x ∂P K, Z K a b k x ∈ Set.Icc (-B) B := by
                intro k
                filter_upwards [hZ K a b k] with x hx
                exact ⟨by linarith [hx.1], hx.2⟩
              have ht := hpairObservableTail K a b hab μ
                (fun v => R (v 1)*S (v 0)) (G*H) (-B) B ε (by dsimp [R, S]; fun_prop)
                hc hε.le (hmeanZ K a b hab) hb
              apply le_trans ?_ ht
              refine MeasureTheory.measureReal_mono ?_ (MeasureTheory.measure_ne_top _ _)
              intro x hx
              change ε * ((K-2 : ℕ) : ℝ) ≤ ∑ k : J K a b, (Z K a b k x-G*H)
              rw [Finset.sum_sub_distrib]
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              have hcard : Fintype.card (J K a b) = K-2 := hotherNodesCard K a b hab
              rw [hcard]
              have hN : 0 ≤ ((K-2 : ℕ) : ℝ) := Nat.cast_nonneg _
              change ((K-2 : ℕ) : ℝ)*D/2 < (∑ k : J K a b, Z K a b k x) at hx
              have hm := mul_le_mul_of_nonneg_left hεZ hN
              nlinarith only [hx, hm]
            have hbad : ∀ K, 3 ≤ K → (P K).real {n | ¬ RepackAim C n} ≤
                2*(K : ℝ)^2 * Real.exp (-A*((K-2 : ℕ) : ℝ)) := by
              intro K hK
              let T := {p : Fin K × Fin K // p.1 ≠ p.2}
              let Bad : T → Set (KellyLossNetworks.Routing.Edge K → ℕ) := fun p =>
                {x | (∑ k : J K p.1.1 p.1.2, Y K p.1.1 p.1.2 k x) < ((K-2 : ℕ) : ℝ)*D} ∪
                {x | ((K-2 : ℕ) : ℝ)*D/2 < ∑ k : J K p.1.1 p.1.2, Z K p.1.1 p.1.2 k x}
              have hs : {n | ¬ RepackAim C n} ⊆ ⋃ p : T, Bad p := by
                intro n hn
                by_contra hnot
                have hno : ∀ p : T, n ∉ Bad p := by simpa only [Set.mem_iUnion, not_exists] using hnot
                apply hn
                apply haimOfPairSums K hK D hD n
                · intro a b hab
                  have hh := (hno ⟨(a,b),hab⟩)
                  change ¬ (_ ∨ _) at hh
                  have hh0 : ¬ ((∑ k : J K a b, Y K a b k n) < ((K-2 : ℕ) : ℝ)*D) := (not_or.mp hh).1
                  have hh' := not_lt.mp hh0
                  simpa only [Nat.cast_sub (by omega : 2 ≤ K), Nat.cast_ofNat] using hh'
                · intro a b hab
                  have hh := (hno ⟨(a,b),hab⟩)
                  change ¬ (_ ∨ _) at hh
                  have hh0 : ¬ (((K-2 : ℕ) : ℝ)*D/2 < ∑ k : J K a b, Z K a b k n) := (not_or.mp hh).2
                  have hh' := not_lt.mp hh0
                  simpa only [Nat.cast_sub (by omega : 2 ≤ K), Nat.cast_ofNat] using hh'
              have hct : (Fintype.card T : ℝ) ≤ (K : ℝ)^2 := by
                have h := Fintype.card_subtype_le (fun p : Fin K × Fin K => p.1 ≠ p.2)
                simpa only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, pow_two] using
                  (show (Fintype.card T : ℝ) ≤ (Fintype.card (Fin K × Fin K) : ℝ) by exact_mod_cast h)
              calc
                _ ≤ (P K).real (⋃ p : T, Bad p) := MeasureTheory.measureReal_mono hs
                _ ≤ ∑ p : T, (P K).real (Bad p) := MeasureTheory.measureReal_iUnion_fintype_le _
                _ ≤ ∑ p : T, 2*Real.exp (-A*((K-2 : ℕ) : ℝ)) := by
                  apply Finset.sum_le_sum
                  intro p hp
                  exact (MeasureTheory.measureReal_union_le _ _).trans (by
                    have h1 := htailY K p.1.1 p.1.2 p.2
                    have h2 := htailZ K p.1.1 p.1.2 p.2
                    linarith)
                _ = (Fintype.card T : ℝ) * (2*Real.exp (-A*((K-2 : ℕ) : ℝ))) := by simp
                _ ≤ _ := by nlinarith [Real.exp_pos (-A*((K-2 : ℕ) : ℝ))]
            have hz : Tendsto (fun K : ℕ => (P K).real {n | ¬ RepackAim C n}) atTop (𝓝 0) := by
              apply squeeze_zero' (Filter.Eventually.of_forall (fun K => MeasureTheory.measureReal_nonneg))
                (Filter.eventually_atTop.mpr ⟨3, hbad⟩)
              have h := (hquadraticExponentialDecay A hA).const_mul 2
              simpa only [mul_zero, mul_assoc] using h
            have hcomp : ∀ K, (P K).real {n | RepackAim C n} = 1-(P K).real {n | ¬ RepackAim C n} := by
              intro K
              have hm : MeasurableSet {n : KellyLossNetworks.Routing.Edge K → ℕ | ¬ RepackAim C n} :=
                Set.Countable.measurableSet (Set.to_countable _)
              simpa only [MeasureTheory.probReal_univ, Set.compl_setOf, not_not] using
                (MeasureTheory.measureReal_compl (μ := P K) hm)
            have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub hz
            simp only [sub_zero] at ht
            exact ht.congr (fun K => (hcomp K).symm)
          have hweightedStrictCovariance : ∀ {ι : Type} [Fintype ι]
              (p f g : ι → ℝ), (∀ i, 0 ≤ p i) →
              (∀ i j, 0 ≤ (f i - f j) * (g i - g j)) →
              (∃ i j, 0 < p i ∧ 0 < p j ∧ 0 < (f i-f j)*(g i-g j)) →
              (∑ i, p i * f i) * (∑ i, p i * g i) <
                (∑ i, p i) * (∑ i, p i * f i * g i) := by
            intro ι _ p f g hp hfg hstrict
            have hsep (a b : ι → ℝ) : (∑ i, ∑ j, a i * b j) = (∑ i, a i) * ∑ j, b j := by
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro i hi
              rw [Finset.mul_sum]
            obtain ⟨i, j, hpi, hpj, hij⟩ := hstrict
            have hnon : 0 < ∑ i, ∑ j, p i * p j * ((f i-f j)*(g i-g j)) := by
              apply Finset.sum_pos' (fun i _ => Finset.sum_nonneg (fun j _ =>
                mul_nonneg (mul_nonneg (hp i) (hp j)) (hfg i j)))
              refine ⟨i, Finset.mem_univ _, ?_⟩
              apply Finset.sum_pos' (fun j _ => mul_nonneg (mul_nonneg (hp i) (hp j)) (hfg i j))
              exact ⟨j, Finset.mem_univ _, mul_pos (mul_pos hpi hpj) hij⟩
            have heq : (∑ i, ∑ j, p i * p j * ((f i-f j)*(g i-g j))) =
                2 * ((∑ i, p i) * (∑ i, p i*f i*g i) -
                  (∑ i, p i*f i)*(∑ i, p i*g i)) := by
              calc
                _ = (∑ i, ∑ j, ((p i*f i*g i)*p j - (p i*f i)*(p j*g j) -
                    (p i*g i)*(p j*f j) + p i*(p j*f j*g j))) := by
                  apply Finset.sum_congr rfl
                  intro i hi
                  apply Finset.sum_congr rfl
                  intro j hj
                  ring
                _ = _ := by
                  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
                  rw [hsep, hsep, hsep, hsep]
                  ring
            rw [heq] at hnon
            linarith
          have htiltedFiniteResource : thresholdHeight C nu ≠ ⊤ → ∀ r : ℝ, 0 < r → r < 1 →
              (∑ n ∈ Finset.range (C+thresholdS C nu+2),
                thresholdProb C (thresholdS C nu) nu (thresholdAlpha C nu) n * r^n *
                  ((n : ℝ)+max ((n : ℝ)-C) 0)) <
                (C : ℝ) * ∑ n ∈ Finset.range (C+thresholdS C nu+2),
                  thresholdProb C (thresholdS C nu) nu (thresholdAlpha C nu) n * r^n := by
            intro ht r hr hr1
            let s := thresholdS C nu
            let alpha := thresholdAlpha C nu
            let m := C+s+2
            let p : Fin m → ℝ := fun n => thresholdProb C s nu alpha n.val
            let f : Fin m → ℝ := fun n => (n.val : ℝ)+max ((n.val : ℝ)-C) 0
            let g : Fin m → ℝ := fun n => -(r^n.val)
            have hp : ∀ n, 0 ≤ p n := fun n => (hprob s alpha halpha.1).1 n.val
            have hm : (∑ n : Fin m, p n) = 1 := by
              dsimp only [p]
              rw [Fin.sum_univ_eq_sum_range]
              exact (hprob s alpha halpha.1).2
            have hf : (∑ n : Fin m, p n*f n) = C := by
              change (∑ n : Fin m, (fun k : ℕ => thresholdProb C s nu alpha k *
                ((k : ℝ)+max ((k : ℝ)-C) 0)) n.val) = C
              rw [Fin.sum_univ_eq_sum_range
                (fun k : ℕ => thresholdProb C s nu alpha k*((k : ℝ)+max ((k : ℝ)-C) 0)) m]
              exact hcriticalResource ht
            have hfg : ∀ i j, 0 ≤ (f i-f j)*(g i-g j) := by
              intro i j
              rcases le_total i.val j.val with hij | hij
              · have hreal : (i.val : ℝ) ≤ j.val := by exact_mod_cast hij
                apply mul_nonneg_of_nonpos_of_nonpos
                · exact sub_nonpos.mpr (add_le_add hreal (max_le_max (sub_le_sub_right hreal _) le_rfl))
                · exact sub_nonpos.mpr (neg_le_neg (pow_le_pow_of_le_one hr.le hr1.le hij))
              · have hreal : (j.val : ℝ) ≤ i.val := by exact_mod_cast hij
                apply mul_nonneg
                · exact sub_nonneg.mpr (add_le_add hreal (max_le_max (sub_le_sub_right hreal _) le_rfl))
                · exact sub_nonneg.mpr (neg_le_neg (pow_le_pow_of_le_one hr.le hr1.le hij))
            let i0 : Fin m := ⟨0, by dsimp [m]; omega⟩
            let i1 : Fin m := ⟨1, by dsimp [m]; omega⟩
            have hp0 : 0 < p i0 := by
              change 0 < thresholdProb C s nu alpha 0
              apply div_pos _ (hnormalizer s alpha halpha.1)
              simp [thresholdWeight]
            have hp1 : 0 < p i1 := by
              change 0 < thresholdProb C s nu alpha 1
              apply div_pos _ (hnormalizer s alpha halpha.1)
              have hle : 1 ≤ C+s := by omega
              simpa [thresholdWeight, hle] using hnu
            have hpos : 0 < (f i0-f i1)*(g i0-g i1) := by
              have hcpos : (1 : ℝ) ≤ C := by exact_mod_cast hC
              have hc0 : -(C : ℝ) ≤ 0 := by linarith
              have hc1 : (1 : ℝ)-C ≤ 0 := by linarith
              simp only [f, g, i0, i1, Nat.cast_zero, Nat.cast_one, zero_sub, zero_add,
                max_eq_right hc0, max_eq_right hc1, add_zero, pow_zero, pow_one]
              linarith
            have hc := hweightedStrictCovariance p f g hp hfg ⟨i0, i1, hp0, hp1, hpos⟩
            have hg : (∑ n : Fin m, p n*g n) = -(∑ n : Fin m, p n*r^n.val) := by
              simp only [g, mul_neg, Finset.sum_neg_distrib]
            have hfgsum : (∑ n : Fin m, p n*f n*g n) =
                -(∑ n : Fin m, p n*r^n.val*f n) := by
              rw [← Finset.sum_neg_distrib]
              apply Finset.sum_congr rfl
              intro n hn
              dsimp only [g]
              ring
            rw [hf, hm, hg, hfgsum, one_mul] at hc
            have hfin : (∑ n : Fin m, p n*r^n.val*f n) < C*(∑ n : Fin m, p n*r^n.val) := by
              linarith
            have heq1 : (∑ n : Fin m, p n*r^n.val*f n) =
                ∑ n ∈ Finset.range m, thresholdProb C s nu alpha n*r^n*((n : ℝ)+max ((n : ℝ)-C) 0) := by
              change (∑ n : Fin m, (fun k : ℕ => thresholdProb C s nu alpha k*r^k*
                ((k : ℝ)+max ((k : ℝ)-C) 0)) n.val) = _
              exact Fin.sum_univ_eq_sum_range
                (fun k : ℕ => thresholdProb C s nu alpha k*r^k*((k : ℝ)+max ((k : ℝ)-C) 0)) m
            have heq2 : (∑ n : Fin m, p n*r^n.val) =
                ∑ n ∈ Finset.range m, thresholdProb C s nu alpha n*r^n := by
              exact Fin.sum_univ_eq_sum_range (fun k : ℕ => thresholdProb C s nu alpha k*r^k) m
            rw [heq1, heq2] at hfin
            exact hfin
          have htiltedFiniteMassPos : ∀ r : ℝ, 0 ≤ r →
              0 < ∑ n ∈ Finset.range (C+thresholdS C nu+2),
                thresholdProb C (thresholdS C nu) nu (thresholdAlpha C nu) n*r^n := by
            intro r hr
            apply Finset.sum_pos'
            · intro n hn
              exact mul_nonneg ((hprob _ _ halpha.1).1 n) (pow_nonneg hr _)
            · refine ⟨0, by simp, ?_⟩
              simp only [pow_zero, mul_one]
              apply div_pos _ (hnormalizer _ _ halpha.1)
              simp [thresholdWeight]
          have htiltedFiniteMeanContinuous : ContinuousAt (fun r : ℝ =>
              (∑ n ∈ Finset.range (C+thresholdS C nu+2),
                thresholdProb C (thresholdS C nu) nu (thresholdAlpha C nu) n*r^n*(n : ℝ)) /
              (∑ n ∈ Finset.range (C+thresholdS C nu+2),
                thresholdProb C (thresholdS C nu) nu (thresholdAlpha C nu) n*r^n)) 1 := by
            apply ContinuousAt.div
            · fun_prop
            · fun_prop
            · exact (htiltedFiniteMassPos 1 (by norm_num)).ne'
          have htiltedFiniteSlack : thresholdHeight C nu ≠ ⊤ → ∀ r : ℝ, 0 < r → r < 1 →
              let Z := ∑ n ∈ Finset.range (C+thresholdS C nu+2),
                thresholdProb C (thresholdS C nu) nu (thresholdAlpha C nu) n*r^n
              (∑ n ∈ Finset.range (C+thresholdS C nu+2),
                (thresholdProb C (thresholdS C nu) nu (thresholdAlpha C nu) n*r^n/Z)*
                  max ((C : ℝ)-n) 0) >
                2*∑ n ∈ Finset.range (C+thresholdS C nu+2),
                  (thresholdProb C (thresholdS C nu) nu (thresholdAlpha C nu) n*r^n/Z)*
                    max ((n : ℝ)-C) 0 := by
            intro ht r hr hr1 Z
            let q : ℕ → ℝ := fun n => thresholdProb C (thresholdS C nu) nu (thresholdAlpha C nu) n*r^n/Z
            have hZ : 0 < Z := htiltedFiniteMassPos r hr.le
            have hmass : (∑ n ∈ Finset.range (C+thresholdS C nu+2), q n) = 1 := by
              dsimp only [q]
              rw [← Finset.sum_div, div_self hZ.ne']
            have hres : (∑ n ∈ Finset.range (C+thresholdS C nu+2), q n*((n : ℝ)+max ((n : ℝ)-C) 0)) < C := by
              dsimp only [q]
              simp only [div_mul_eq_mul_div, ← Finset.sum_div]
              exact (div_lt_iff₀ hZ).mpr (htiltedFiniteResource ht r hr hr1)
            have heq : (∑ n ∈ Finset.range (C+thresholdS C nu+2), q n*max ((C : ℝ)-n) 0) -
                  2*(∑ n ∈ Finset.range (C+thresholdS C nu+2), q n*max ((n : ℝ)-C) 0) =
                C - (∑ n ∈ Finset.range (C+thresholdS C nu+2), q n*((n : ℝ)+max ((n : ℝ)-C) 0)) := by
              calc
                _ = ∑ n ∈ Finset.range (C+thresholdS C nu+2),
                    q n*(max ((C : ℝ)-n) 0-2*max ((n : ℝ)-C) 0) := by
                  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
                  apply Finset.sum_congr rfl
                  intro n hn
                  ring
                _ = ∑ n ∈ Finset.range (C+thresholdS C nu+2),
                    q n*((C : ℝ)-((n : ℝ)+max ((n : ℝ)-C) 0)) := by
                  apply Finset.sum_congr rfl
                  intro n hn
                  congr 1
                  rcases le_total (C : ℝ) (n : ℝ) with h | h
                  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
                    ring
                  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
                    ring
                _ = _ := by
                  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmass, one_mul]
            change (∑ n ∈ Finset.range (C+thresholdS C nu+2), q n*max ((C : ℝ)-n) 0) >
                2*∑ n ∈ Finset.range (C+thresholdS C nu+2), q n*max ((n : ℝ)-C) 0
            linarith
          have hfiniteNatLaw : ∀ m : ℕ, ∀ q : Fin m → ℝ,
              (∀ i, 0 ≤ q i) → (∑ i, q i) = 1 →
              ∃ μ : MeasureTheory.Measure ℕ, MeasureTheory.IsProbabilityMeasure μ ∧
                (∀ᵐ n ∂μ, n < m) ∧ ∀ f : ℕ → ℝ,
                  (∫ n, f n ∂μ) = ∑ i : Fin m, q i*f i.val := by
            intro m q hq hmass
            have hmass' : (∑ i : Fin m, ENNReal.ofReal (q i)) = 1 := by
              rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hq i), hmass]
              norm_num
            let p : PMF (Fin m) := PMF.ofFintype (fun i => ENNReal.ofReal (q i)) hmass'
            let μ := p.toMeasure.map (fun i : Fin m => i.val)
            have hm : Measurable (fun i : Fin m => i.val) := measurable_of_countable _
            have hp : MeasureTheory.IsProbabilityMeasure μ :=
              MeasureTheory.Measure.isProbabilityMeasure_map hm.aemeasurable
            refine ⟨μ, hp, ?_, ?_⟩
            · apply (MeasureTheory.ae_map_iff hm.aemeasurable (Set.to_countable _).measurableSet).mpr
              exact MeasureTheory.ae_of_all _ (fun i => i.isLt)
            · intro f
              have hf : Measurable f := measurable_of_countable _
              rw [MeasureTheory.integral_map hm.aemeasurable hf.aestronglyMeasurable,
                PMF.integral_eq_sum]
              apply Finset.sum_congr rfl
              intro i hi
              simp only [p, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hq i), smul_eq_mul]
          have hfiniteTiltRouting : thresholdHeight C nu ≠ ⊤ → ∀ r : ℝ, 0 < r → r < 1 →
              let Z := ∑ n ∈ Finset.range (C+thresholdS C nu+2),
                thresholdProb C (thresholdS C nu) nu (thresholdAlpha C nu) n*r^n
              ∃ μ : MeasureTheory.Measure ℕ, MeasureTheory.IsProbabilityMeasure μ ∧
                (∀ f : ℕ → ℝ, (∫ n, f n ∂μ) =
                  ∑ n ∈ Finset.range (C+thresholdS C nu+2),
                    (thresholdProb C (thresholdS C nu) nu (thresholdAlpha C nu) n*r^n/Z)*f n) ∧
                Tendsto (fun K : ℕ => (MeasureTheory.Measure.pi
                  (fun _ : KellyLossNetworks.Routing.Edge K => μ)).real {n | RepackAim C n}) atTop (𝓝 1) := by
            intro ht r hr hr1 Z
            let m := C+thresholdS C nu+2
            let q : Fin m → ℝ := fun n => thresholdProb C (thresholdS C nu) nu
              (thresholdAlpha C nu) n.val*r^n.val/Z
            have hZ : 0 < Z := htiltedFiniteMassPos r hr.le
            have hq : ∀ n, 0 ≤ q n := fun n => div_nonneg
              (mul_nonneg ((hprob _ _ halpha.1).1 n.val) (pow_nonneg hr.le _)) hZ.le
            have hmass : (∑ n : Fin m, q n) = 1 := by
              change (∑ n : Fin m, (fun k : ℕ => thresholdProb C (thresholdS C nu) nu
                (thresholdAlpha C nu) k*r^k/Z) n.val) = 1
              rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => thresholdProb C (thresholdS C nu) nu
                (thresholdAlpha C nu) k*r^k/Z) m, ← Finset.sum_div]
              exact div_self hZ.ne'
            obtain ⟨μ, hμ, hbound, hint⟩ := hfiniteNatLaw m q hq hmass
            haveI := hμ
            have hint' : ∀ f : ℕ → ℝ, (∫ n, f n ∂μ) =
                ∑ n ∈ Finset.range m, (thresholdProb C (thresholdS C nu) nu
                  (thresholdAlpha C nu) n*r^n/Z)*f n := by
              intro f
              rw [hint f]
              exact Fin.sum_univ_eq_sum_range (fun k : ℕ => (thresholdProb C (thresholdS C nu) nu
                (thresholdAlpha C nu) k*r^k/Z)*f k) m
            refine ⟨μ, hμ, hint', ?_⟩
            apply hboundedRouting μ (m : ℝ)
            · exact_mod_cast (show 1 ≤ m by dsimp [m]; omega)
            · filter_upwards [hbound] with n hn
              exact_mod_cast (Nat.le_of_lt hn)
            · rw [hint', hint']
              exact htiltedFiniteSlack ht r hr hr1
          have hconditionalMeanConvergence : ∀ {ι : ℕ → Type} [∀ K, Fintype (ι K)]
              (p f : ∀ K, ι K → ℝ) (A : ∀ K, ι K → Prop) (B m : ℝ),
              (∀ K i, 0 ≤ p K i) → (∀ K, (∑ i, p K i) = 1) →
              (∀ K i, 0 ≤ f K i ∧ f K i ≤ B) →
              (∀ᶠ K in atTop, 0 < ∑ i, if A K i then p K i else 0) →
              Tendsto (fun K => ∑ i, if A K i then p K i else 0) atTop (𝓝 1) →
              Tendsto (fun K => ∑ i, p K i*f K i) atTop (𝓝 m) →
              Tendsto (fun K => (∑ i, if A K i then p K i*f K i else 0) /
                (∑ i, if A K i then p K i else 0)) atTop (𝓝 m) := by
            intro ι _ p f A B m hp hmass hf hpos hZ hmean
            let z : ℕ → ℝ := fun K => ∑ i, if A K i then p K i else 0
            let u : ℕ → ℝ := fun K => (∑ i, if A K i then p K i*f K i else 0)/z K
            let v : ℕ → ℝ := fun K => ∑ i, p K i*f K i
            have hb : ∀ᶠ K in atTop, |u K-v K| ≤ B*(1-z K) := by
              filter_upwards [hpos] with K hK
              exact hconditionalMeanBound (p K) (f K) (A K) B (hp K) (hmass K) (hf K) hK
            have hr : Tendsto (fun K => B*(1-z K)) atTop (𝓝 0) := by
              have h := (tendsto_const_nhds (x := B)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hZ)
              simpa only [sub_self, mul_zero] using h
            have he : Tendsto (fun K => |u K-v K|) atTop (𝓝 0) :=
              squeeze_zero' (Filter.Eventually.of_forall (fun K => abs_nonneg _)) hb hr
            have he' : Tendsto (fun K => u K-v K) atTop (𝓝 0) := by
              rw [tendsto_zero_iff_abs_tendsto_zero]
              exact he
            have hmean' : Tendsto v atTop (𝓝 m) := hmean
            have h := he'.add hmean'
            simpa only [zero_add, sub_add_cancel] using h
          have hedgeCardGrow : ∀ K, 2 ≤ K → K - 1 ≤ Fintype.card (KellyLossNetworks.Routing.Edge K) := by
            intro K hK
            let φ : Fin (K-1) → KellyLossNetworks.Routing.Edge K := fun j =>
              ⟨s((⟨0, by omega⟩ : Fin K), (⟨j.val+1, by omega⟩ : Fin K)), by
                simp [Sym2.mk_isDiag_iff, Fin.ext_iff]⟩
            have hφ : Function.Injective φ := by
              intro i j h
              have h' := congrArg Subtype.val h
              simp only [φ, Sym2.eq_iff, Fin.ext_iff] at h'
              apply Fin.ext
              omega
            simpa using Fintype.card_le_of_injective φ hφ
          have hpiMass : ∀ (M : ℕ) (q : Fin M → ℝ), (∀ i, 0 ≤ q i) → (∑ i, q i) = 1 →
              ∃ μ : MeasureTheory.Measure ℕ, MeasureTheory.IsProbabilityMeasure μ ∧
                (∀ᵐ n ∂μ, n < M) ∧ (∀ f : ℕ → ℝ, (∫ n, f n ∂μ) = ∑ i : Fin M, q i*f i.val) ∧
                ∀ K (S : Set (KellyLossNetworks.Routing.Edge K → ℕ)),
                  (MeasureTheory.Measure.pi (fun _ : KellyLossNetworks.Routing.Edge K => μ)).real S =
                    ∑ y : KellyLossNetworks.Routing.Edge K → Fin M,
                      if (fun e => (y e).val) ∈ S then ∏ e, q (y e) else 0 := by
            intro M q hq hmass
            have hmass' : (∑ i : Fin M, ENNReal.ofReal (q i)) = 1 := by
              rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hq i), hmass]
              norm_num
            let p : PMF (Fin M) := PMF.ofFintype (fun i => ENNReal.ofReal (q i)) hmass'
            let μ := p.toMeasure.map (fun i : Fin M => i.val)
            have hm : Measurable (fun i : Fin M => i.val) := measurable_of_countable _
            have hp : MeasureTheory.IsProbabilityMeasure μ :=
              MeasureTheory.Measure.isProbabilityMeasure_map hm.aemeasurable
            refine ⟨μ, hp, ?_, ?_, ?_⟩
            · apply (MeasureTheory.ae_map_iff hm.aemeasurable (Set.to_countable _).measurableSet).mpr
              exact MeasureTheory.ae_of_all _ (fun i => i.isLt)
            · intro f
              have hf : Measurable f := measurable_of_countable _
              rw [MeasureTheory.integral_map hm.aemeasurable hf.aestronglyMeasurable,
                PMF.integral_eq_sum]
              apply Finset.sum_congr rfl
              intro i hi
              simp only [p, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hq i), smul_eq_mul]
            · intro K S
              have hpi : MeasureTheory.Measure.pi (fun _ : KellyLossNetworks.Routing.Edge K => μ) =
                  (MeasureTheory.Measure.pi (fun _ : KellyLossNetworks.Routing.Edge K => p.toMeasure)).map
                    (fun y e => (y e).val) :=
                (MeasureTheory.Measure.pi_map_pi (fun _ => hm.aemeasurable)).symm
              have hmeas : Measurable (fun (y : KellyLossNetworks.Routing.Edge K → Fin M) e => (y e).val) :=
                measurable_pi_lambda _ (fun e => hm.comp (measurable_pi_apply e))
              rw [MeasureTheory.measureReal_def, hpi,
                MeasureTheory.Measure.map_apply hmeas (Set.to_countable _).measurableSet]
              have hpre : (fun (y : KellyLossNetworks.Routing.Edge K → Fin M) e => (y e).val) ⁻¹' S =
                  ↑(Finset.univ.filter (fun y : KellyLossNetworks.Routing.Edge K → Fin M =>
                    (fun e => (y e).val) ∈ S)) := by
                ext y
                simp
              rw [hpre, ← MeasureTheory.sum_measure_singleton, ENNReal.toReal_sum, Finset.sum_filter]
              · apply Finset.sum_congr rfl
                intro y hy
                split_ifs
                · rw [MeasureTheory.Measure.pi_singleton, ENNReal.toReal_prod]
                  apply Finset.prod_congr rfl
                  intro e he
                  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
                  simp only [p, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hq _)]
                · rfl
              · intro y hy
                exact MeasureTheory.measure_ne_top _ _
          have hfiniteTiltLimit : thresholdHeight C nu ≠ ⊤ → ∀ r : ℝ, 0 < r → r < 1 →
              Tendsto (fun K : ℕ =>
                (∑ x : RepackState K C, canonicalNetworkWeight K x * r^(∑ e, (x.1 e).val) *
                    ((∑ e, (x.1 e).val : ℕ) : ℝ)) /
                  (∑ x : RepackState K C, canonicalNetworkWeight K x * r^(∑ e, (x.1 e).val)) /
                  (Fintype.card (KellyLossNetworks.Routing.Edge K) : ℝ)) atTop
                (𝓝 ((∑ n ∈ Finset.range (C+thresholdS C nu+2),
                  thresholdProb C (thresholdS C nu) nu (thresholdAlpha C nu) n*r^n*(n : ℝ)) /
                 (∑ n ∈ Finset.range (C+thresholdS C nu+2),
                  thresholdProb C (thresholdS C nu) nu (thresholdAlpha C nu) n*r^n))) := by
            intro ht r hr hr1
            let s := thresholdS C nu
            let α := thresholdAlpha C nu
            let M := C+s+2
            let Nrm : ℝ := ∑ k ∈ Finset.range M, thresholdWeight C s nu α k
            have hNrm : 0 < Nrm := hnormalizer s α halpha.1
            let Z : ℝ := ∑ n ∈ Finset.range M, thresholdProb C s nu α n*r^n
            have hZ : 0 < Z := htiltedFiniteMassPos r hr.le
            let q : Fin M → ℝ := fun i => thresholdProb C s nu α i.val * r^i.val / Z
            have hq : ∀ i, 0 ≤ q i := fun i =>
              div_nonneg (mul_nonneg ((hprob _ _ halpha.1).1 _) (pow_nonneg hr.le _)) hZ.le
            have hmass : (∑ i, q i) = 1 := by
              rw [← Finset.sum_div, div_eq_one_iff_eq hZ.ne']
              exact Fin.sum_univ_eq_sum_range (fun k => thresholdProb C s nu α k * r^k) M
            obtain ⟨μ, hμ, hbound, hint, hpiM⟩ := hpiMass M q hq hmass
            haveI := hμ
            have hint' : ∀ f : ℕ → ℝ, (∫ n, f n ∂μ) =
                ∑ n ∈ Finset.range M, (thresholdProb C s nu α n*r^n/Z)*f n := by
              intro f
              rw [hint f]
              exact Fin.sum_univ_eq_sum_range (fun k => (thresholdProb C s nu α k*r^k/Z)*f k) M
            have hroute : Tendsto (fun K : ℕ => (MeasureTheory.Measure.pi
                (fun _ : KellyLossNetworks.Routing.Edge K => μ)).real {n | RepackAim C n}) atTop (𝓝 1) := by
              apply hboundedRouting μ (M : ℝ)
              · exact_mod_cast (show 1 ≤ M by omega)
              · filter_upwards [hbound] with n hn
                exact_mod_cast hn.le
              · rw [hint', hint']
                exact htiltedFiniteSlack ht r hr hr1
            let P : ∀ K, (KellyLossNetworks.Routing.Edge K → Fin M) → ℝ := fun K y => ∏ e, q (y e)
            let A : ∀ K, (KellyLossNetworks.Routing.Edge K → Fin M) → Prop := fun K y =>
              RepackAim C (fun e => (y e).val)
            let f : ∀ K, (KellyLossNetworks.Routing.Edge K → Fin M) → ℝ := fun K y =>
              ((∑ e, (y e).val : ℕ) : ℝ) / (Fintype.card (KellyLossNetworks.Routing.Edge K) : ℝ)
            have hP : ∀ K y, 0 ≤ P K y := fun K y => Finset.prod_nonneg (fun e _ => hq _)
            have hPsum : ∀ K, (∑ y, P K y) = 1 := by
              intro K
              have h := (Fintype.prod_sum (fun (_ : KellyLossNetworks.Routing.Edge K) (i : Fin M) => q i)).symm
              rw [hmass, Finset.prod_const_one] at h
              exact h
            have hcoord : ∀ K (e : KellyLossNetworks.Routing.Edge K),
                (∑ y, P K y * ((y e).val : ℝ)) = ∑ i : Fin M, q i * (i.val : ℝ) := by
              intro K e
              have h := (Fintype.prod_sum (fun (g : KellyLossNetworks.Routing.Edge K) (i : Fin M) =>
                q i * (if g = e then (i.val : ℝ) else 1))).symm
              have hl : ∀ y : KellyLossNetworks.Routing.Edge K → Fin M,
                  (∏ g, q (y g) * (if g = e then ((y g).val : ℝ) else 1)) = P K y * ((y e).val : ℝ) := by
                intro y
                rw [Finset.prod_mul_distrib]
                congr 1
                rw [Finset.prod_ite_eq' Finset.univ e]
                simp
              have hr' : (∏ g : KellyLossNetworks.Routing.Edge K,
                  ∑ i : Fin M, q i * (if g = e then (i.val : ℝ) else 1)) = ∑ i : Fin M, q i * (i.val : ℝ) := by
                rw [Finset.prod_eq_single e]
                · simp
                · intro g _ hg
                  simp [hg, hmass]
                · simp
              rw [← hr', ← h]
              exact Finset.sum_congr rfl (fun y _ => (hl y).symm)
            let mr : ℝ := (∑ n ∈ Finset.range M, thresholdProb C s nu α n*r^n*(n : ℝ)) / Z
            have hqmean : (∑ i : Fin M, q i * (i.val : ℝ)) = mr := by
              dsimp only [mr]
              rw [Finset.sum_div]
              exact Fin.sum_univ_eq_sum_range (fun k => thresholdProb C s nu α k*r^k/Z*(k : ℝ)) M |>.trans
                (Finset.sum_congr rfl (fun k _ => by ring))
            have hmeanP : ∀ K, 2 ≤ K → (∑ y, P K y * f K y) = mr := by
              intro K hK
              have hE : (0 : ℝ) < Fintype.card (KellyLossNetworks.Routing.Edge K) := by
                exact_mod_cast hcard K hK
              have h1 : (∑ y, P K y * f K y) = (∑ e, ∑ y, P K y * ((y e).val : ℝ)) /
                  (Fintype.card (KellyLossNetworks.Routing.Edge K) : ℝ) := by
                rw [Finset.sum_comm, Finset.sum_div]
                apply Finset.sum_congr rfl
                intro y _
                simp only [f, Nat.cast_sum, Finset.mul_sum, mul_div_assoc', Finset.sum_div]
              rw [h1]
              simp only [hcoord, hqmean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              field_simp
            have hfb : ∀ K y, 0 ≤ f K y ∧ f K y ≤ (M : ℝ) := by
              intro K y
              refine ⟨by positivity, ?_⟩
              apply div_le_of_le_mul₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _)
              have h : ((∑ e, (y e).val : ℕ) : ℝ) ≤ ∑ _e : KellyLossNetworks.Routing.Edge K, (M : ℝ) := by
                push_cast
                exact Finset.sum_le_sum (fun e _ => by exact_mod_cast (y e).isLt.le)
              simpa [mul_comm] using h
            have hmassA : ∀ K, (∑ y, if A K y then P K y else 0) =
                (MeasureTheory.Measure.pi (fun _ : KellyLossNetworks.Routing.Edge K => μ)).real
                  {n | RepackAim C n} := by
              intro K
              rw [hpiM]
              rfl
            have hZA : Tendsto (fun K => ∑ y, if A K y then P K y else 0) atTop (𝓝 1) :=
              hroute.congr (fun K => (hmassA K).symm)
            have hposA : ∀ᶠ K in atTop, 0 < ∑ y, if A K y then P K y else 0 :=
              hZA.eventually (lt_mem_nhds one_pos)
            have hmeanT : Tendsto (fun K => ∑ y, P K y * f K y) atTop (𝓝 mr) :=
              tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨2, fun K hK => (hmeanP K hK).symm⟩)
            have hcond := hconditionalMeanConvergence (ι := fun K => KellyLossNetworks.Routing.Edge K → Fin M)
              P f A (M : ℝ) mr hP hPsum hfb hposA hZA hmeanT
            have htarget : mr = (∑ n ∈ Finset.range (C+thresholdS C nu+2),
                  thresholdProb C (thresholdS C nu) nu (thresholdAlpha C nu) n*r^n*(n : ℝ)) /
                 (∑ n ∈ Finset.range (C+thresholdS C nu+2),
                  thresholdProb C (thresholdS C nu) nu (thresholdAlpha C nu) n*r^n) := rfl
            rw [← htarget]
            apply hcond.congr'
            filter_upwards [Filter.eventually_ge_atTop (C+s+2)] with K hK
            have hK2 : 2 ≤ K := by omega
            have hEK := hedgeCardGrow K hK2
            let c : ℝ := (Nrm*Z)^(Fintype.card (KellyLossNetworks.Routing.Edge K))
            have hc : 0 < c := pow_pos (mul_pos hNrm hZ) _
            have hcw : ∀ n, canonicalWeight n = thresholdWeight C s nu α n := by
              intro n
              simp only [canonicalWeight, if_neg ht]
              rfl
            have hpt : ∀ (g : (KellyLossNetworks.Routing.Edge K → ℕ) → ℝ) (x : RepackState K C)
                (y : KellyLossNetworks.Routing.Edge K → Fin M), (∀ e, (y e).val = (x.1 e).val) →
                canonicalNetworkWeight K x * r^(∑ e, (x.1 e).val) * g (fun e => (x.1 e).val) =
                  c * (if A K y then P K y * g (fun e => (y e).val) else 0) := by
              intro g x y hxy
              have hfun : (fun e => (y e).val) = (fun e => (x.1 e).val) := funext hxy
              simp only [A, hfun]
              dsimp only [canonicalNetworkWeight]
              split_ifs with haim
              · have hcprod : c = ∏ _e : KellyLossNetworks.Routing.Edge K, (Nrm*Z) := by
                  rw [Finset.prod_const, Finset.card_univ]
                rw [hcprod]
                simp only [P]
                rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, ← mul_assoc]
                congr 1
                rw [← Finset.prod_mul_distrib]
                apply Finset.prod_congr rfl
                intro e _
                simp only [q, hcw, hxy, thresholdProb]
                change thresholdWeight C s nu α (x.1 e).val * r ^ (x.1 e).val =
                  Nrm * Z * (thresholdWeight C s nu α (x.1 e).val / Nrm * r ^ (x.1 e).val / Z)
                field_simp
              · simp
            have hlt : ∀ x : RepackState K C, canonicalNetworkWeight K x ≠ 0 → ∀ e, (x.1 e).val < M := by
              intro x hx e
              dsimp only [canonicalNetworkWeight] at hx
              split_ifs at hx with haim
              swap
              · exact absurd rfl hx
              rw [Finset.prod_ne_zero_iff] at hx
              have he := hx e (Finset.mem_univ _)
              rw [hcw] at he
              by_contra hge
              apply he
              have h1 : ¬ (x.1 e).val ≤ C+s := by omega
              have h2 : ¬ (x.1 e).val = C+s+1 := by omega
              simp only [thresholdWeight, if_neg h1, if_neg h2, zero_mul, zero_div]
            have hident : ∀ g : (KellyLossNetworks.Routing.Edge K → ℕ) → ℝ,
                (∑ x : RepackState K C, canonicalNetworkWeight K x * r^(∑ e, (x.1 e).val) *
                  g (fun e => (x.1 e).val)) =
                c * ∑ y, (if A K y then P K y * g (fun e => (y e).val) else 0) := by
              intro g
              rw [Finset.mul_sum]
              apply Finset.sum_bij_ne_zero (fun x _ hx => fun e => (⟨(x.1 e).val, hlt x (by
                intro h0; apply hx; rw [h0]; ring) e⟩ : Fin M))
              · intro x _ _
                exact Finset.mem_univ _
              · intro x1 _ _ x2 _ _ h
                apply Subtype.ext
                funext e
                have h2 := congrArg Fin.val (congrFun h e)
                exact Fin.ext h2
              · intro y _ hy
                have hA : A K y := by
                  by_contra hA
                  apply hy
                  simp [hA]
                have hbd : ∀ e, (y e).val < C * Fintype.card (KellyLossNetworks.Routing.Edge K) + 1 := by
                  intro e
                  have := (y e).isLt
                  have hC1 : Fintype.card (KellyLossNetworks.Routing.Edge K) ≤
                      C * Fintype.card (KellyLossNetworks.Routing.Edge K) := Nat.le_mul_of_pos_left _ (by omega)
                  omega
                let x : RepackState K C := ⟨fun e => ⟨(y e).val, hbd e⟩, haimFeasible K hK2 _ hA⟩
                have hxy : ∀ e, (y e).val = (x.1 e).val := fun e => rfl
                refine ⟨x, Finset.mem_univ _, ?_, ?_⟩
                · rw [hpt g x y hxy]
                  exact hy
                · funext e
                  rfl
              · intro x _ hx
                exact hpt g x _ (fun e => rfl)
            have hnum := hident (fun n => ((∑ e, n e : ℕ) : ℝ))
            have hden := hident (fun _ => 1)
            simp only [mul_one] at hden
            rw [hnum, hden]
            have hE : (0 : ℝ) < Fintype.card (KellyLossNetworks.Routing.Edge K) := by
              exact_mod_cast hcard K hK2
            rw [mul_div_mul_left _ _ hc.ne']
            have hs : (∑ y, if A K y then P K y * f K y else 0) =
                (∑ y, if A K y then P K y * ((∑ e, (y e).val : ℕ) : ℝ) else 0) /
                  (Fintype.card (KellyLossNetworks.Routing.Edge K) : ℝ) := by
              rw [Finset.sum_div]
              apply Finset.sum_congr rfl
              intro y _
              split_ifs
              · simp only [f]
                ring
              · simp
            rw [hs, div_div, div_div, mul_comm]
          have hpoissonSlack : thresholdHeight C nu = ⊤ → ∀ θ : ℝ, 0 < θ → θ < 1 →
              ∃ γ : ℝ, 0 < γ ∧ ∀ S : ℕ, C ≤ S →
                (∑ n ∈ Finset.range S, (θ*nu)^n/(Nat.factorial n : ℝ) *
                  ((n : ℝ) + max ((n : ℝ)-C) 0 - C)) ≤ -γ := by
            intro ht θ hθ hθ1
            let a : ℕ → ℝ := fun n => nu^n/(Nat.factorial n : ℝ) * ((n : ℝ) + max ((n : ℝ)-C) 0 - C)
            have hCpos : (1 : ℝ) ≤ C := by exact_mod_cast hC
            have hneg : ∀ n : ℕ, n < C → a n ≤ 0 := by
              intro n hn
              have hn' : (n : ℝ) < C := by exact_mod_cast hn
              have hm : max ((n : ℝ)-C) 0 = 0 := max_eq_right (by linarith)
              apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
              rw [hm]; linarith
            have hpos : ∀ n : ℕ, C ≤ n → 0 ≤ a n := by
              intro n hn
              have hn' : (C : ℝ) ≤ n := by exact_mod_cast hn
              apply mul_nonneg (by positivity)
              have := le_max_right ((n : ℝ)-C) 0
              linarith
            have hmono : ∀ S T : ℕ, C ≤ S → S ≤ T →
                (∑ n ∈ Finset.range S, a n) ≤ ∑ n ∈ Finset.range T, a n := by
              intro S T hS hST
              apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hST)
              intro n _ hn
              apply hpos
              simp only [Finset.mem_range, not_lt] at hn
              omega
            have hlarge : ∀ B : ℕ, ∃ s : ℕ, B ≤ s ∧ (∑ n ∈ Finset.range (C+s+1), a n) < 0 := by
              intro B
              have hlt : ENNReal.ofReal (B : ℝ) < thresholdHeight C nu := by
                rw [ht]; exact ENNReal.ofReal_lt_top
              unfold thresholdHeight at hlt
              obtain ⟨s, hs⟩ := lt_iSup_iff.mp hlt
              obtain ⟨alpha, hal⟩ := lt_iSup_iff.mp hs
              obtain ⟨hcond, hlt2⟩ := lt_iSup_iff.mp hal
              have hBs : (B : ℝ) < s + alpha := ((ENNReal.ofReal_lt_ofReal_iff'.mp hlt2).1)
              have hBs' : B ≤ s := by
                have : (B : ℝ) < s + 1 := by linarith [hcond.2.1]
                have : (B : ℝ) < ((s+1 : ℕ) : ℝ) := by push_cast; linarith
                have := (Nat.cast_lt (α := ℝ)).mp this
                omega
              refine ⟨s, hBs', ?_⟩
              have hslack := hcond.2.2
              have hid : ∀ n : ℕ, max ((C : ℝ)-n) 0 - 2*max ((n : ℝ)-C) 0 =
                  (C : ℝ) - ((n : ℝ) + max ((n : ℝ)-C) 0) := by
                intro n
                by_cases h : (C : ℝ) ≤ n
                · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
                · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
              have hdiff : thresholdSpare C s nu alpha - 2*thresholdExcess C s nu alpha =
                  (∑ n ∈ Finset.range (C+s+2), thresholdWeight C s nu alpha n *
                    ((C : ℝ) - ((n : ℝ) + max ((n : ℝ)-C) 0))) /
                  (∑ k ∈ Finset.range (C+s+2), thresholdWeight C s nu alpha k) := by
                unfold thresholdSpare thresholdExcess thresholdProb
                rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
                apply Finset.sum_congr rfl
                intro n _
                rw [← hid n]
                ring
              have hN := hnormalizer s alpha hcond.1
              have hW : 0 < ∑ n ∈ Finset.range (C+s+2), thresholdWeight C s nu alpha n *
                    ((C : ℝ) - ((n : ℝ) + max ((n : ℝ)-C) 0)) := by
                have h0 : 0 < thresholdSpare C s nu alpha - 2*thresholdExcess C s nu alpha := by
                  linarith
                rw [hdiff] at h0
                exact (div_pos_iff_of_pos_right hN).mp h0
              have hsplit : (∑ n ∈ Finset.range (C+s+2), thresholdWeight C s nu alpha n *
                    ((C : ℝ) - ((n : ℝ) + max ((n : ℝ)-C) 0))) =
                  -(∑ n ∈ Finset.range (C+s+1), a n) - alpha * a (C+s+1) := by
                rw [show C+s+2 = (C+s+1)+1 by ring, Finset.sum_range_succ]
                have hlast : thresholdWeight C s nu alpha (C+s+1) = alpha * (nu^(C+s+1) /
                    (Nat.factorial (C+s+1) : ℝ)) := by
                  simp only [thresholdWeight, show ¬ (C+s+1 ≤ C+s) by omega, if_false, if_true]
                  ring
                rw [hlast]
                have hrest : (∑ n ∈ Finset.range (C+s+1), thresholdWeight C s nu alpha n *
                    ((C : ℝ) - ((n : ℝ) + max ((n : ℝ)-C) 0))) = -(∑ n ∈ Finset.range (C+s+1), a n) := by
                  rw [← Finset.sum_neg_distrib]
                  apply Finset.sum_congr rfl
                  intro n hn
                  have hle : n ≤ C+s := by simp only [Finset.mem_range] at hn; omega
                  simp only [thresholdWeight, if_pos hle, one_mul, a]
                  ring
                rw [hrest]
                simp only [a]
                ring
              have hal0 : 0 ≤ alpha * a (C+s+1) := mul_nonneg hcond.1 (hpos _ (by omega))
              linarith
            have hpart : ∀ S : ℕ, C ≤ S → (∑ n ∈ Finset.range S, a n) ≤ 0 := by
              intro S hS
              obtain ⟨s, hs, hneg'⟩ := hlarge S
              exact (hmono S (C+s+1) hS (by omega)).trans hneg'.le
            have hθC : θ^C < 1 := pow_lt_one₀ hθ.le hθ1 (by omega)
            refine ⟨(1 - θ^C) * C, mul_pos (by linarith) (by linarith), ?_⟩
            intro S hS
            have hterm : ∀ n : ℕ, (θ*nu)^n/(Nat.factorial n : ℝ) *
                ((n : ℝ) + max ((n : ℝ)-C) 0 - C) = θ^C * a n + (θ^n - θ^C) * a n := by
              intro n
              simp only [a]
              rw [mul_pow]
              ring
            simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
            have hd : ∀ n : ℕ, (θ^n - θ^C) * a n ≤ 0 := by
              intro n
              rcases lt_or_ge n C with h | h
              · apply mul_nonpos_of_nonneg_of_nonpos _ (hneg n h)
                have := pow_le_pow_of_le_one hθ.le hθ1.le h.le
                linarith
              · apply mul_nonpos_of_nonpos_of_nonneg _ (hpos n h)
                have := pow_le_pow_of_le_one hθ.le hθ1.le h
                linarith
            have h0mem : 0 ∈ Finset.range S := Finset.mem_range.mpr (by omega)
            have hsplit0 : (∑ n ∈ Finset.range S, (θ^n - θ^C) * a n) =
                (θ^0 - θ^C) * a 0 + ∑ n ∈ (Finset.range S).erase 0, (θ^n - θ^C) * a n :=
              (Finset.add_sum_erase _ (fun n => (θ^n - θ^C) * a n) h0mem).symm
            rw [hsplit0]
            have hrest : (∑ n ∈ (Finset.range S).erase 0, (θ^n - θ^C) * a n) ≤ 0 :=
              Finset.sum_nonpos (fun n _ => hd n)
            have ha0 : a 0 = -(C : ℝ) := by simp [a]
            have hp := hpart S hS
            have hm : θ^C * (∑ n ∈ Finset.range S, a n) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hθ.le _) hp
            rw [ha0, pow_zero]
            linarith
          have hunboundedRouting : ∀ (μ : MeasureTheory.Measure ℕ) [MeasureTheory.IsProbabilityMeasure μ],
              MeasureTheory.Integrable (fun n : ℕ => Real.exp (n : ℝ)) μ →
              2 * (∫ n : ℕ, max ((n : ℝ)-C) 0 ∂μ) < (∫ n : ℕ, max ((C : ℝ)-n) 0 ∂μ) →
              Tendsto (fun K : ℕ => (MeasureTheory.Measure.pi
                (fun _ : KellyLossNetworks.Routing.Edge K => μ)).real {n | RepackAim C n}) atTop (𝓝 1) := by
            intro μ _ hexp hslack
            let S : ℝ → ℝ := fun n => max ((C : ℝ)-n) 0
            let R : ℝ → ℝ := fun n => max (n-C) 0
            let H : ℝ := ∫ n : ℕ, S n ∂μ
            let G : ℝ := ∫ n : ℕ, R n ∂μ
            have hG : 0 ≤ G := MeasureTheory.integral_nonneg (fun n => le_max_right _ _)
            have hH : 0 < H := by change 2*G < H at hslack; linarith
            have hmul : 2*G*H < H^2 := by
              have h := mul_lt_mul_of_pos_right hslack hH
              change (2*G)*H < H*H at h
              nlinarith
            let D : ℝ := (2*G*H+H^2)/2
            have hD : 0 < D := by dsimp [D]; nlinarith
            have hgap : 0 < D/2-G*H := by dsimp [D]; nlinarith
            let η : ℝ := (D/2-G*H)/2
            have hηdef : η = (D/2-G*H)/2 := rfl
            have hη : 0 < η := half_pos hgap
            let ε : ℝ := min (H^2-D) η
            have hε : 0 < ε := lt_min (by dsimp [D]; nlinarith) hη
            have hεY : ε ≤ H^2-D := min_le_left _ _
            have hεZ : ε ≤ η := min_le_right _ _
            have hC' : 0 < (C : ℝ) := by exact_mod_cast (show 0 < C by omega)
            let κ : ℝ := η/(2*C)
            have hκ : 0 < κ := div_pos hη (by positivity)
            have hmgfLim : Tendsto (fun N : ℕ => ∫ n : ℕ, Real.exp (max ((n : ℝ)-C-N) 0) ∂μ) atTop
                (𝓝 (∫ n : ℕ, (1 : ℝ) ∂μ)) := by
              apply MeasureTheory.tendsto_integral_of_dominated_convergence (fun n : ℕ => Real.exp (n : ℝ))
              · intro N
                exact (measurable_of_countable _).aestronglyMeasurable
              · exact hexp
              · intro N
                refine MeasureTheory.ae_of_all _ (fun n => ?_)
                rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
                apply Real.exp_le_exp.mpr
                apply max_le _ (Nat.cast_nonneg n)
                have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
                linarith
              · refine MeasureTheory.ae_of_all _ (fun n => ?_)
                apply tendsto_const_nhds.congr'
                filter_upwards [Filter.eventually_ge_atTop n] with N hN
                have hNn : (n : ℝ) ≤ N := by exact_mod_cast hN
                rw [max_eq_right (by linarith), Real.exp_zero]
            have h1 : (∫ n : ℕ, (1 : ℝ) ∂μ) = 1 := by simp
            rw [h1] at hmgfLim
            obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp
              (hmgfLim.eventually (gt_mem_nhds (Real.one_lt_exp_iff.mpr hκ)))
            let N : ℝ := N0
            have hN : 0 ≤ N := Nat.cast_nonneg _
            let m1 : ℝ := ∫ n : ℕ, Real.exp (max ((n : ℝ)-C-N) 0) ∂μ
            have hm1 : m1 < Real.exp κ := hN0 N0 le_rfl
            have hm10 : 0 ≤ m1 := MeasureTheory.integral_nonneg (fun n => (Real.exp_pos _).le)
            let B : ℝ := (N+C+1)^2
            have hB : 0 < B := by dsimp [B]; positivity
            have hBC : (C : ℝ)^2 ≤ B := by dsimp [B]; nlinarith
            have hBM : N*C ≤ B := by dsimp [B]; nlinarith [sq_nonneg (N-(C : ℝ))]
            let c : NNReal := (‖B-(-B)‖₊/2)^2
            have hc : 0 < c := by
              have hn : 0 < ‖B-(-B)‖ := norm_pos_iff.mpr (by linarith)
              have hn' : (0 : NNReal) < ‖B-(-B)‖₊ := by exact_mod_cast hn
              dsimp only [c]
              positivity
            let A : ℝ := ε^2/(2*(c : ℝ))
            have hA : 0 < A := div_pos (sq_pos_of_pos hε) (by exact_mod_cast (show 0 < 2*c by positivity))
            let Af : ℝ := min A κ
            have hAf : 0 < Af := lt_min hA hκ
            let P (K : ℕ) := MeasureTheory.Measure.pi (fun _ : KellyLossNetworks.Routing.Edge K => μ)
            haveI hP : ∀ K, MeasureTheory.IsProbabilityMeasure (P K) := fun K => by dsimp [P]; infer_instance
            let J (K : ℕ) (a b : Fin K) := {k : Fin K // k ≠ a ∧ k ≠ b}
            let Y : ∀ K (a b : Fin K), J K a b → (KellyLossNetworks.Routing.Edge K → ℕ) → ℝ :=
              fun K a b k x => S (x (edgeOf a k.1 k.2.1.symm)) * S (x (edgeOf b k.1 k.2.2.symm))
            let Z : ∀ K (a b : Fin K), J K a b → (KellyLossNetworks.Routing.Edge K → ℕ) → ℝ :=
              fun K a b k x => R (x (edgeOf b k.1 k.2.2.symm)) * S (x (edgeOf a k.1 k.2.1.symm))
            let Z' : ∀ K (a b : Fin K), J K a b → (KellyLossNetworks.Routing.Edge K → ℕ) → ℝ :=
              fun K a b k x => min (R (x (edgeOf b k.1 k.2.2.symm))) N * S (x (edgeOf a k.1 k.2.1.symm))
            let V : ∀ K (a b : Fin K), J K a b → (KellyLossNetworks.Routing.Edge K → ℕ) → ℝ :=
              fun K a b k x => max ((x (edgeOf b k.1 k.2.2.symm) : ℝ)-C-N) 0
            let G' : ℝ := ∫ n : ℕ, min (R n) N ∂μ
            have hRint : MeasureTheory.Integrable (fun n : ℕ => R n) μ := by
              refine hexp.mono' (measurable_of_countable _).aestronglyMeasurable
                (MeasureTheory.ae_of_all _ (fun n => ?_))
              have h0 : 0 ≤ R n := le_max_right _ _
              rw [Real.norm_eq_abs, abs_of_nonneg h0]
              have h2 := Real.add_one_le_exp (n : ℝ)
              apply max_le _ (Real.exp_pos _).le
              linarith
            have hG'G : G' ≤ G := by
              apply MeasureTheory.integral_mono_of_nonneg
              · exact MeasureTheory.ae_of_all _ (fun n => le_min (le_max_right _ _) hN)
              · exact hRint
              · exact MeasureTheory.ae_of_all _ (fun n => min_le_left _ _)
            have hmeanY : ∀ K (a b : Fin K), a ≠ b → ∀ k : J K a b,
                (∫ x, Y K a b k x ∂P K) = H^2 := by
              intro K a b hab k
              have he : edgeOf a k.1 k.2.1.symm ≠ edgeOf b k.1 k.2.2.symm := by
                intro h
                exact hab (Sym2.congr_left.mp (congrArg Subtype.val h))
              rw [htwoEdgeMean K μ _ _ he (fun n => S n) (fun n => S n)]
              ring
            have hmeanZ : ∀ K (a b : Fin K), a ≠ b → ∀ k : J K a b,
                (∫ x, Z' K a b k x ∂P K) = G'*H := by
              intro K a b hab k
              have he : edgeOf b k.1 k.2.2.symm ≠ edgeOf a k.1 k.2.1.symm := by
                intro h
                exact hab (Sym2.congr_left.mp (congrArg Subtype.val h)).symm
              exact htwoEdgeMean K μ _ _ he (fun n => min (R n) N) (fun n => S n)
            have hS : ∀ n : ℕ, 0 ≤ S n ∧ S n ≤ C := by
              intro n
              exact ⟨le_max_right _ _, max_le (by have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith) hC'.le⟩
            have hY : ∀ K (a b : Fin K) (k : J K a b) x, 0 ≤ Y K a b k x ∧ Y K a b k x ≤ B := by
              intro K a b k x
              have h1 := hS (x (edgeOf a k.1 k.2.1.symm))
              have h2 := hS (x (edgeOf b k.1 k.2.2.symm))
              exact ⟨mul_nonneg h1.1 h2.1,
                (mul_le_mul h1.2 h2.2 h2.1 hC'.le).trans (by simpa [pow_two] using hBC)⟩
            have hZ : ∀ K (a b : Fin K) (k : J K a b) x, 0 ≤ Z' K a b k x ∧ Z' K a b k x ≤ B := by
              intro K a b k x
              have h1 : 0 ≤ min (R (x (edgeOf b k.1 k.2.2.symm))) N ∧
                  min (R (x (edgeOf b k.1 k.2.2.symm))) N ≤ N :=
                ⟨le_min (le_max_right _ _) hN, min_le_right _ _⟩
              have h2 := hS (x (edgeOf a k.1 k.2.1.symm))
              exact ⟨mul_nonneg h1.1 h2.1, (mul_le_mul h1.2 h2.2 h2.1 hN).trans hBM⟩
            have hpt : ∀ u v : ℝ, 0 ≤ v → R u * S v ≤ min (R u) N * S v + C * max (u-C-N) 0 := by
              intro u v hv
              have hS0 : 0 ≤ S v := le_max_right _ _
              have hSC : S v ≤ C := max_le (by linarith) hC'.le
              rcases le_total (R u) N with h | h
              · rw [min_eq_left h]
                have : 0 ≤ (C : ℝ) * max (u-C-N) 0 := mul_nonneg hC'.le (le_max_right _ _)
                linarith
              · rw [min_eq_right h]
                rcases le_total (u - C) 0 with h' | h'
                · have hR0 : R u = 0 := max_eq_right h'
                  rw [hR0, zero_mul]
                  exact add_nonneg (mul_nonneg hN hS0) (mul_nonneg hC'.le (le_max_right _ _))
                have hR : R u = u - C := max_eq_left h'
                have hm : max (u-C-N) 0 = u-C-N := max_eq_left (by linarith)
                rw [hm]
                have hk : 0 ≤ u - C - N := by linarith
                have : (u-C-N) * S v ≤ (u-C-N) * C := mul_le_mul_of_nonneg_left hSC hk
                calc R u * S v = N * S v + (u-C-N) * S v := by rw [hR]; ring
                  _ ≤ N * S v + (u-C-N) * C := by linarith
                  _ = _ := by ring
            have htailY : ∀ K (a b : Fin K) (hab : a ≠ b),
                (P K).real {x | (∑ k : J K a b, Y K a b k x) < ((K-2 : ℕ) : ℝ)*D} ≤
                  Real.exp (-A*((K-2 : ℕ) : ℝ)) := by
              intro K a b hab
              have hm : ∀ k : J K a b, (∫ x, -Y K a b k x ∂P K) = -(H^2) := by
                intro k
                rw [MeasureTheory.integral_neg, hmeanY K a b hab k]
              have hb : ∀ k : J K a b, ∀ᵐ x ∂P K, -Y K a b k x ∈ Set.Icc (-B) B := by
                intro k
                exact MeasureTheory.ae_of_all _ (fun x => by obtain ⟨hl, hu⟩ := hY K a b k x; constructor <;> linarith)
              have ht := hpairObservableTail K a b hab μ
                (fun v => -(S (v 0)*S (v 1))) (-(H^2)) (-B) B ε (by dsimp [S]; fun_prop) hc hε.le hm hb
              apply le_trans ?_ ht
              refine MeasureTheory.measureReal_mono ?_ (MeasureTheory.measure_ne_top _ _)
              intro x hx
              change ε * ((K-2 : ℕ) : ℝ) ≤ ∑ k : J K a b, (-Y K a b k x-(-(H^2)))
              simp only [sub_neg_eq_add, Finset.sum_add_distrib, Finset.sum_neg_distrib,
                Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              have hcard : Fintype.card (J K a b) = K-2 := hotherNodesCard K a b hab
              rw [hcard]
              have hN : 0 ≤ ((K-2 : ℕ) : ℝ) := Nat.cast_nonneg _
              change (∑ k : J K a b, Y K a b k x) < ((K-2 : ℕ) : ℝ)*D at hx
              have hm := mul_le_mul_of_nonneg_left hεY hN
              nlinarith only [hx, hm]
            have htailZ : ∀ K (a b : Fin K) (hab : a ≠ b),
                (P K).real {x | ((K-2 : ℕ) : ℝ)*(D/2-η) < ∑ k : J K a b, Z' K a b k x} ≤
                  Real.exp (-A*((K-2 : ℕ) : ℝ)) := by
              intro K a b hab
              have hb : ∀ k : J K a b, ∀ᵐ x ∂P K, Z' K a b k x ∈ Set.Icc (-B) B := by
                intro k
                exact MeasureTheory.ae_of_all _ (fun x => ⟨by linarith [(hZ K a b k x).1], (hZ K a b k x).2⟩)
              have ht := hpairObservableTail K a b hab μ
                (fun v => min (R (v 1)) N * S (v 0)) (G'*H) (-B) B ε (by dsimp [R, S]; fun_prop)
                hc hε.le (hmeanZ K a b hab) hb
              apply le_trans ?_ ht
              refine MeasureTheory.measureReal_mono ?_ (MeasureTheory.measure_ne_top _ _)
              intro x hx
              change ε * ((K-2 : ℕ) : ℝ) ≤ ∑ k : J K a b, (Z' K a b k x-G'*H)
              rw [Finset.sum_sub_distrib]
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              have hcard : Fintype.card (J K a b) = K-2 := hotherNodesCard K a b hab
              rw [hcard]
              have hN : 0 ≤ ((K-2 : ℕ) : ℝ) := Nat.cast_nonneg _
              change ((K-2 : ℕ) : ℝ)*(D/2-η) < (∑ k : J K a b, Z' K a b k x) at hx
              have hGH : G'*H ≤ G*H := mul_le_mul_of_nonneg_right hG'G hH.le
              have hdiff : 0 ≤ D/2-η-G'*H-ε := by linarith
              have hm := mul_nonneg hN hdiff
              nlinarith only [hx, hm]
            have hVint : ∀ K (e : KellyLossNetworks.Routing.Edge K),
                MeasureTheory.Integrable (fun x : KellyLossNetworks.Routing.Edge K → ℕ =>
                  Real.exp (1 * max ((x e : ℝ)-C-N) 0)) (P K) := by
              intro K e
              have hμi : MeasureTheory.Integrable (fun n : ℕ => Real.exp (1 * max ((n : ℝ)-C-N) 0)) μ := by
                refine hexp.mono' (measurable_of_countable _).aestronglyMeasurable
                  (MeasureTheory.ae_of_all _ (fun n => ?_))
                rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul]
                apply Real.exp_le_exp.mpr
                apply max_le _ (Nat.cast_nonneg n)
                linarith
              exact (MeasureTheory.measurePreserving_eval
                (fun _ : KellyLossNetworks.Routing.Edge K => μ) e).integrable_comp_of_integrable hμi
            have htailV : ∀ K (a b : Fin K) (hab : a ≠ b),
                (P K).real {x | ((K-2 : ℕ) : ℝ)*η/C ≤ ∑ k : J K a b, V K a b k x} ≤
                  Real.exp (-κ*((K-2 : ℕ) : ℝ)) := by
              intro K a b hab
              have hi0 := hpairFunctionIndependent K a b hab μ (fun v => max (v 1-C-N) 0) (by fun_prop)
              have hi : ProbabilityTheory.iIndepFun (V K a b) (P K) := by
                convert hi0 using 1
                funext k x
                simp [V]
              have hmV : ∀ k, Measurable (V K a b k) := fun k =>
                (measurable_of_countable (fun n : ℕ => max ((n : ℝ)-C-N) 0)).comp (measurable_pi_apply _)
              have hint : MeasureTheory.Integrable
                  (fun x => Real.exp (1 * (∑ k : J K a b, V K a b k) x)) (P K) :=
                hi.integrable_exp_mul_sum hmV (fun k _ => hVint K _)
              have hch := ProbabilityTheory.measure_ge_le_exp_mul_mgf (μ := P K)
                (X := ∑ k : J K a b, V K a b k) (t := 1) (((K-2 : ℕ) : ℝ)*η/C) zero_le_one hint
              rw [hi.mgf_sum hmV] at hch
              have hmgf : ∀ k : J K a b, ProbabilityTheory.mgf (V K a b k) (P K) 1 = m1 := by
                intro k
                simp only [ProbabilityTheory.mgf, one_mul]
                exact hevalMean K μ _ (fun n => Real.exp (max ((n : ℝ)-C-N) 0))
              have hcard : Fintype.card (J K a b) = K-2 := hotherNodesCard K a b hab
              simp only [hmgf, Finset.prod_const, Finset.card_univ, hcard, Finset.sum_apply] at hch
              refine hch.trans ?_
              have hpow : m1^(K-2) ≤ (Real.exp κ)^(K-2) := pow_le_pow_left₀ hm10 hm1.le _
              rw [← Real.exp_nat_mul] at hpow
              calc Real.exp (-1 * (((K-2 : ℕ) : ℝ)*η/C)) * m1^(K-2)
                  ≤ Real.exp (-1 * (((K-2 : ℕ) : ℝ)*η/C)) * Real.exp (((K-2 : ℕ) : ℝ)*κ) :=
                    mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
                _ = Real.exp (-κ*((K-2 : ℕ) : ℝ)) := by
                    rw [← Real.exp_add]
                    congr 1
                    dsimp only [κ]
                    field_simp
                    ring
            have hbad : ∀ K, 3 ≤ K → (P K).real {n | ¬ RepackAim C n} ≤
                3*(K : ℝ)^2 * Real.exp (-Af*((K-2 : ℕ) : ℝ)) := by
              intro K hK
              let T := {p : Fin K × Fin K // p.1 ≠ p.2}
              let Bad : T → Set (KellyLossNetworks.Routing.Edge K → ℕ) := fun p =>
                ({x | (∑ k : J K p.1.1 p.1.2, Y K p.1.1 p.1.2 k x) < ((K-2 : ℕ) : ℝ)*D} ∪
                {x | ((K-2 : ℕ) : ℝ)*(D/2-η) < ∑ k : J K p.1.1 p.1.2, Z' K p.1.1 p.1.2 k x}) ∪
                {x | ((K-2 : ℕ) : ℝ)*η/C ≤ ∑ k : J K p.1.1 p.1.2, V K p.1.1 p.1.2 k x}
              have hs : {n | ¬ RepackAim C n} ⊆ ⋃ p : T, Bad p := by
                intro n hn
                by_contra hnot
                have hno : ∀ p : T, n ∉ Bad p := by simpa only [Set.mem_iUnion, not_exists] using hnot
                apply hn
                apply haimOfPairSums K hK D hD n
                · intro a b hab
                  have hh := (hno ⟨(a,b),hab⟩)
                  change ¬ ((_ ∨ _) ∨ _) at hh
                  have hh0 : ¬ ((∑ k : J K a b, Y K a b k n) < ((K-2 : ℕ) : ℝ)*D) :=
                    (not_or.mp (not_or.mp hh).1).1
                  have hh' := not_lt.mp hh0
                  simpa only [Nat.cast_sub (by omega : 2 ≤ K), Nat.cast_ofNat] using hh'
                · intro a b hab
                  have hh := (hno ⟨(a,b),hab⟩)
                  change ¬ ((_ ∨ _) ∨ _) at hh
                  have hh1 : ¬ (((K-2 : ℕ) : ℝ)*(D/2-η) < ∑ k : J K a b, Z' K a b k n) :=
                    (not_or.mp (not_or.mp hh).1).2
                  have hh2 : ¬ (((K-2 : ℕ) : ℝ)*η/C ≤ ∑ k : J K a b, V K a b k n) := (not_or.mp hh).2
                  have hZle := not_lt.mp hh1
                  have hVle := le_of_lt (not_le.mp hh2)
                  have hsum : (∑ k : J K a b, Z K a b k n) ≤
                      (∑ k : J K a b, Z' K a b k n) + C * ∑ k : J K a b, V K a b k n := by
                    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                    apply Finset.sum_le_sum
                    intro k _
                    exact hpt _ _ (Nat.cast_nonneg _)
                  have hCV : (C : ℝ) * ∑ k : J K a b, V K a b k n ≤ ((K-2 : ℕ) : ℝ)*η := by
                    have := mul_le_mul_of_nonneg_left hVle hC'.le
                    rw [mul_div_assoc', mul_comm (C : ℝ) (((K-2 : ℕ) : ℝ)*η), mul_div_assoc,
                      div_self hC'.ne', mul_one] at this
                    exact this
                  have hfin : (∑ k : J K a b, Z K a b k n) ≤ ((K-2 : ℕ) : ℝ)*D/2 := by
                    have : ((K-2 : ℕ) : ℝ)*(D/2-η) + ((K-2 : ℕ) : ℝ)*η = ((K-2 : ℕ) : ℝ)*D/2 := by ring
                    linarith
                  simpa only [Nat.cast_sub (by omega : 2 ≤ K), Nat.cast_ofNat] using hfin
              have hct : (Fintype.card T : ℝ) ≤ (K : ℝ)^2 := by
                have h := Fintype.card_subtype_le (fun p : Fin K × Fin K => p.1 ≠ p.2)
                simpa only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, pow_two] using
                  (show (Fintype.card T : ℝ) ≤ (Fintype.card (Fin K × Fin K) : ℝ) by exact_mod_cast h)
              have hN0K : 0 ≤ ((K-2 : ℕ) : ℝ) := Nat.cast_nonneg _
              have hEA : Real.exp (-A*((K-2 : ℕ) : ℝ)) ≤ Real.exp (-Af*((K-2 : ℕ) : ℝ)) := by
                apply Real.exp_le_exp.mpr
                have : Af ≤ A := min_le_left _ _
                nlinarith
              have hEκ : Real.exp (-κ*((K-2 : ℕ) : ℝ)) ≤ Real.exp (-Af*((K-2 : ℕ) : ℝ)) := by
                apply Real.exp_le_exp.mpr
                have : Af ≤ κ := min_le_right _ _
                nlinarith
              calc
                _ ≤ (P K).real (⋃ p : T, Bad p) := MeasureTheory.measureReal_mono hs
                _ ≤ ∑ p : T, (P K).real (Bad p) := MeasureTheory.measureReal_iUnion_fintype_le _
                _ ≤ ∑ p : T, 3*Real.exp (-Af*((K-2 : ℕ) : ℝ)) := by
                  apply Finset.sum_le_sum
                  intro p hp
                  refine (MeasureTheory.measureReal_union_le _ _).trans ?_
                  have h0 := MeasureTheory.measureReal_union_le (μ := P K)
                    {x | (∑ k : J K p.1.1 p.1.2, Y K p.1.1 p.1.2 k x) < ((K-2 : ℕ) : ℝ)*D}
                    {x | ((K-2 : ℕ) : ℝ)*(D/2-η) < ∑ k : J K p.1.1 p.1.2, Z' K p.1.1 p.1.2 k x}
                  have h1 := htailY K p.1.1 p.1.2 p.2
                  have h2 := htailZ K p.1.1 p.1.2 p.2
                  have h3 := htailV K p.1.1 p.1.2 p.2
                  linarith
                _ = (Fintype.card T : ℝ) * (3*Real.exp (-Af*((K-2 : ℕ) : ℝ))) := by simp
                _ ≤ _ := by nlinarith [Real.exp_pos (-Af*((K-2 : ℕ) : ℝ))]
            have hz : Tendsto (fun K : ℕ => (P K).real {n | ¬ RepackAim C n}) atTop (𝓝 0) := by
              apply squeeze_zero' (Filter.Eventually.of_forall (fun K => MeasureTheory.measureReal_nonneg))
                (Filter.eventually_atTop.mpr ⟨3, hbad⟩)
              have h := (hquadraticExponentialDecay Af hAf).const_mul 3
              simpa only [mul_zero, mul_assoc] using h
            have hcomp : ∀ K, (P K).real {n | RepackAim C n} = 1-(P K).real {n | ¬ RepackAim C n} := by
              intro K
              have hm : MeasurableSet {n : KellyLossNetworks.Routing.Edge K → ℕ | ¬ RepackAim C n} :=
                Set.Countable.measurableSet (Set.to_countable _)
              simpa only [MeasureTheory.probReal_univ, Set.compl_setOf, not_not] using
                (MeasureTheory.measureReal_compl (μ := P K) hm)
            have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub hz
            simp only [sub_zero] at ht
            exact ht.congr (fun K => (hcomp K).symm)
          have hinfiniteTiltLimit : thresholdHeight C nu = ⊤ → ∀ r : ℝ, 0 < r → r < 1 → ∀ δ : ℝ, 0 < δ →
              ∀ᶠ K in atTop, r*nu - δ <
                (∑ x : RepackState K C, canonicalNetworkWeight K x * r^(∑ e, (x.1 e).val) *
                    ((∑ e, (x.1 e).val : ℕ) : ℝ)) /
                  (∑ x : RepackState K C, canonicalNetworkWeight K x * r^(∑ e, (x.1 e).val)) /
                  (Fintype.card (KellyLossNetworks.Routing.Edge K) : ℝ) := by
            intro ht r hr hr1 δ hδ
            have hρ0 : 0 ≤ r*nu := by positivity
            let ρ : NNReal := ⟨r*nu, hρ0⟩
            have hρ : (ρ : ℝ) = r*nu := rfl
            let μ := ProbabilityTheory.poissonMeasure ρ
            let p : ℕ → ℝ := fun n => Real.exp (-(ρ:ℝ)) * (ρ:ℝ)^n / (n.factorial : ℝ)
            have hp0 : ∀ n, 0 ≤ p n := fun n => by positivity
            have hexpn : ∀ n : ℕ, Real.exp (n:ℝ) = Real.exp 1 ^ n := fun n => by
              rw [← Real.exp_nat_mul, mul_one]
            have hsumE : Summable (fun n : ℕ => p n * Real.exp (n:ℝ)) := by
              have h := (Real.summable_pow_div_factorial ((ρ:ℝ) * Real.exp 1)).mul_left (Real.exp (-(ρ:ℝ)))
              refine h.congr (fun n => ?_)
              rw [hexpn, mul_pow]
              simp only [p]
              ring
            have hsumB : ∀ (f : ℕ → ℝ) (B : ℝ), (∀ n, |f n| ≤ B * Real.exp (n:ℝ)) →
                Summable (fun n => p n * f n) := by
              intro f B hf
              refine Summable.of_norm_bounded (hsumE.mul_left B) (fun n => ?_)
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp0 n)]
              calc p n * |f n| ≤ p n * (B * Real.exp (n:ℝ)) := mul_le_mul_of_nonneg_left (hf n) (hp0 n)
                _ = B * (p n * Real.exp (n:ℝ)) := by ring
            have hexpInt : MeasureTheory.Integrable (fun n : ℕ => Real.exp (n : ℝ)) μ := by
              rw [ProbabilityTheory.integrable_poissonMeasure_iff]
              refine hsumE.congr (fun n => ?_)
              simp only [p, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            have hint : ∀ f : ℕ → ℝ, (∫ n, f n ∂μ) = ∑' n, p n * f n := by
              intro f
              rw [ProbabilityTheory.integral_poissonMeasure]
              rfl
            have hnexp : ∀ n : ℕ, (n:ℝ) ≤ Real.exp (n:ℝ) := fun n => by
              have := Real.add_one_le_exp (n:ℝ); linarith
            have hexp1 : ∀ n : ℕ, (1:ℝ) ≤ Real.exp (n:ℝ) := fun n => Real.one_le_exp (Nat.cast_nonneg n)
            have hslack : 2 * (∫ n : ℕ, max ((n : ℝ)-C) 0 ∂μ) < (∫ n : ℕ, max ((C : ℝ)-n) 0 ∂μ) := by
              obtain ⟨γ, hγ, hγS⟩ := hpoissonSlack ht r hr hr1
              let a : ℕ → ℝ := fun n => (r*nu)^n/(Nat.factorial n : ℝ) * ((n:ℝ) + max ((n:ℝ)-C) 0 - C)
              have hSb : ∀ n : ℕ, |max ((C:ℝ)-n) 0| ≤ (C:ℝ) * Real.exp (n:ℝ) := by
                intro n
                rw [abs_of_nonneg (le_max_right _ _)]
                have h1 := hexp1 n
                have hC0 : (0:ℝ) ≤ C := Nat.cast_nonneg C
                apply max_le
                · nlinarith [Nat.cast_nonneg (α := ℝ) n]
                · positivity
              have hRb : ∀ n : ℕ, |max ((n:ℝ)-C) 0| ≤ 1 * Real.exp (n:ℝ) := by
                intro n
                rw [abs_of_nonneg (le_max_right _ _), one_mul]
                apply max_le
                · have := hnexp n; have hC0 : (0:ℝ) ≤ C := Nat.cast_nonneg C; linarith
                · positivity
              have hS := hsumB _ _ hSb
              have hR := hsumB _ _ hRb
              have hpa : ∀ n, p n * max ((C:ℝ)-n) 0 - 2 * (p n * max ((n:ℝ)-C) 0) =
                  -(Real.exp (-(r*nu)) * a n) := by
                intro n
                simp only [p, a, hρ]
                rcases le_total (n:ℝ) C with h | h
                · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
                  ring
                · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
                  ring
              have hsa : Summable a := by
                have h := ((hS.sub (hR.mul_left 2)).mul_left (-Real.exp (r*nu)))
                refine h.congr (fun n => ?_)
                rw [hpa n]
                have : Real.exp (r*nu) * Real.exp (-(r*nu)) = 1 := by rw [← Real.exp_add]; simp
                calc -Real.exp (r*nu) * -(Real.exp (-(r*nu)) * a n)
                    = (Real.exp (r*nu) * Real.exp (-(r*nu))) * a n := by ring
                  _ = a n := by rw [this, one_mul]
              have hta : (∑' n, a n) ≤ -γ := by
                apply le_of_tendsto hsa.hasSum.tendsto_sum_nat
                filter_upwards [Filter.eventually_ge_atTop C] with S hS'
                exact hγS S hS'
              rw [hint, hint]
              have heq : (∑' n, p n * max ((C:ℝ)-n) 0) - 2 * (∑' n, p n * max ((n:ℝ)-C) 0) =
                  -(Real.exp (-(r*nu)) * ∑' n, a n) := by
                rw [← tsum_mul_left, ← hS.tsum_sub (hR.mul_left 2), ← tsum_mul_left, ← tsum_neg]
                exact tsum_congr hpa
              have hpos : 0 < -(Real.exp (-(r*nu)) * ∑' n, a n) := by
                have := Real.exp_pos (-(r*nu))
                nlinarith
              linarith
            have hroute := hunboundedRouting μ hexpInt hslack
            have hmean : (∫ n, (n:ℝ) ∂μ) = r*nu := by
              rw [hint]
              have h1 : HasSum (fun n => p n) 1 := ProbabilityTheory.hasSum_one_poissonMeasure ρ
              have h2 : HasSum (fun n => p (n+1) * ((n+1 : ℕ) : ℝ)) (r*nu - ∑ i ∈ Finset.range 1, p i * (i:ℝ)) := by
                simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, sub_zero]
                have e : (fun n => p (n+1) * ((n+1 : ℕ) : ℝ)) = (fun n => r*nu * p n) := by
                  funext n
                  simp only [p, hρ, Nat.factorial_succ, pow_succ, Nat.cast_mul]
                  field_simp
                rw [e]
                simpa using h1.mul_left (r*nu)
              exact ((hasSum_nat_add_iff' 1).mp h2).tsum_eq
            have hmeanN : Tendsto (fun N : ℕ => ∫ n, min (n:ℝ) N ∂μ) atTop (𝓝 (r*nu)) := by
              rw [← hmean]
              apply MeasureTheory.tendsto_integral_of_dominated_convergence (μ := μ) (fun n : ℕ => (n:ℝ))
              · intro N
                exact (measurable_of_countable _).aestronglyMeasurable
              · rw [ProbabilityTheory.integrable_poissonMeasure_iff]
                have h := hsumB (fun n => (n:ℝ)) 1 (fun n => by
                  rw [abs_of_nonneg (Nat.cast_nonneg _), one_mul]; exact hnexp n)
                refine h.congr (fun n => ?_)
                simp only [p, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
              · intro N
                exact MeasureTheory.ae_of_all _ (fun n => by
                  rw [Real.norm_eq_abs, abs_of_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
                  exact min_le_left _ _)
              · exact MeasureTheory.ae_of_all _ (fun n => tendsto_const_nhds.congr'
                  (Filter.eventually_atTop.mpr ⟨n, fun N hN => (min_eq_left (by exact_mod_cast hN)).symm⟩))
            obtain ⟨N, hN⟩ := (hmeanN.eventually (lt_mem_nhds (show r*nu - δ/2 < r*nu by linarith))).exists
            let mN : ℝ := ∫ n, min (n:ℝ) N ∂μ
            let P := fun K : ℕ => MeasureTheory.Measure.pi (fun _ : KellyLossNetworks.Routing.Edge K => μ)
            let aK := fun K : ℕ => (P K).real {n | RepackAim C n}
            have hcw : ∀ n, canonicalWeight n = nu^n / (Nat.factorial n : ℝ) := by
              intro n
              simp only [canonicalWeight, if_pos ht]
            have hlow : ∀ K, 2 ≤ K → 0 < aK K →
                (mN - N*(1 - aK K)) / aK K ≤
                (∑ x : RepackState K C, canonicalNetworkWeight K x * r^(∑ e, (x.1 e).val) *
                    ((∑ e, (x.1 e).val : ℕ) : ℝ)) /
                  (∑ x : RepackState K C, canonicalNetworkWeight K x * r^(∑ e, (x.1 e).val)) /
                  (Fintype.card (KellyLossNetworks.Routing.Edge K) : ℝ) := by
              intro K hK haK
              haveI : MeasureTheory.IsProbabilityMeasure (P K) := by dsimp only [P]; infer_instance
              let E := KellyLossNetworks.Routing.Edge K
              let A : Set (E → ℕ) := {n | RepackAim C n}
              let Fs := Finset.univ.filter (fun x : RepackState K C => RepackAim C (fun e => (x.1 e).val))
              let bar : RepackState K C → (E → ℕ) := fun x e => (x.1 e).val
              have hinj : Function.Injective bar := by
                intro x1 x2 h
                apply Subtype.ext
                funext e
                exact Fin.ext (congrFun h e)
              have hmemA : ∀ z, z ∈ A ↔ z ∈ Fs.image bar := by
                intro z
                constructor
                · intro hz
                  have hfeas := haimFeasible K hK z hz
                  have hres := hresource K z hfeas
                  have hbd : ∀ e, z e < C * Fintype.card E + 1 := by
                    intro e
                    have h1 : ((z e : ℝ) + max ((z e : ℝ) - C) 0) ≤
                        ∑ g, ((z g : ℝ) + max ((z g : ℝ) - C) 0) :=
                      Finset.single_le_sum (f := fun g => ((z g : ℝ) + max ((z g : ℝ) - C) 0))
                        (fun g _ => add_nonneg (Nat.cast_nonneg _) (le_max_right _ _)) (Finset.mem_univ e)
                    have h2 : (z e : ℝ) ≤ C * Fintype.card E := by
                      have := le_max_right ((z e : ℝ) - C) 0
                      linarith
                    have h3 : z e ≤ C * Fintype.card E := by exact_mod_cast h2
                    omega
                  refine Finset.mem_image.mpr ⟨⟨fun e => ⟨z e, hbd e⟩, hfeas⟩, ?_, rfl⟩
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
                · intro hz
                  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
                  exact (Finset.mem_filter.mp hx).2
              have hsingleFun : ∀ (y : E → ℕ) (c : ℝ), (fun z : E → ℕ => if z = y then c else 0) =
                  ({y} : Set (E → ℕ)).indicator (fun _ => c) := by
                intro y c
                funext z
                simp [Set.indicator_apply]
              have hind : ∀ g : (E → ℕ) → ℝ, A.indicator g =
                  fun z => ∑ y ∈ Fs.image bar, if z = y then g y else 0 := by
                intro g
                funext z
                rw [Finset.sum_ite_eq]
                by_cases hz : z ∈ Fs.image bar
                · rw [if_pos hz, Set.indicator_of_mem ((hmemA z).mpr hz)]
                · rw [if_neg hz, Set.indicator_of_notMem (fun h => hz ((hmemA z).mp h))]
              have hsingle : ∀ (y : E → ℕ) (c : ℝ),
                  (∫ z, (if z = y then c else 0) ∂(P K)) = (∏ e, p (y e)) * c := by
                intro y c
                rw [hsingleFun y c, MeasureTheory.integral_indicator_const _ (measurableSet_singleton y),
                  smul_eq_mul]
                congr 1
                rw [MeasureTheory.measureReal_def, MeasureTheory.Measure.pi_singleton, ENNReal.toReal_prod]
                apply Finset.prod_congr rfl
                intro e _
                rw [← MeasureTheory.measureReal_def, ProbabilityTheory.poissonMeasure_real_singleton]
              have hintAble : ∀ g : (E → ℕ) → ℝ, MeasureTheory.Integrable (A.indicator g) (P K) := by
                intro g
                rw [hind g]
                apply MeasureTheory.integrable_finset_sum
                intro y _
                rw [hsingleFun y (g y)]
                exact (MeasureTheory.integrable_const _).indicator (measurableSet_singleton y)
              have hintA : ∀ g : (E → ℕ) → ℝ, (∫ z, A.indicator g z ∂(P K)) =
                  ∑ y ∈ Fs.image bar, (∏ e, p (y e)) * g y := by
                intro g
                rw [hind g, MeasureTheory.integral_finset_sum]
                · exact Finset.sum_congr rfl (fun y _ => hsingle y (g y))
                · intro y _
                  rw [hsingleFun y (g y)]
                  exact (MeasureTheory.integrable_const _).indicator (measurableSet_singleton y)
              have hcprod : Real.exp (r*nu) ^ (Fintype.card E) = ∏ _e : E, Real.exp (r*nu) := by
                rw [Finset.prod_const, Finset.card_univ]
              have hident : ∀ g : (E → ℕ) → ℝ,
                  (∑ x : RepackState K C, canonicalNetworkWeight K x * r^(∑ e, (x.1 e).val) * g (bar x)) =
                    Real.exp (r*nu) ^ (Fintype.card E) * ∫ z, A.indicator g z ∂(P K) := by
                intro g
                rw [hintA g, Finset.sum_image (fun x1 _ x2 _ h => hinj h), Finset.mul_sum,
                  ← Finset.sum_filter_add_sum_filter_not Finset.univ
                    (fun x : RepackState K C => RepackAim C (fun e => (x.1 e).val))]
                have hzero : (∑ x ∈ Finset.univ.filter
                    (fun x : RepackState K C => ¬ RepackAim C (fun e => (x.1 e).val)),
                    canonicalNetworkWeight K x * r^(∑ e, (x.1 e).val) * g (bar x)) = 0 := by
                  apply Finset.sum_eq_zero
                  intro x hx
                  have hn := (Finset.mem_filter.mp hx).2
                  simp only [canonicalNetworkWeight, if_neg hn, zero_mul]
                rw [hzero, add_zero]
                apply Finset.sum_congr rfl
                intro x hx
                have haim := (Finset.mem_filter.mp hx).2
                simp only [canonicalNetworkWeight, if_pos haim]
                rw [hcprod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, ← mul_assoc]
                congr 1
                rw [← Finset.prod_mul_distrib]
                apply Finset.prod_congr rfl
                intro e _
                simp only [hcw, p, hρ, bar, Real.exp_neg]
                field_simp
                ring
              have hmeasA : MeasurableSet A := (Set.to_countable _).measurableSet
              have hden : (∑ x : RepackState K C, canonicalNetworkWeight K x * r^(∑ e, (x.1 e).val)) =
                  Real.exp (r*nu) ^ (Fintype.card E) * aK K := by
                have h := hident (fun _ => 1)
                simp only [mul_one] at h
                rw [h, MeasureTheory.integral_indicator_const _ hmeasA, smul_eq_mul, mul_one]
              let gN : (E → ℕ) → ℝ := fun z => ((∑ e, z e : ℕ) : ℝ)
              have hnum : (∑ x : RepackState K C, canonicalNetworkWeight K x * r^(∑ e, (x.1 e).val) *
                    ((∑ e, (x.1 e).val : ℕ) : ℝ)) =
                  Real.exp (r*nu) ^ (Fintype.card E) * ∫ z, A.indicator gN z ∂(P K) := hident gN
              let h : (E → ℕ) → ℝ := fun z => ∑ e, min ((z e : ℝ)) N
              let cst : ℝ := (N : ℝ) * Fintype.card E
              have hhle : ∀ z, h z ≤ cst := by
                intro z
                have : h z ≤ ∑ _e : E, (N : ℝ) := Finset.sum_le_sum (fun e _ => min_le_right _ _)
                simpa [cst, mul_comm] using this
              have hpt : ∀ z, h z - Aᶜ.indicator (fun _ => cst) z ≤ A.indicator gN z := by
                intro z
                by_cases hz : z ∈ A
                · rw [Set.indicator_of_mem hz, Set.indicator_of_notMem (fun h' => (Set.mem_compl_iff A z).mp h' hz), sub_zero]
                  simp only [h, gN]
                  push_cast
                  exact Finset.sum_le_sum (fun e _ => min_le_left _ _)
                · rw [Set.indicator_of_notMem hz, Set.indicator_of_mem (show z ∈ Aᶜ from hz)]
                  linarith [hhle z]
              have hhInt : ∀ e : E, MeasureTheory.Integrable (fun z : E → ℕ => min ((z e : ℝ)) N) (P K) := by
                intro e
                apply MeasureTheory.Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable (N : ℝ)
                exact MeasureTheory.ae_of_all _ (fun z => by
                  rw [Real.norm_eq_abs, abs_of_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
                  exact min_le_right _ _)
              have hhI : MeasureTheory.Integrable h (P K) := MeasureTheory.integrable_finset_sum _ (fun e _ => hhInt e)
              have hcI : MeasureTheory.Integrable (Aᶜ.indicator (fun _ => cst)) (P K) :=
                (MeasureTheory.integrable_const _).indicator hmeasA.compl
              have hmono0 := MeasureTheory.integral_mono (hhI.sub hcI) (hintAble gN) hpt
              have hmono : (∫ z, (h z - Aᶜ.indicator (fun _ => cst) z) ∂(P K)) ≤
                  ∫ z, A.indicator gN z ∂(P K) := hmono0
              rw [MeasureTheory.integral_sub hhI hcI, MeasureTheory.integral_indicator_const _ hmeasA.compl,
                smul_eq_mul] at hmono
              have hhval : (∫ z, h z ∂(P K)) = Fintype.card E * mN := by
                have he : ∀ e : E, (∫ z, min ((z e : ℝ)) N ∂(P K)) = mN := fun e =>
                  hevalMean K μ e (fun n => min (n : ℝ) N)
                calc (∫ z, h z ∂(P K)) = ∑ e : E, ∫ z, min ((z e : ℝ)) N ∂(P K) :=
                      MeasureTheory.integral_finset_sum _ (fun e _ => hhInt e)
                  _ = ∑ _e : E, mN := Finset.sum_congr rfl (fun e _ => he e)
                  _ = _ := by simp
              have hcompl : (P K).real Aᶜ = 1 - aK K := by
                have := MeasureTheory.measureReal_compl (μ := P K) hmeasA
                simpa only [MeasureTheory.probReal_univ] using this
              rw [hhval, hcompl] at hmono
              have hE : (0 : ℝ) < Fintype.card E := by exact_mod_cast hcard K hK
              have hc : 0 < Real.exp (r*nu) ^ (Fintype.card E) := pow_pos (Real.exp_pos _) _
              rw [hnum, hden, mul_div_mul_left _ _ hc.ne']
              calc (mN - N*(1 - aK K)) / aK K
                  = (Fintype.card E * mN - cst * (1 - aK K)) / aK K / Fintype.card E := by
                    simp only [cst]
                    field_simp
                _ ≤ _ := by
                    apply div_le_div_of_nonneg_right _ hE.le
                    exact div_le_div_of_nonneg_right (by linarith [hmono]) haK.le
            have haK : Tendsto aK atTop (𝓝 1) := hroute
            have hlim : Tendsto (fun K => (mN - N*(1 - aK K)) / aK K) atTop (𝓝 ((mN - N*(1-1))/1)) :=
              ((tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_const_nhds.sub haK))).div haK one_ne_zero)
            have hlim' : Tendsto (fun K => (mN - N*(1 - aK K)) / aK K) atTop (𝓝 mN) := by
              simpa using hlim
            filter_upwards [hlim'.eventually (lt_mem_nhds (show r*nu - δ < mN by linarith)),
              haK.eventually (lt_mem_nhds one_pos), Filter.eventually_ge_atTop 2] with K h1 h2 h3
            exact lt_of_lt_of_le h1 (hlow K h3 h2)
          have hkey : ∀ δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ᶠ K in atTop,
              nu*(1-lowerRepackLoss C nu) - δ <
                (∑ x : RepackState K C, canonicalNetworkWeight K x * r^(∑ e, (x.1 e).val) *
                    ((∑ e, (x.1 e).val : ℕ) : ℝ)) /
                  (∑ x : RepackState K C, canonicalNetworkWeight K x * r^(∑ e, (x.1 e).val)) /
                  (Fintype.card (KellyLossNetworks.Routing.Edge K) : ℝ) := by
            intro δ hδ
            by_cases ht : thresholdHeight C nu = ⊤
            · have hL : lowerRepackLoss C nu = 0 := by simp [lowerRepackLoss, ht]
              let r : ℝ := max (1/2) (1 - δ/(2*nu))
              have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
              have hr1 : r < 1 := max_lt (by norm_num) (by have := div_pos hδ (mul_pos two_pos hnu); linarith)
              refine ⟨r, hr0, hr1, ?_⟩
              have hlim := hinfiniteTiltLimit ht r hr0 hr1 (δ/2) (half_pos hδ)
              have hlt : nu*(1-lowerRepackLoss C nu) - δ ≤ r*nu - δ/2 := by
                rw [hL]
                have h1 : 1 - δ/(2*nu) ≤ r := le_max_right _ _
                have h2 : nu*(1 - δ/(2*nu)) = nu - δ/2 := by field_simp
                nlinarith
              filter_upwards [hlim] with K hK
              linarith
            · let F : ℝ → ℝ := fun r =>
                (∑ n ∈ Finset.range (C+thresholdS C nu+2),
                  thresholdProb C (thresholdS C nu) nu (thresholdAlpha C nu) n*r^n*(n : ℝ)) /
                (∑ n ∈ Finset.range (C+thresholdS C nu+2),
                  thresholdProb C (thresholdS C nu) nu (thresholdAlpha C nu) n*r^n)
              have hF1 : F 1 = nu*(1-lowerRepackLoss C nu) := by
                have hm := (hprob (thresholdS C nu) (thresholdAlpha C nu) halpha.1).2
                simp only [F, one_pow, mul_one, hm, div_one, lowerRepackLoss, if_neg ht, thresholdLoss]
                field_simp
                ring
              have hc : ContinuousAt F 1 := htiltedFiniteMeanContinuous
              obtain ⟨η, hη, hηc⟩ := Metric.continuousAt_iff.mp hc (δ/2) (half_pos hδ)
              let r : ℝ := max (1/2) (1 - η/2)
              have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
              have hr1 : r < 1 := max_lt (by norm_num) (by linarith)
              have hdist : dist r 1 < η := by
                rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]
                have : 1 - η/2 ≤ r := le_max_right _ _
                linarith
              have hFr := hηc hdist
              rw [Real.dist_eq, hF1] at hFr
              refine ⟨r, hr0, hr1, ?_⟩
              have hlim := hfiniteTiltLimit ht r hr0 hr1
              have hlt : nu*(1-lowerRepackLoss C nu) - δ < F r := by
                have := (abs_lt.mp hFr).1
                linarith
              exact hlim.eventually (lt_mem_nhds hlt)
          have hcanonicalLimit : Tendsto (canonicalRepackLoss C nu) atTop (𝓝 (lowerRepackLoss C nu)) := by
            rw [tendsto_order]
            constructor
            · intro a ha
              exact Filter.eventually_atTop.mpr ⟨2, fun K hK =>
                ha.trans ((hstrict K hK).trans_le (hcanonicalBounds K hK).1)⟩
            · intro a ha
              obtain ⟨r, hr0, hr1, hev⟩ := hkey (nu*(a-lowerRepackLoss C nu)/2)
                (by have := sub_pos.mpr ha; positivity)
              filter_upwards [hev, Filter.eventually_ge_atTop 2] with K hK hK2
              have hup := hcanonicalTiltUpper K hK2 r hr0 hr1.le
              have hgen : ∀ a b c : ℝ, a / (b*c) = a/c/b := by
                intro a b c; rw [div_div, mul_comm]
              rw [hgen] at hup
              have h2 : (nu*(1-lowerRepackLoss C nu) - nu*(a-lowerRepackLoss C nu)/2)/nu <
                  _ / (Fintype.card (KellyLossNetworks.Routing.Edge K) : ℝ) / nu :=
                div_lt_div_of_pos_right hK hnu
              have h3 : (nu*(1-lowerRepackLoss C nu) - nu*(a-lowerRepackLoss C nu)/2)/nu =
                  1 - lowerRepackLoss C nu - (a-lowerRepackLoss C nu)/2 := by
                field_simp
              rw [h3] at h2
              linarith
          exact ⟨hstrict, hsqueeze hstrict hcanonicalLimit, hcanonicalLimit⟩

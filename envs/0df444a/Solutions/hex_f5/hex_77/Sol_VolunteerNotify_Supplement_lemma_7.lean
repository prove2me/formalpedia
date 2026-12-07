-- Prove2me | solution 1 for VolunteerNotify.Supplement.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:11:45.160118+00:00
-- url     : https://prove2.me/submissions/1100b824-53d2-4a26-b1a3-d8b29e87b70b

import Mathlib
import Definitions.hex_21.hex_0f.Def_VolunteerNotify_lpValue
import Definitions.hex_b8.hex_bb.Def_VolunteerNotify_Process
import Definitions.hex_6e.hex_a4.Def_VolunteerNotify_Supplement_sdnProb

open MeasureTheory

open VolunteerNotify
open VolunteerNotify.Supplement

/-- Lemma 7, Manshadi–Rodilitz, arXiv:2002.08474v7, p.47: for the SDN policy of Algorithm 2, let
`E_{v,t}` be the event that volunteer `v` is active in period `t`. Then `P(E_{v,t}) = β_{v,t}` for
all `v ∈ [V]` and `t ∈ [T]`; further, `β_{v,t} ≥ 1/(2 − q)`.

**Formalization Note.** The SDN policy is built from any `x ∈ P` (Algorithm 2 uses `x* ∈ P`; the
proof uses only `x ∈ P`). Its online phase is any probability space carrying `Process I w μ` with
`w = sdnProb I x`. The second clause makes `w ∈ [0, 1]`, so such processes exist (e.g. on the
product of the primitive laws) and the first clause is not vacuous. -/
theorem solution {V S T : ℕ} (I : Instance V S T) (x : Decision V S T) (hx : x ∈ feasibleSet I)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Process I (sdnProb I x) μ) :
    (∀ v t, μ.real {ω | IsActive (fun i => P.prim i ω) v t} = sdnBeta I x v t) ∧
      ∀ v t, 1 / (2 - mdhr I.g) ≤ sdnBeta I x v t := by
        classical
        -- facts about g
        have hG1 : ∀ k, 0 ≤ 1 - cdf I.g k := by
          intro k
          have := sum_le_hasSum (Finset.range (k+1)) (fun i _ => I.g_nonneg i) I.g_hasSum
          unfold cdf; linarith
        have hhaz0 : ∀ τ, 0 ≤ hazard I.g τ := by
          intro τ; unfold hazard; split_ifs
          · norm_num
          · exact div_nonneg (I.g_nonneg _) (hG1 _)
        have hbdd : BddBelow (Set.range fun τ : ℕ => hazard I.g (τ + 1)) :=
          ⟨0, by rintro _ ⟨τ, rfl⟩; exact hhaz0 _⟩
        have hqle : ∀ j, mdhr I.g ≤ hazard I.g (j + 1) := fun j => ciInf_le hbdd j
        have hq1 : mdhr I.g ≤ 1 := by
          have h := hqle 0
          have h0 : cdf I.g 0 = 0 := by simp [cdf, I.g_zero]
          have hg1 : I.g 1 ≤ 1 := le_hasSum I.g_hasSum 1 (fun j _ => I.g_nonneg j)
          simp [hazard, h0] at h
          linarith
        have hstep : ∀ j, 1 - cdf I.g (j+1) ≤ (1 - mdhr I.g) * (1 - cdf I.g j) := by
          intro j
          have hc : cdf I.g (j+1) = cdf I.g j + I.g (j+1) := by
            simp [cdf, Finset.sum_range_succ]
          rw [hc]
          rcases eq_or_lt_of_le (hG1 j) with h | h
          · rw [← h]; have := I.g_nonneg (j+1); linarith
          · have hh := hqle j
            simp only [hazard, Nat.add_sub_cancel] at hh
            rw [if_neg (ne_of_gt h)] at hh
            rw [le_div_iff₀ h] at hh
            nlinarith
        have hclause2 : ∀ v t, 1 / (2 - mdhr I.g) ≤ sdnBeta I x v t := by
          intro v t
          have hpos : 0 < 2 - mdhr I.g := by linarith
          have hX : ∑ t' ∈ Finset.Iio t, ∑ s, I.lam s t' * x v s t' * (1 - cdf I.g ((t : ℕ) - (t' : ℕ)))
              ≤ 1 - mdhr I.g := by
            rcases Nat.eq_zero_or_eq_succ_pred t.val with h0 | hs
            · have : Finset.Iio t = ∅ := by
                ext t'; simp only [Finset.mem_Iio, Fin.lt_def, h0, Finset.notMem_empty, iff_false]; omega
              rw [this]; simp; linarith
            · set j := t.val - 1 with hj
              have hjT : j < T := by omega
              set u : Fin T := ⟨j, hjT⟩
              have hI : Finset.Iio t = Finset.Iic u := by
                ext t'; simp only [Finset.mem_Iio, Finset.mem_Iic, Fin.lt_def, Fin.le_def, u]; omega
              rw [hI]
              have hf := (hx v).2 u
              calc _ ≤ ∑ t' ∈ Finset.Iic u, ∑ s, (1 - mdhr I.g) *
                    (I.lam s t' * x v s t' * (1 - cdf I.g ((u : ℕ) - (t' : ℕ)))) := by
                    apply Finset.sum_le_sum; intro t' ht'
                    apply Finset.sum_le_sum; intro s _
                    have hle : (t' : ℕ) ≤ j := by
                      simp only [Finset.mem_Iic, Fin.le_def, u] at ht'; exact ht'
                    have he : (t : ℕ) - (t' : ℕ) = ((u : ℕ) - (t' : ℕ)) + 1 := by simp [u]; omega
                    rw [he]
                    have h1 := hstep ((u : ℕ) - (t' : ℕ))
                    have h2 : 0 ≤ I.lam s t' * x v s t' :=
                      mul_nonneg (I.lam_nonneg s t') ((hx v).1 s t').1
                    nlinarith
                _ = (1 - mdhr I.g) * ∑ t' ∈ Finset.Iic u, ∑ s,
                    I.lam s t' * x v s t' * (1 - cdf I.g ((u : ℕ) - (t' : ℕ))) := by
                    rw [Finset.mul_sum]; congr 1; ext t'; rw [Finset.mul_sum]
                _ ≤ (1 - mdhr I.g) * 1 := by
                    apply mul_le_mul_of_nonneg_left hf; linarith
                _ = 1 - mdhr I.g := by ring
          have hrw : ∑ t' ∈ Finset.Iio t, ∑ s,
              I.lam s t' * (x v s t' / (2 - mdhr I.g)) * (1 - cdf I.g ((t : ℕ) - (t' : ℕ)))
              = (∑ t' ∈ Finset.Iio t, ∑ s, I.lam s t' * x v s t' * (1 - cdf I.g ((t : ℕ) - (t' : ℕ))))
                / (2 - mdhr I.g) := by
            rw [Finset.sum_div]; congr 1; ext t'; rw [Finset.sum_div]; congr 1; ext s; ring
          unfold sdnBeta
          rw [hrw]
          have h1 := div_le_div_of_nonneg_right hX hpos.le
          have h2 : 1 - (1 - mdhr I.g) / (2 - mdhr I.g) = 1 / (2 - mdhr I.g) := by
            field_simp; ring
          linarith
        refine ⟨?_, hclause2⟩
        intro v
        -- summing over the arrival type
        have hC : ∀ (a : Prim V S T → ℕ) (u : Fin T) (Pp Q : Prop) [Decidable Pp] [Decidable Q],
            (∑ s : Fin S, if Pp ∧ arrivalOf a u = some s ∧ a (.notify v s u) = 1 ∧ Q then (1:ℝ) else 0)
              = if Pp ∧ IsNotified a v u ∧ Q then 1 else 0 := by
          intro a u Pp Q _ _
          rcases h : arrivalOf a u with _ | s0
          · simp [IsNotified, h]
          · rw [Finset.sum_eq_single s0]
            · simp [IsNotified, h]
            · intro b _ hb
              have : ¬ (some s0 = some b) := by simpa using fun e => hb e.symm
              simp [this]
            · simp
        -- pointwise identity
        have hpt : ∀ (a : Prim V S T → ℕ) (n : ℕ), n ≤ T → ∀ m, n ≤ m →
            (∑ t' ∈ Finset.univ.filter (fun t' : Fin T => (t' : ℕ) < n), ∑ s : Fin S,
              (if nextActive a v t' ≤ (t' : ℕ) ∧ arrivalOf a t' = some s ∧ a (.notify v s t') = 1 ∧
                  m < (t' : ℕ) + a (.gap v t') then (1:ℝ) else 0))
              = if m < nextActive a v n then 1 else 0 := by
          intro a n
          induction n with
          | zero =>
            intro _ m _
            simp [nextActive]
          | succ n ih =>
            intro hn m hm
            have hnT : n < T := by omega
            set u : Fin T := ⟨n, hnT⟩ with hu
            have hfil : Finset.univ.filter (fun t' : Fin T => (t' : ℕ) < n + 1)
                = insert u (Finset.univ.filter (fun t' : Fin T => (t' : ℕ) < n)) := by
              ext t'
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, u]
              omega
            have hnot : u ∉ Finset.univ.filter (fun t' : Fin T => (t' : ℕ) < n) := by simp [u]
            rw [hfil, Finset.sum_insert hnot, ih (by omega) m (by omega), hC]
            have hna : nextActive a v (n+1) = if nextActive a v n ≤ n ∧ IsNotified a v u
                then n + a (.gap v u) else nextActive a v n := by
              rw [nextActive, dif_pos hnT]
            rw [hna]
            by_cases hact : nextActive a v n ≤ n ∧ IsNotified a v u
            · have h1 : ¬ m < nextActive a v n := by omega
              simp [hact, h1, u]
            · have h2 : ¬ (nextActive a v (u : ℕ) ≤ (u : ℕ) ∧ IsNotified a v u ∧ m < (u : ℕ) + a (.gap v u)) := by
                intro h; exact hact ⟨h.1, h.2.1⟩
              rw [if_neg h2, if_neg hact]; simp
        -- locality
        have hloc : ∀ (a a' : Prim V S T → ℕ) (n : ℕ), (∀ u : Fin T, (u : ℕ) < n →
            a (.arrival u) = a' (.arrival u) ∧ (∀ s, a (.notify v s u) = a' (.notify v s u)) ∧
              a (.gap v u) = a' (.gap v u)) → nextActive a v n = nextActive a' v n := by
          intro a a' n
          induction n with
          | zero => intro _; simp [nextActive]
          | succ n ih =>
            intro h
            have ih' := ih (fun u hu => h u (by omega))
            by_cases hnT : n < T
            · obtain ⟨h1, h2, h3⟩ := h ⟨n, hnT⟩ (by simp)
              have hN : IsNotified a v ⟨n, hnT⟩ ↔ IsNotified a' v ⟨n, hnT⟩ := by
                simp only [IsNotified, arrivalOf, h1, h2]
              rw [nextActive, nextActive, dif_pos hnT, dif_pos hnT, ih', h3]
              simp only [hN]
            · rw [nextActive, nextActive, dif_neg hnT, dif_neg hnT, ih']
        have hFm : Measurable (fun ω => fun i => P.prim i ω) := measurable_pi_lambda _ P.measurable_prim
        have hmeasF : ∀ B : Set (Prim V S T → ℕ), MeasurableSet ((fun ω i => P.prim i ω) ⁻¹' B) :=
          fun B => hFm (Set.to_countable B).measurableSet
        have harr : ∀ (a : Prim V S T → ℕ) (t' : Fin T) (s : Fin S),
            arrivalOf a t' = some s ↔ a (.arrival t') = (s : ℕ) + 1 := by
          intro a t' s
          rcases h : a (.arrival t') with _ | n
          · simp [arrivalOf, h]
          · simp only [arrivalOf, h]
            split_ifs with hn
            · simp [Fin.ext_iff]
            · simp; omega
        have hE : ∀ (t' : Fin T) (s : Fin S) (k : ℕ),
            μ.real {ω | nextActive (fun i => P.prim i ω) v t' ≤ (t' : ℕ) ∧
                arrivalOf (fun i => P.prim i ω) t' = some s ∧ P.prim (.notify v s t') ω = 1 ∧
                k < P.prim (.gap v t') ω}
              = μ.real {ω | nextActive (fun i => P.prim i ω) v t' ≤ (t' : ℕ)} *
                (I.lam s t' * sdnProb I x v s t' * (1 - cdf I.g k)) := by
          intro t' s k
          set K : Finset (Prim V S T) := {.arrival t', .notify v s t', .gap v t'} with hK
          set J : Finset (Prim V S T) := Kᶜ with hJ
          have hdisj : Disjoint J K := disjoint_compl_left
          have hind := P.indep.indepFun_finset J K hdisj P.measurable_prim
          let ext : (L : Finset (Prim V S T)) → (L → ℕ) → Prim V S T → ℕ :=
            fun L c i => if h : i ∈ L then c ⟨i, h⟩ else 0
          set B : Set (J → ℕ) := {c | nextActive (ext J c) v t' ≤ t'} with hB
          set C : Set (K → ℕ) := {c | ext K c (.arrival t') = (s : ℕ) + 1 ∧ ext K c (.notify v s t') = 1 ∧
            k < ext K c (.gap v t')} with hCdef
          have hlocJ : ∀ ω, nextActive (ext J (fun i : J => P.prim i ω)) v t'
              = nextActive (fun i => P.prim i ω) v t' := by
            intro ω; apply hloc; intro u hu
            have hne : u ≠ t' := fun e => by rw [e] at hu; exact lt_irrefl _ hu
            simp [ext, J, K, hne]
          have hset : {ω | nextActive (fun i => P.prim i ω) v t' ≤ (t' : ℕ) ∧
                arrivalOf (fun i => P.prim i ω) t' = some s ∧ P.prim (.notify v s t') ω = 1 ∧
                k < P.prim (.gap v t') ω}
              = (fun ω (i : J) => P.prim i ω) ⁻¹' B ∩
                (fun ω (i : K) => P.prim i ω) ⁻¹' C := by
            ext ω
            simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq, hB, hCdef, hlocJ]
            simp [ext, K, harr]
          have hset2 : {ω | nextActive (fun i => P.prim i ω) v t' ≤ (t' : ℕ)}
              = (fun ω (i : J) => P.prim i ω) ⁻¹' B := by
            ext ω
            simp only [Set.mem_preimage, Set.mem_setOf_eq, hB, hlocJ]
          let sets : Prim V S T → Set ℕ := fun i => if i = .arrival t' then {(s : ℕ) + 1}
            else if i = .notify v s t' then {1} else {n | k < n}
          have hset3 : (fun ω (i : K) => P.prim i ω) ⁻¹' C = ⋂ i ∈ K, P.prim i ⁻¹' (sets i) := by
            ext ω; simp [C, ext, K, sets]
          have hindR : μ.real ((fun ω (i : J) => P.prim i ω) ⁻¹' B ∩
                (fun ω (i : K) => P.prim i ω) ⁻¹' C)
              = μ.real ((fun ω (i : J) => P.prim i ω) ⁻¹' B) *
                μ.real ((fun ω (i : K) => P.prim i ω) ⁻¹' C) := by
            simp only [measureReal_def]
            rw [hind.measure_inter_preimage_eq_mul B C (Set.to_countable _).measurableSet
              (Set.to_countable _).measurableSet, ENNReal.toReal_mul]
          have hprodR : μ.real (⋂ i ∈ K, P.prim i ⁻¹' (sets i)) = ∏ i ∈ K, μ.real (P.prim i ⁻¹' (sets i)) := by
            simp only [measureReal_def]
            rw [P.indep.measure_inter_preimage_eq_mul K (fun i _ => (Set.to_countable _).measurableSet),
              ENNReal.toReal_prod]
          have hA : μ.real (P.prim (.arrival t') ⁻¹' {(s : ℕ) + 1}) = I.lam s t' := by
            rw [P.law]; simp [primMass]
          have hN : μ.real (P.prim (.notify v s t') ⁻¹' {1}) = sdnProb I x v s t' := by
            rw [P.law]; simp [primMass, coinMass]
          have hZ : μ.real (P.prim (.gap v t') ⁻¹' {n | k < n}) = 1 - cdf I.g k := by
            have h1 : P.prim (.gap v t') ⁻¹' {n | k < n}
                = (P.prim (.gap v t') ⁻¹' ↑(Finset.range (k+1)))ᶜ := by
              ext ω; simp
            rw [h1, measureReal_compl ((P.measurable_prim _) (Set.to_countable _).measurableSet),
              ← sum_measureReal_preimage_singleton _ (fun y _ => (P.measurable_prim _) (measurableSet_singleton y))]
            simp [P.law, primMass, cdf]
          rw [hset, hindR, ← hset2, hset3, hprodR, hK]
          rw [Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_singleton]
          simp only [sets, if_pos rfl, reduceCtorEq, if_false, if_true]
          rw [hA, hN, hZ]; ring
        have hmain : ∀ t : Fin T, μ.real {ω | IsActive (fun i => P.prim i ω) v t} = 1 -
            ∑ t' ∈ Finset.univ.filter (fun t' : Fin T => (t' : ℕ) < (t : ℕ)), ∑ s : Fin S,
              μ.real {ω | nextActive (fun i => P.prim i ω) v t' ≤ (t' : ℕ)} *
                (I.lam s t' * sdnProb I x v s t' * (1 - cdf I.g ((t : ℕ) - (t' : ℕ)))) := by
          intro t
          have hc : {ω | IsActive (fun i => P.prim i ω) v t}
              = {ω | (t : ℕ) < nextActive (fun i => P.prim i ω) v t}ᶜ := by
            ext ω; simp [IsActive]
          have hm1 : MeasurableSet {ω | (t : ℕ) < nextActive (fun i => P.prim i ω) v t} :=
            hmeasF {a | (t : ℕ) < nextActive a v t}
          rw [hc, measureReal_compl hm1, probReal_univ]
          congr 1
          rw [← integral_indicator_one hm1]
          have hp : ∀ ω, Set.indicator {ω | (t : ℕ) < nextActive (fun i => P.prim i ω) v t} (1 : Ω → ℝ) ω
              = ∑ t' ∈ Finset.univ.filter (fun t' : Fin T => (t' : ℕ) < (t : ℕ)), ∑ s : Fin S,
                Set.indicator {ω | nextActive (fun i => P.prim i ω) v t' ≤ (t' : ℕ) ∧
                  arrivalOf (fun i => P.prim i ω) t' = some s ∧ P.prim (.notify v s t') ω = 1 ∧
                  (t : ℕ) < (t' : ℕ) + P.prim (.gap v t') ω} (1 : Ω → ℝ) ω := by
            intro ω
            have h := (hpt (fun i => P.prim i ω) t t.isLt.le t le_rfl).symm
            simp only [Set.indicator_apply, Set.mem_setOf_eq, Pi.one_apply]
            convert h
          rw [integral_congr_ae (ae_of_all _ hp)]
          have hInt : ∀ (t' : Fin T) (s : Fin S), Integrable (Set.indicator
              {ω | nextActive (fun i => P.prim i ω) v t' ≤ (t' : ℕ) ∧
                  arrivalOf (fun i => P.prim i ω) t' = some s ∧ P.prim (.notify v s t') ω = 1 ∧
                  (t : ℕ) < (t' : ℕ) + P.prim (.gap v t') ω} (1 : Ω → ℝ)) μ :=
            fun t' s => (integrable_const (1:ℝ)).indicator (hmeasF {a | nextActive a v t' ≤ (t' : ℕ) ∧
                  arrivalOf a t' = some s ∧ a (.notify v s t') = 1 ∧
                  (t : ℕ) < (t' : ℕ) + a (.gap v t')})
          rw [integral_finset_sum _ (fun t' _ => integrable_finset_sum _ (fun s _ => hInt t' s))]
          apply Finset.sum_congr rfl; intro t' ht'
          rw [integral_finset_sum _ (fun s _ => hInt t' s)]
          apply Finset.sum_congr rfl; intro s _
          have hm2 : MeasurableSet {ω | nextActive (fun i => P.prim i ω) v t' ≤ (t' : ℕ) ∧
                  arrivalOf (fun i => P.prim i ω) t' = some s ∧ P.prim (.notify v s t') ω = 1 ∧
                  (t : ℕ) < (t' : ℕ) + P.prim (.gap v t') ω} :=
            hmeasF {a | nextActive a v t' ≤ (t' : ℕ) ∧
                  arrivalOf a t' = some s ∧ a (.notify v s t') = 1 ∧
                  (t : ℕ) < (t' : ℕ) + a (.gap v t')}
          rw [integral_indicator_one hm2]
          have hlt : (t' : ℕ) < t := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht'; exact ht'
          have hz : ∀ z : ℕ, ((t : ℕ) < (t' : ℕ) + z ↔ (t : ℕ) - (t' : ℕ) < z) := by intro z; omega
          simp only [hz]
          exact hE t' s _
        have hβpos : ∀ t, 0 < sdnBeta I x v t := by
          intro t
          have h := hclause2 v t
          have : 0 < 1 / (2 - mdhr I.g) := by apply div_pos one_pos; linarith
          linarith
        have hall : ∀ n, ∀ t : Fin T, (t : ℕ) < n →
            μ.real {ω | IsActive (fun i => P.prim i ω) v t} = sdnBeta I x v t := by
          intro n
          induction n with
          | zero => intro t h; omega
          | succ n ih =>
            intro t ht
            rw [hmain t]; unfold sdnBeta; congr 1
            have hfil : Finset.univ.filter (fun t' : Fin T => (t' : ℕ) < (t : ℕ)) = Finset.Iio t := by
              ext t'
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Fin.lt_def]
            rw [hfil]; apply Finset.sum_congr rfl; intro t' ht'; apply Finset.sum_congr rfl; intro s _
            have hlt : (t' : ℕ) < t := by
              simp only [Finset.mem_Iio, Fin.lt_def] at ht'; exact ht'
            have hact : μ.real {ω | nextActive (fun i => P.prim i ω) v t' ≤ (t' : ℕ)}
                = sdnBeta I x v t' := ih t' (by omega)
            rw [hact]
            have hb := hβpos t'
            have hq : 0 < 2 - mdhr I.g := by linarith
            unfold sdnProb
            field_simp
        exact fun t => hall _ t (Nat.lt_succ_self _)

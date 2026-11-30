-- Prove2me | solution 1 for BatchMaxService.Metric.phaseRun_polyWork
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:14:26.0435+00:00
-- url     : https://prove2.me/submissions/0cbfd527-f93f-48d8-b29c-1ce79ac4b0d0

import Definitions.hex_3a.hex_2e.Def_BatchMaxService_Metric_PhaseAlgorithm
import Theorems.hex_3e.hex_2f.Thm_BatchMaxService_Metric_openTraversal_work_le
open BatchMaxService.Metric
theorem MW_A1 (K n C0 d0 : ℕ) : 6 + (20 * (2 * K + 1) ^ 2 * (n + 1) ^ 2 + 4 * (2 * K + 1) + 5 +
    C0 * (n + 1) ^ d0 + 6 * ((n + 1) ^ 2 + 1)) ≤ (1144 + C0) * ((K + 1) ^ 2 * (n + 1) ^ (d0 + 6)) := by
  have hX1 : 1 ≤ (K + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hb2 : (n + 1) ^ 2 ≤ (n + 1) ^ (d0 + 6) := Nat.pow_le_pow_right (by omega) (by omega)
  have hbd : (n + 1) ^ d0 ≤ (n + 1) ^ (d0 + 6) := Nat.pow_le_pow_right (by omega) (by omega)
  have hk2 : (2 * K + 1) ^ 2 ≤ 4 * (K + 1) ^ 2 := by
    rw [show 4 * (K + 1) ^ 2 = (2 * K + 2) ^ 2 by ring]; exact Nat.pow_le_pow_left (by omega) 2
  have hk1 : 2 * K + 1 ≤ 2 * (K + 1) ^ 2 := by
    have : K + 1 ≤ (K + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
    omega
  have hY1 : 1 ≤ (n + 1) ^ (d0 + 6) := Nat.one_le_pow _ _ (by omega)
  generalize (n + 1) ^ (d0 + 6) = Y at *
  generalize (K + 1) ^ 2 = X at *
  generalize (n + 1) ^ 2 = B at *
  generalize (n + 1) ^ d0 = Bd at *
  generalize (2 * K + 1) ^ 2 = Q at *
  have e1 : Q * B ≤ 4 * (X * Y) := by
    calc Q * B ≤ (4 * X) * Y := Nat.mul_le_mul hk2 hb2
      _ = 4 * (X * Y) := by ring
  have e2 : B ≤ X * Y := le_trans hb2 (Nat.le_mul_of_pos_left _ (by omega))
  have e3 : Bd ≤ X * Y := le_trans hbd (Nat.le_mul_of_pos_left _ (by omega))
  have e4 : X ≤ X * Y := Nat.le_mul_of_pos_right _ (by omega)
  have e6 : C0 * Bd ≤ C0 * (X * Y) := Nat.mul_le_mul_left _ e3
  have e7 : 20 * Q * B = 20 * (Q * B) := by ring
  rw [e7, add_mul]
  generalize X * Y = Z at *
  generalize C0 * Z = W at *
  generalize C0 * Bd = V at *
  generalize Q * B = U at *
  omega
theorem MW_A2 (K n C0 d0 : ℕ) : 6 + (1000 * (n + 1) ^ 6 + 10 * (K + 1) ^ 2 + 4 * (2 * K + 1) + 10) ≤
    (1144 + C0) * ((K + 1) ^ 2 * (n + 1) ^ (d0 + 6)) := by
  have hX1 : 1 ≤ (K + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hY1 : 1 ≤ (n + 1) ^ (d0 + 6) := Nat.one_le_pow _ _ (by omega)
  have hb6 : (n + 1) ^ 6 ≤ (n + 1) ^ (d0 + 6) := Nat.pow_le_pow_right (by omega) (by omega)
  have hk1 : 2 * K + 1 ≤ 2 * (K + 1) ^ 2 := by
    have : K + 1 ≤ (K + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
    omega
  generalize (n + 1) ^ (d0 + 6) = Y at *
  generalize (K + 1) ^ 2 = X at *
  generalize (n + 1) ^ 6 = B at *
  have e2 : B ≤ X * Y := le_trans hb6 (Nat.le_mul_of_pos_left _ (by omega))
  have e3 : X ≤ X * Y := Nat.le_mul_of_pos_right _ (by omega)
  rw [add_mul]
  generalize X * Y = Z at *
  generalize C0 * Z = W at *
  omega
theorem MW_A3 (K n C0 d0 : ℕ) :
    1 + (2 * K + 1) * ((1144 + C0) * ((K + 1) ^ 2 * (n + 1) ^ (d0 + 6))) ≤
    (2289 + 2 * C0) * (K + 1) ^ (d0 + 6) * (n + 1) ^ (d0 + 6) := by
  have hY1 : 1 ≤ (n + 1) ^ (d0 + 6) := Nat.one_le_pow _ _ (by omega)
  have hK3 : (K + 1) ^ 3 ≤ (K + 1) ^ (d0 + 6) := Nat.pow_le_pow_right (by omega) (by omega)
  have hK1 : 1 ≤ (K + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have e : (2 * K + 1) * ((1144 + C0) * ((K + 1) ^ 2 * (n + 1) ^ (d0 + 6))) ≤
      (2288 + 2 * C0) * ((K + 1) ^ 3 * (n + 1) ^ (d0 + 6)) := by
    have : (2 * K + 1) ≤ 2 * (K + 1) := by omega
    calc (2 * K + 1) * ((1144 + C0) * ((K + 1) ^ 2 * (n + 1) ^ (d0 + 6)))
        ≤ (2 * (K + 1)) * ((1144 + C0) * ((K + 1) ^ 2 * (n + 1) ^ (d0 + 6))) :=
          Nat.mul_le_mul_right _ this
      _ = (2288 + 2 * C0) * ((K + 1) ^ 3 * (n + 1) ^ (d0 + 6)) := by ring
  have f : (K + 1) ^ 3 * (n + 1) ^ (d0 + 6) ≤ (K + 1) ^ (d0 + 6) * (n + 1) ^ (d0 + 6) :=
    Nat.mul_le_mul_right _ hK3
  have g : 1 ≤ (K + 1) ^ 3 * (n + 1) ^ (d0 + 6) := Nat.mul_le_mul hK1 hY1
  calc 1 + (2 * K + 1) * ((1144 + C0) * ((K + 1) ^ 2 * (n + 1) ^ (d0 + 6)))
      ≤ (2289 + 2 * C0) * ((K + 1) ^ 3 * (n + 1) ^ (d0 + 6)) := by
        have h1 : (2289 + 2 * C0) * ((K + 1) ^ 3 * (n + 1) ^ (d0 + 6)) =
            (K + 1) ^ 3 * (n + 1) ^ (d0 + 6) +
              (2288 + 2 * C0) * ((K + 1) ^ 3 * (n + 1) ^ (d0 + 6)) := by ring
        rw [h1]; omega
    _ ≤ (2289 + 2 * C0) * ((K + 1) ^ (d0 + 6) * (n + 1) ^ (d0 + 6)) := Nat.mul_le_mul_left _ f
    _ = (2289 + 2 * C0) * (K + 1) ^ (d0 + 6) * (n + 1) ^ (d0 + 6) := by ring
namespace MWork
variable {n : ℕ}
theorem edges_card_le (E : Finset (Sym2 (Fin n))) : E.card ≤ (n + 1) ^ 2 := by
  have h1 : E.card ≤ Fintype.card (Sym2 (Fin n)) := Finset.card_le_univ E
  have h2 : Fintype.card (Sym2 (Fin n)) ≤ Fintype.card (Fin n × Fin n) :=
    Fintype.card_le_of_surjective (fun p : Fin n × Fin n => s(p.1, p.2)) (by
      intro z; induction z using Sym2.ind with
      | h a b => exact ⟨(a, b), rfl⟩)
  simp only [Fintype.card_prod, Fintype.card_fin] at h2
  nlinarith
theorem receive_work [MetricSpace (Fin n)] (f : TreeProcedure n) (I : RequestInput n)
    (st : PhaseState n) (ep : ArrivalEpoch) (C0 d0 : ℕ)
    (hf : ∀ A : Finset (Fin n), A.Nonempty → (f A).2 ≤ C0 * (n + 1) ^ d0)
    (hp : st.pending ⊆ I.ids) (he : ep.requests ⊆ I.ids) :
    (receiveEpoch f I st ep).work ≤ st.work +
      (20 * (2 * I.ids.card + 1) ^ 2 * (n + 1) ^ 2 + 4 * st.log.length + 5 +
        C0 * (n + 1) ^ d0 + 6 * ((n + 1) ^ 2 + 1)) ∧
    (receiveEpoch f I st ep).pending ⊆ I.ids ∧
    (receiveEpoch f I st ep).log.length ≤ st.log.length + 1 := by
  classical
  have hc1 : st.pending.card ≤ I.ids.card := Finset.card_le_card hp
  have hc2 : ep.requests.card ≤ I.ids.card := Finset.card_le_card he
  have hsq : (st.pending.card + ep.requests.card + 1) ^ 2 ≤ (2 * I.ids.card + 1) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have hin : 20 * (st.pending.card + ep.requests.card + 1) ^ 2 * (n + 1) ^ 2 ≤
      20 * (2 * I.ids.card + 1) ^ 2 * (n + 1) ^ 2 := by
    apply Nat.mul_le_mul_right; omega
  have hlog : ∀ (hits : Finset ℕ),
      (if hits = ∅ then st.log else st.log ++ [⟨ep.time, [st.anchor], hits⟩]).length ≤
        st.log.length + 1 := by
    intro hits; split_ifs <;> simp
  set away := ep.requests \ ep.requests.filter fun q => I.location q = st.anchor with haway
  have haw : away ⊆ I.ids := fun q hq => he (Finset.mem_sdiff.1 hq).1
  by_cases hP : st.pending ∪ away = ∅
  · unfold receiveEpoch
    simp only [← haway, hP, if_true, dite_true, ↓reduceDIte]
    refine ⟨?_, hp, hlog _⟩
    omega
  · unfold receiveEpoch
    simp only [← haway, hP, if_false, dite_false, ↓reduceDIte]
    refine ⟨?_, Finset.union_subset hp haw, hlog _⟩
    have h1 := hf (insert st.anchor ((st.pending ∪ away).image I.location))
      (Finset.insert_nonempty _ _)
    have h2 := edges_card_le (f (insert st.anchor ((st.pending ∪ away).image I.location))).1.edges
    omega
theorem fire_work [MetricSpace (Fin n)] (ρ : ℝ) (I : RequestInput n) (st : PhaseState n)
    (hp : st.pending ⊆ I.ids) :
    (fireTimer ρ I st).work ≤ st.work +
      (1000 * (n + 1) ^ 6 + 10 * (I.ids.card + 1) ^ 2 + 4 * st.log.length + 10) ∧
    (fireTimer ρ I st).pending ⊆ I.ids ∧
    (fireTimer ρ I st).log.length ≤ st.log.length + 1 := by
  classical
  have hc1 : st.pending.card ≤ I.ids.card := Finset.card_le_card hp
  have hsq : (st.pending.card + 1) ^ 2 ≤ (I.ids.card + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  unfold fireTimer
  split
  · exact ⟨by omega, hp, by omega⟩
  · rename_i q _
    refine ⟨?_, by simp, by simp⟩
    dsimp only
    have := openTraversal_work_le st.current st.anchor (I.location q)
    omega
theorem drive_work [MetricSpace (Fin n)] (ρ : ℝ) (f : TreeProcedure n) (I : RequestInput n)
    (C0 d0 : ℕ) (hf : ∀ A : Finset (Fin n), A.Nonempty → (f A).2 ≤ C0 * (n + 1) ^ d0) (M : ℕ)
    (hM : 6 + (20 * (2 * I.ids.card + 1) ^ 2 * (n + 1) ^ 2 + 4 * (2 * I.ids.card + 1) + 5 +
        C0 * (n + 1) ^ d0 + 6 * ((n + 1) ^ 2 + 1)) ≤ M)
    (hM' : 6 + (1000 * (n + 1) ^ 6 + 10 * (I.ids.card + 1) ^ 2 + 4 * (2 * I.ids.card + 1) + 10)
        ≤ M) :
    ∀ (fuel : ℕ) (eps : List ArrivalEpoch) (st : PhaseState n),
      (∀ ep ∈ eps, ep.requests ⊆ I.ids) → st.pending ⊆ I.ids →
      st.log.length + fuel ≤ 2 * I.ids.card + 1 →
      (drive ρ f I fuel eps st).state.work ≤ st.work + fuel * M := by
  intro fuel
  induction fuel with
  | zero => intro eps st _ _ _; simp [drive]
  | succ k ih =>
    intro eps st heps hp hlen
    have hlen' : st.log.length ≤ 2 * I.ids.card + 1 := by omega
    have hrec : ∀ (ep : ArrivalEpoch), ep.requests ⊆ I.ids → ∀ rest : List ArrivalEpoch,
        (∀ e ∈ rest, e.requests ⊆ I.ids) →
        (drive ρ f I k rest (receiveEpoch f I { st with work := st.work + 6 } ep)).state.work ≤
          st.work + (k + 1) * M := by
      intro ep hep rest hrest
      obtain ⟨w1, w2, w3⟩ := receive_work f I { st with work := st.work + 6 } ep C0 d0 hf hp hep
      have := ih rest _ hrest w2 (by simp at w3 ⊢; omega)
      simp only at w1 w3
      have : st.log.length * 4 ≤ (2 * I.ids.card + 1) * 4 := Nat.mul_le_mul_right _ hlen'
      rw [Nat.succ_mul]
      omega
    have hfire : ∀ es : List ArrivalEpoch, (∀ e ∈ es, e.requests ⊆ I.ids) →
        (drive ρ f I k es (fireTimer ρ I { st with work := st.work + 6 })).state.work ≤
          st.work + (k + 1) * M := by
      intro es hes
      obtain ⟨w1, w2, w3⟩ := fire_work ρ I { st with work := st.work + 6 } hp
      have := ih es _ hes w2 (by simp at w3 ⊢; omega)
      simp only at w1 w3
      have : st.log.length * 4 ≤ (2 * I.ids.card + 1) * 4 := Nat.mul_le_mul_right _ hlen'
      rw [Nat.succ_mul]
      omega
    unfold drive
    simp only
    rcases hd : installedDeadline ρ st with _ | c <;> rcases eps with _ | ⟨ep, rest⟩
    · simp
    · exact hrec ep (heps ep (by simp)) rest (fun e he => heps e (by simp [he]))
    · exact hfire [] (by simp)
    · simp only
      split_ifs
      · exact hrec ep (heps ep (by simp)) rest (fun e he => heps e (by simp [he]))
      · exact hfire _ heps
theorem stream_sub (I : RequestInput n) : ∀ ep ∈ arrivalStream I, ep.requests ⊆ I.ids := by
  classical
  intro ep hep
  unfold arrivalStream at hep
  obtain ⟨t, _, rfl⟩ := List.mem_map.1 hep
  exact Finset.filter_subset _ _
end MWork
open MWork in
theorem solution (ρ : ℝ) (f : ∀ n, MetricSpace (Fin n) → TreeProcedure n)
    (hf : PolynomialTreeWork f) : PolynomialPhaseWork ρ f := by
  obtain ⟨C0, d0, hC0, hf⟩ := hf
  refine ⟨2289 + 2 * C0, d0 + 6, by omega, ?_⟩
  intro n m I
  letI : MetricSpace (Fin n) := m
  have hw := drive_work ρ (f n m) I C0 d0 (fun A hA => hf n m A hA)
    ((1144 + C0) * ((I.ids.card + 1) ^ 2 * (n + 1) ^ (d0 + 6)))
    (MW_A1 _ _ _ _) (MW_A2 _ _ _ _)
    (2 * I.ids.card + 1) (arrivalStream I) (initialState I) (stream_sub I) (by simp [initialState])
    (by simp [initialState])
  have hw0 : (initialState I).work = 1 := rfl
  unfold phaseRun
  rw [hw0] at hw
  exact le_trans hw (MW_A3 _ _ _ _)

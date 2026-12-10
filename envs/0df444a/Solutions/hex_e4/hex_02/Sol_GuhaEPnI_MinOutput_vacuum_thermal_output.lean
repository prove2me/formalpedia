-- Prove2me | solution 1 for GuhaEPnI.MinOutput.vacuum_thermal_output
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T11:54:10.850507+00:00
-- url     : https://prove2.me/submissions/159df7bf-c639-4960-bde2-9b1171343823

/- Copyright (c) 2026 Max Petersen (@mvp593). Released under Apache 2.0 license. -/
import Mathlib
import Definitions.hex_5c.hex_9e.Def_EntropyPhotonNumber
import Definitions.hex_20.hex_84.Def_GuhaEPnI_MinOutput_States
import Definitions.hex_e7.hex_b6.Def_OAI_Analysis_QuantumTrace_Basic
import Definitions.hex_44.hex_8d.Def_OAI_InformationTheory_PhotonNumber_SpectralLog
import Definitions.hex_58.hex_64.Def_OAI_InformationTheory_PhotonNumber_Entropy
import Definitions.hex_78.hex_04.Def_OAI_InformationTheory_PhotonNumber_Continuity

open OAI.EntropyPhotonNumber
open scoped ComplexConjugate

theorem coeff_sq_aux {η : ℝ} (hη : η ∈ Set.Icc 0 1) (k e : ℕ) :
    (oneModeBeamCoefficient η k e 0 (k+e)) ^ 2 = ((k+e).choose k : ℝ) * (1-η) ^ k * η ^ e := by
  have ht : k + e = 0 + (k+e) := by ring
  have hcoeff : oneModeBeamCoefficient η k e 0 (k+e) =
      Real.sqrt (((k.factorial : ℝ) * e.factorial) / (k+e).factorial) *
      ((k+e).choose k : ℝ) * (Real.sqrt (1-η)) ^ k * (Real.sqrt η) ^ e := by
    unfold oneModeBeamCoefficient
    rw [if_pos ht]
    norm_num [Finset.sum_range_one]
    ring_nf
  rw [hcoeff]
  have hchoose : (((k+e).choose k : ℝ)) ^ 2 * (((k.factorial : ℝ) * e.factorial) / (k+e).factorial)
      = ((k+e).choose k : ℝ) := by
    have hc : ((k+e).choose k : ℝ) * (k.factorial : ℝ) * (e.factorial : ℝ) = ((k+e).factorial : ℝ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ k+e by omega)
      -- h : (k+e).choose k * k! * e! = (k+e)!
      have h2 : (k+e).choose k * k.factorial * e.factorial = (k+e).factorial := by
        have he : k + e - k = e := by omega
        rw [he] at h; exact h
      exact_mod_cast h2
    have hpos : ((k+e).factorial : ℝ) ≠ 0 := by positivity
    field_simp
    nlinarith [hc]
  have hsqrt : (Real.sqrt (((k.factorial : ℝ) * e.factorial) / (k+e).factorial)) ^ 2
      * (((k+e).choose k : ℝ)) ^ 2 = ((k+e).choose k : ℝ) := by
    rw [Real.sq_sqrt (by positivity)]
    rw [mul_comm]
    exact hchoose
  calc (Real.sqrt (((k.factorial : ℝ) * e.factorial) / (k+e).factorial) *
        ((k+e).choose k : ℝ) * (Real.sqrt (1-η)) ^ k * (Real.sqrt η) ^ e) ^ 2
      = ((Real.sqrt (((k.factorial : ℝ) * e.factorial) / (k+e).factorial)) ^ 2 * (((k+e).choose k : ℝ)) ^ 2)
        * ((Real.sqrt (1-η)) ^ k) ^ 2 * ((Real.sqrt η) ^ e) ^ 2 := by ring
    _ = ((k+e).choose k : ℝ) * ((1-η) ^ k) * (η ^ e) := by
        rw [hsqrt]
        have h1 : ((Real.sqrt (1-η)) ^ k) ^ 2 = (1-η) ^ k := by
          rw [← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt (by linarith [hη.2])]
        have h2 : ((Real.sqrt η) ^ e) ^ 2 = η ^ e := by
          rw [← pow_mul, mul_comm e 2, pow_mul, Real.sq_sqrt hη.1]
        rw [h1, h2]
    _ = ((k+e).choose k : ℝ) * (1-η) ^ k * η ^ e := by ring

theorem one_d_aux {η K : ℝ} (hη : η ∈ Set.Icc 0 1) (hK : 0 ≤ K) (k : ℕ) :
    (∑' e : ℕ, ((k+e).choose k : ℝ) * (1-η) ^ k * η ^ e * (K ^ (k+e) / (K+1) ^ (k+e+1)))
      = ((1-η)*K) ^ k / (((1-η)*K) + 1) ^ (k+1) := by
  set q : ℝ := K / (K+1) with hqdef
  have hK1 : (0:ℝ) < K+1 := by linarith
  have hq_pos : 0 ≤ q := by rw [hqdef]; positivity
  have hηq_nonneg : 0 ≤ η * q := mul_nonneg hη.1 hq_pos
  have hηq_lt : η * q < 1 := by
    have hq_lt : q < 1 := by rw [hqdef]; exact (div_lt_one hK1).mpr (by linarith)
    calc η * q ≤ 1 * q := by exact mul_le_mul_of_nonneg_right hη.2 hq_pos
      _ = q := one_mul _
      _ < 1 := hq_lt
  have hnorm : ‖η * q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hηq_nonneg]; exact hηq_lt
  have hterm : ∀ e : ℕ, ((k+e).choose k : ℝ) * (1-η) ^ k * η ^ e * (K ^ (k+e) / (K+1) ^ (k+e+1))
      = ((1-η) ^ k * q ^ k / (K+1)) * (((e+k).choose k : ℝ) * (η * q) ^ e) := by
    intro e
    have hK1ne : (K+1 : ℝ) ≠ 0 := ne_of_gt hK1
    rw [hqdef, pow_add, pow_add]
    rw [show (η * (K / (K+1))) ^ e = η ^ e * (K ^ e / (K+1) ^ e) by rw [mul_pow, div_pow]]
    have hchoose_eq : ((k+e).choose k : ℝ) = ((e+k).choose k : ℝ) := by rw [add_comm k e]
    rw [hchoose_eq]
    rw [div_pow]
    field_simp
    rw [pow_add]
    ring
  rw [tsum_congr hterm, tsum_mul_left, tsum_choose_mul_geometric_of_norm_lt_one k hnorm]
  have hK1ne : (K+1 : ℝ) ≠ 0 := ne_of_gt hK1
  have hMne : (((1-η)*K) + 1 : ℝ) ≠ 0 := by
    have hh : 0 ≤ (1-η)*K := mul_nonneg (by linarith [hη.2]) hK
    linarith
  have h1mq : (1 : ℝ) - η * q = (((1-η)*K) + 1) / (K+1) := by
    rw [hqdef]; field_simp; ring
  rw [h1mq, div_pow]
  -- goal: (1-η)^k * q^k/(K+1) * (1 / (((1-η)K+1)/(K+1))^(k+1)) = ...
  have hq_eq : q ^ k = K ^ k / (K+1) ^ k := by rw [hqdef, div_pow]
  have hpow : (((1-η)*K + 1) / (K+1)) ^ (k+1) = (((1-η)*K + 1) ^ (k+1)) / ((K+1) ^ (k+1)) := by rw [div_pow]
  rw [hpow]
  field_simp
  rw [mul_pow]
  ring

set_option maxHeartbeats 800000 in
theorem prod_aux {n : ℕ} {f : Fin n → ℕ → ℝ} (hf : ∀ j, Summable (f j)) (hfn : ∀ j m, 0 ≤ f j m) :
    Summable (fun e : Fin n → ℕ => ∏ j, f j (e j)) ∧ (∑' e : Fin n → ℕ, ∏ j, f j (e j)) = ∏ j, ∑' m, f j m := by
  induction n with
  | zero =>
    constructor
    · have : (fun e : Fin 0 → ℕ => ∏ j, f j (e j)) = fun _ => 1 := by funext e; simp
      rw [this]
      have hsub : Function.support (fun _ : Fin 0 → ℕ => (1:ℝ)) ⊆ {0} := by
        intro x hx
        rw [Set.mem_singleton_iff]
        funext j; exact j.elim0
      exact summable_of_hasFiniteSupport (Set.Finite.subset (Set.finite_singleton 0) hsub)
    · simp
  | succ n ih =>
    obtain ⟨ihs, iht⟩ := ih (f := fun j : Fin n => f (Fin.succ j)) (fun j => hf (Fin.succ j)) (fun j m => hfn (Fin.succ j) m)
    have hpair : Summable (fun p : ℕ × (Fin n → ℕ) => f 0 p.1 * ∏ j, f (Fin.succ j) (p.2 j)) :=
      (hf 0).mul_of_nonneg ihs (fun m => hfn 0 m) (fun e => Finset.prod_nonneg (fun j _ => hfn (Fin.succ j) (e j)))
    have hcons : Summable (fun p : ℕ × (Fin n → ℕ) => ∏ j, f j ((Fin.consEquiv (fun _ : Fin (n+1) => ℕ)) p j)) := by
      refine hpair.congr (fun p => ?_)
      simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    constructor
    · exact ((Fin.consEquiv (fun _ : Fin (n+1) => ℕ)).summable_iff).mp hcons
    · have htsum_pair : (∑' c : ℕ × (Fin n → ℕ), ∏ j, f j ((Fin.consEquiv (fun _ : Fin (n+1) => ℕ)) c j))
          = ∑' c : ℕ × (Fin n → ℕ), f 0 c.1 * ∏ j, f (Fin.succ j) (c.2 j) := by
        apply tsum_congr; intro c
        simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [← (Fin.consEquiv (fun _ : Fin (n+1) => ℕ)).tsum_eq, htsum_pair, hpair.tsum_prod]
      simp only [Fin.prod_univ_succ]
      have hstep : ∀ b : ℕ, (∑' c : Fin n → ℕ, f 0 b * ∏ j, f (Fin.succ j) (c j))
          = f 0 b * (∏ j, ∑' m, f (Fin.succ j) m) := by
        intro b
        rw [tsum_mul_left, iht]
      simp_rw [hstep]
      rw [← tsum_mul_right]

def zsplit {n : ℕ} (k e : NumberIndex n) : SectorSplit k e := fun j => ⟨0, by omega⟩

theorem solution (n : ℕ) (η K : ℝ) (hη : η ∈ Set.Icc 0 1)
    (hK : 0 ≤ K) (ρA ρB : State n) (hA : GuhaEPnI.MinOutput.IsVacuum ρA)
    (hB : GuhaEPnI.MinOutput.IsThermal K ρB) :
    (∃ ρC : State n, IsBeamSplitterOutput η ρA ρB ρC) ∧
    (∀ ρC : State n, IsBeamSplitterOutput η ρA ρB ρC →
      GuhaEPnI.MinOutput.IsThermal ((1 - η) * K) ρC) := by
  constructor
  · exact ⟨beamOutput η hη ρA ρB, beamOutput_spec η hη ρA ρB⟩
  · intro ρC hC k l
    have hHasSum := hC k l
    -- outputBlock formula
    have hblock : ∀ e : NumberIndex n, outputBlock η ρA ρB k l e =
        if k = l then
          (((∏ j, (oneModeBeamCoefficient η (k j) (e j) 0 (k j + e j)) ^ 2
            * (K ^ (k j + e j) / (K+1) ^ (k j + e j + 1))) : ℝ) : ℂ)
        else 0 := by
      intro e
      unfold outputBlock
      -- collapse inner sum over b, then outer over a, using vacuum entries
      have hterm : ∀ (a : SectorSplit k e) (b : SectorSplit l e),
          (beamCoefficient η k e (splitLeft a) (splitRight a) : ℂ) *
            entry ρA.op (splitLeft a) (splitLeft b) *
            entry ρB.op (splitRight a) (splitRight b) *
            (beamCoefficient η l e (splitLeft b) (splitRight b) : ℂ)
          = if a = zsplit k e ∧ b = zsplit l e then
              (beamCoefficient η k e (splitLeft a) (splitRight a) : ℂ) *
                entry ρB.op (splitRight a) (splitRight b) *
                (beamCoefficient η l e (splitLeft b) (splitRight b) : ℂ)
            else 0 := by
        intro a b
        by_cases hab : a = zsplit k e ∧ b = zsplit l e
        · obtain ⟨rfl, rfl⟩ := hab
          rw [if_pos ⟨rfl, rfl⟩]
          have hl1 : splitLeft (zsplit k e) = 0 := by funext j; simp [splitLeft, zsplit]
          have hl2 : splitLeft (zsplit l e) = 0 := by funext j; simp [splitLeft, zsplit]
          rw [hl1, hl2, hA 0 0]
          simp
        · rw [if_neg hab]
          have hA0 : entry ρA.op (splitLeft a) (splitLeft b) = 0 := by
            rw [hA (splitLeft a) (splitLeft b)]
            rw [if_neg]
            rintro ⟨h1, h2⟩
            apply hab
            constructor
            · funext j
              have hj : (a j : ℕ) = 0 := by
                have h2 := congrFun h1 j
                simp only [splitLeft, Pi.zero_apply] at h2
                exact h2
              exact Fin.eq_of_val_eq (by simp [zsplit, hj])
            · funext j
              have hj : (b j : ℕ) = 0 := by
                have h2' := congrFun h2 j
                simp only [splitLeft, Pi.zero_apply] at h2'
                exact h2'
              exact Fin.eq_of_val_eq (by simp [zsplit, hj])
          rw [hA0]; simp
      simp_rw [hterm]
      -- sum over a,b of ite: only a=zsplit k e, b=zsplit l e survives
      rw [Finset.sum_eq_single (zsplit k e)]
      · rw [Finset.sum_eq_single (zsplit l e)]
        · simp only [↓reduceIte, and_true]
          -- now splitLeft zsplit = 0, splitRight = k+e etc.
          have hl1 : splitLeft (zsplit k e) = 0 := by funext j; simp [splitLeft, zsplit]
          have hl2 : splitLeft (zsplit l e) = 0 := by funext j; simp [splitLeft, zsplit]
          have hr1 : splitRight (zsplit k e) = fun j => k j + e j := by funext j; simp [splitRight, zsplit]
          have hr2 : splitRight (zsplit l e) = fun j => l j + e j := by funext j; simp [splitRight, zsplit]
          rw [hl1, hl2, hr1, hr2, hB (fun j => k j + e j) (fun j => l j + e j)]
          by_cases hkl : k = l
          · subst hkl
            simp only [↓reduceIte]
            -- beamCoefficient η k e 0 (k+e) = ∏ oneMode...
            have hbc : beamCoefficient η k e 0 (fun j => k j + e j)
                = ∏ j, oneModeBeamCoefficient η (k j) (e j) 0 (k j + e j) := rfl
            rw [hbc]
            push_cast
            rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
            apply Finset.prod_congr rfl
            intro j _
            ring
          · have hne : (fun j => k j + e j) ≠ (fun j => l j + e j) := by
              intro hh; apply hkl; funext j
              have := congrFun hh j; omega
            simp [hne, hkl]
        · intro b _ hb
          simp [hb]
        · simp
      · intro a _ ha
        rw [Finset.sum_eq_zero]
        intro b _
        simp [ha]
      · simp
    -- HasSum via one_d + prod_aux
    by_cases hkl : k = l
    · subst hkl
      -- real HasSum over e of the product formula, then cast to ℂ
      have hreal : HasSum (fun e : NumberIndex n =>
          ∏ j, ((k j + e j).choose (k j) : ℝ) * (1-η) ^ (k j) * η ^ (e j)
            * (K ^ (k j + e j) / (K+1) ^ (k j + e j + 1)))
          (∏ j, ((1-η)*K) ^ (k j) / (((1-η)*K) + 1) ^ (k j + 1)) := by
        have hprod := prod_aux (f := fun j m => ((k j + m).choose (k j) : ℝ) * (1-η) ^ (k j) * η ^ m
            * (K ^ (k j + m) / (K+1) ^ (k j + m + 1)))
          (fun j => by
            -- summable: factor as const * choose-geometric summable
            have hnorm : ‖η * (K / (K+1))‖ < 1 := by
              have hK1 : (0:ℝ) < K+1 := by linarith
              have hq : K / (K+1) < 1 := (div_lt_one hK1).mpr (by linarith)
              have hnn : 0 ≤ η * (K / (K+1)) := mul_nonneg hη.1 (by positivity)
              rw [Real.norm_eq_abs, abs_of_nonneg hnn]
              calc η * (K / (K+1)) ≤ 1 * (K / (K+1)) := by
                    apply mul_le_mul_of_nonneg_right hη.2 (by positivity)
                _ = K / (K+1) := one_mul _
                _ < 1 := hq
            have hs := summable_choose_mul_geometric_of_norm_lt_one (k j) hnorm
            -- term = const_j * ((m + k j).choose (k j) * (η*q)^m) up to ring; use congr
            refine Summable.congr (hs.mul_left (((1-η) ^ (k j)) * (K ^ (k j) / (K+1) ^ (k j + 1)))) ?_
            intro m
            have hK1ne : (K+1 : ℝ) ≠ 0 := by linarith
            rw [pow_add, pow_add, mul_pow, div_pow]
            field_simp
            rw [add_comm m (k j)]
            ring)
          (fun j m => mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith [hη.2]) _)) (pow_nonneg hη.1 _)) (div_nonneg (pow_nonneg hK _) (pow_nonneg (by linarith) _)))
        obtain ⟨hsumm, htsum⟩ := hprod
        have htsum2 : (∏ j, ∑' m, ((k j + m).choose (k j) : ℝ) * (1-η) ^ (k j) * η ^ m
            * (K ^ (k j + m) / (K+1) ^ (k j + m + 1)))
            = ∏ j, ((1-η)*K) ^ (k j) / (((1-η)*K) + 1) ^ (k j + 1) :=
          Finset.prod_congr rfl (fun j _ => one_d_aux hη hK (k j))
        convert hsumm.hasSum using 1
        rw [htsum, htsum2]
      -- cast to complex HasSum and uniqueness
      have hHasC : HasSum (outputBlock η ρA ρB k k)
          (((∏ j, ((1-η)*K) ^ (k j) / (((1-η)*K) + 1) ^ (k j + 1)) : ℝ) : ℂ) := by
        have hcast := hreal.mapL (Complex.ofRealCLM)
        have hfun : outputBlock η ρA ρB k k
            = fun e => Complex.ofRealCLM (∏ j, ((k j + e j).choose (k j) : ℝ) * (1-η) ^ (k j) * η ^ (e j)
                * (K ^ (k j + e j) / (K+1) ^ (k j + e j + 1))) := by
          funext e
          rw [hblock e]
          simp only [↓reduceIte, Complex.ofRealCLM_apply]
          congr 1
          apply Finset.prod_congr rfl
          intro j _
          rw [coeff_sq_aux hη (k j) (e j)]
        rw [hfun]
        simpa using hcast
      have hentry : entry ρC.op k k = (((∏ j, ((1-η)*K) ^ (k j) / (((1-η)*K) + 1) ^ (k j + 1)) : ℝ) : ℂ) :=
        hHasSum.unique hHasC
      rw [hentry, if_pos rfl]
    · have hHas0 : HasSum (outputBlock η ρA ρB k l) 0 := by
        have hz : ∀ e, outputBlock η ρA ρB k l e = 0 := by
          intro e; rw [hblock e, if_neg hkl]
        exact hasSum_zero.congr_fun hz
      have hentry : entry ρC.op k l = 0 := hHasSum.unique hHas0
      rw [hentry, if_neg hkl]

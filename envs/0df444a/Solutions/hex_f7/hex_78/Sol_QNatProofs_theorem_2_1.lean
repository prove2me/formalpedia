-- Prove2me | solution 1 for QNatProofs.theorem_2_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:13:43.080696+00:00
-- url     : https://prove2.me/submissions/f74d44e2-338d-492a-ae4e-65403489fd8b

import Mathlib
import Definitions.hex_91.hex_21.Def_QNatProofs_IsPRAL
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Theorems.hex_5b.hex_3f.Thm_Turing_TM2ComputableInPolyTime_comp_of_polytime

set_option autoImplicit false

namespace T21

open OAI.MetricKMedian.Binary

/-- A finite-state transducer which decodes `encStr (1ⁿ0 1^λ0 s)` and deletes the block `1^λ0`:
state `none` is a sink; `some (p, false)` expects a tag bit and `some (p, true)` a payload bit in
phase `p` (`0`: copy `1ⁿ0`, `1`: skip `1^λ0`, `2`: copy `s`). -/
abbrev stripT : Transducer where
  Q := Option (Fin 3 × Bool)
  initial := some (0, false)
  next q b := match q with
    | none => (none, [])
    | some (p, false) => if b then (some (p, true), []) else (none, [])
    | some (p, true) =>
        if p = 0 then ((if b then some (0, false) else some (1, false)), [b])
        else if p = 1 then ((if b then some (1, false) else some (2, false)), [])
        else (some (2, false), [b])
  finish _ := []

/-- the payload of a self-delimiting code: each bit `b` written as `1b` -/
def pairs (x : List Bool) : List Bool := x.flatMap (fun b => [true, b])

theorem pairs_append (x y : List Bool) : pairs (x ++ y) = pairs x ++ pairs y := by
  simp [pairs, List.flatMap_append]

theorem run_cons (q : stripT.Q) (b : Bool) (xs : List Bool) :
    stripT.run q (b :: xs) = (stripT.next q b).2 ++ stripT.run (stripT.next q b).1 xs := rfl

theorem run_nil (q : stripT.Q) : stripT.run q [] = [] := rfl

theorem next_tag (p : Fin 3) : stripT.next (some (p, false)) true = (some (p, true), []) := rfl
theorem next_end (p : Fin 3) : stripT.next (some (p, false)) false = (none, []) := rfl
theorem next_p0 (b : Bool) : stripT.next (some (0, true)) b =
    ((if b then some (0, false) else some (1, false)), [b]) := rfl
theorem next_p1 (b : Bool) : stripT.next (some (1, true)) b =
    ((if b then some (1, false) else some (2, false)), []) := rfl
theorem next_p2 (b : Bool) : stripT.next (some (2, true)) b = (some (2, false), [b]) := rfl

theorem run_phase2 (s : List Bool) :
    stripT.run (some (2, false)) (pairs s ++ [false]) = s := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    have h1 : pairs (b :: s) ++ [false] = true :: b :: (pairs s ++ [false]) := by
      simp [pairs]
    rw [h1, run_cons, next_tag, run_cons, next_p2, ih]
    rfl

theorem run_phase1 (lam : ℕ) (rest : List Bool) :
    stripT.run (some (1, false)) (pairs (List.replicate lam true ++ [false]) ++ rest) =
      stripT.run (some (2, false)) rest := by
  induction lam with
  | zero =>
    have h1 : pairs (List.replicate 0 true ++ [false]) ++ rest = true :: false :: rest := by
      simp [pairs]
    rw [h1, run_cons, next_tag, run_cons, next_p1]
    rfl
  | succ m ih =>
    have h1 : pairs (List.replicate (m + 1) true ++ [false]) ++ rest =
        true :: true :: (pairs (List.replicate m true ++ [false]) ++ rest) := by
      simp [pairs, List.replicate_succ]
    rw [h1, run_cons, next_tag, run_cons, next_p1]
    simp only [if_true, List.nil_append]
    exact ih

theorem run_phase0 (n : ℕ) (rest : List Bool) :
    stripT.run (some (0, false)) (pairs (List.replicate n true ++ [false]) ++ rest) =
      List.replicate n true ++ [false] ++ stripT.run (some (1, false)) rest := by
  induction n with
  | zero =>
    have h1 : pairs (List.replicate 0 true ++ [false]) ++ rest = true :: false :: rest := by
      simp [pairs]
    rw [h1, run_cons, next_tag, run_cons, next_p0]
    rfl
  | succ m ih =>
    have h1 : pairs (List.replicate (m + 1) true ++ [false]) ++ rest =
        true :: true :: (pairs (List.replicate m true ++ [false]) ++ rest) := by
      simp [pairs, List.replicate_succ]
    rw [h1, run_cons, next_tag, run_cons, next_p0]
    simp only [if_true, List.nil_append]
    rw [ih]
    simp [List.replicate_succ]

theorem strip_correct (n lam : ℕ) (s : List Bool) :
    stripT.run stripT.initial (PPADSIS.SubexpSIS.encStr (QAlgorithms.Complexity.encNat n ++
      QAlgorithms.Complexity.encNat lam ++ s)) = QAlgorithms.Complexity.encNat n ++ s := by
  have h : PPADSIS.SubexpSIS.encStr (QAlgorithms.Complexity.encNat n ++
      QAlgorithms.Complexity.encNat lam ++ s) =
      pairs (List.replicate n true ++ [false]) ++
        (pairs (List.replicate lam true ++ [false]) ++ (pairs s ++ [false])) := by
    simp only [PPADSIS.SubexpSIS.encStr, QAlgorithms.Complexity.encNat, pairs,
      List.flatMap_append, List.append_assoc]
  rw [h]
  show stripT.run (some (0, false)) _ = _
  rw [run_phase0, run_phase1, run_phase2]
  simp [QAlgorithms.Complexity.encNat]

theorem strip_poly : QAlgorithms.Complexity.PolyTimeComputable (stripT.run stripT.initial) :=
  ⟨stripT.program.stock⟩


open QNatProofs QAlgorithms MeasureTheory Filter

theorem length_bitsBE (w a : ℕ) : (PPADSIS.SubexpSIS.bitsBE w a).length = w := by
  induction w with
  | zero => rfl
  | succ w ih => simp [PPADSIS.SubexpSIS.bitsBE, ih]

theorem length_al (T n : ℕ) (ψ : EuclideanSpace ℂ (Qubits n)) :
    (al T ψ).length = T * 2 ^ (n + 1) := by
  simp only [al, List.length_flatMap, List.length_append, length_bitsBE]
  simp [List.map_const', List.sum_replicate, List.length_finRange]
  ring

theorem haar_ne_top (n : ℕ) (X : Set (sphere n)) : haar n X ≠ ⊤ := by
  refine ne_top_of_le_ne_top (b := haar n Set.univ) ?_ (measure_mono (Set.subset_univ X))
  have : haar n Set.univ ≤ 1 := by
    simp only [haar, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_le_one _
  exact ne_top_of_le_ne_top ENNReal.one_ne_top this

theorem coinAvg_of_eq_zero {k : ℕ} (hk : k = 0) (f : (Fin k → Bool) → ℝ) :
    PPADSIS.SubexpSIS.coinAvg k f = f (fun i => absurd i.2 (by omega)) := by
  subst hk
  simp only [PPADSIS.SubexpSIS.coinAvg, pow_zero, div_one]
  rw [Fintype.sum_unique]
  exact congrArg f (Subsingleton.elim _ _)

theorem ofFn_of_eq_zero {k : ℕ} (hk : k = 0) (g : Fin k → Bool) : List.ofFn g = [] := by
  apply List.eq_nil_of_length_eq_zero
  rw [List.length_ofFn, hk]

theorem main {S : Set Gate} (C : CircuitClass S) (ε : ℕ → ℝ) (𝒟 : PRALFamilyData)
    (hPRAL : IsPRAL 𝒟) (hprep : EffApproxPreparable 𝒟 C ε) :
    ¬ ∃ P : PromiseProperty, P.IsNatural ∧ P.IsUseful C ε := by
  rintro ⟨P, hnat, huse⟩
  obtain ⟨-, -, -, -, ⟨Fn, hFpoly, τ, hτ⟩, ⟨c, hc, hlarge⟩⟩ := hnat
  obtain ⟨hprob, hsec⟩ := hPRAL
  obtain ⟨q, hq⟩ := hprep
  -- the distinguisher: decode the input, drop `1^λ0`, and run the constructive test
  have hMpoly : QAlgorithms.Complexity.PolyTimeComputable (Fn ∘ stripT.run stripT.initial) :=
    Turing.TM2ComputableInPolyTime.comp_of_polytime stripT.program.stock hFpoly.some
  let A : PPADSIS.SubexpSIS.CoinAlg pralCode :=
    ⟨0, fun a cs => (Fn ∘ stripT.run stripT.initial) (PPADSIS.SubexpSIS.encStr (pralCode a) ++ cs)⟩
  have hA : A.IsPPT := ⟨Fn ∘ stripT.run stripT.initial, hMpoly, fun a cs _ => rfl⟩
  have hrun : ∀ (n lam : ℕ) (s : List Bool), A.run (n, lam, s) [] =
      Fn (QAlgorithms.Complexity.encNat n ++ s) := by
    intro n lam s
    show Fn (stripT.run stripT.initial (PPADSIS.SubexpSIS.encStr (pralCode (n, lam, s)) ++ [])) = _
    rw [List.append_nil]
    unfold pralCode
    rw [strip_correct]
  have hnc : ∀ a, A.numCoins a = 0 := fun a => by
    simp [PPADSIS.SubexpSIS.CoinAlg.numCoins, A]
  have hprob1 : ∀ (n lam : ℕ) (s : List Bool), Fn (QAlgorithms.Complexity.encNat n ++ s) = [true] →
      A.prob (n, lam, s) (· = [true]) = 1 := by
    intro n lam s hs
    unfold PPADSIS.SubexpSIS.CoinAlg.prob
    rw [coinAvg_of_eq_zero (hnc (n, lam, s)), if_pos]
    rw [ofFn_of_eq_zero (hnc (n, lam, s)), hrun, hs]
  have hprob0 : ∀ (n lam : ℕ) (s : List Bool), Fn (QAlgorithms.Complexity.encNat n ++ s) ≠ [true] →
      A.prob (n, lam, s) (· = [true]) = 0 := by
    intro n lam s hs
    unfold PPADSIS.SubexpSIS.CoinAlg.prob
    rw [coinAvg_of_eq_zero (hnc (n, lam, s)), if_neg]
    rw [ofFn_of_eq_zero (hnc (n, lam, s)), hrun]
    exact hs
  -- parameters `λ(n) = L n + 1`, `T(n) = τ(n)`
  set L : ℕ := ⌈c⌉₊ + 1 with hL
  let lamF : ℕ → ℕ := fun n => L * n + 1
  let TF : ℕ → ℕ := fun n => τ.eval n
  have hlamPoly : PolyBounded lamF :=
    ⟨Polynomial.C L * Polynomial.X + 1, fun n => by simp [lamF]⟩
  have hTPoly : PolyBounded TF := ⟨τ, fun n => le_rfl⟩
  have hev := hsec A hA lamF TF hlamPoly hTPoly
  -- eventually every state in the support of the PRAL distribution is a NO-state
  have hsupp : ∀ᶠ n in atTop, ∀ ψ ∈ (𝒟 n (lamF n) (TF n)).support,
      (ψ : EuclideanSpace ℂ (Qubits n)) ∈ P.no n := by
    by_contra hcon
    rw [Filter.not_eventually] at hcon
    have hne : ∀ n, ((𝒟 n (lamF n) (TF n)).support).Nonempty := fun n =>
      Measure.nonempty_support (by
        intro h0
        have := (hprob n (lamF n) (TF n)).measure_univ
        rw [h0] at this
        simp at this)
    classical
    let ψf : (n : ℕ) → sphere n := fun n =>
      if h : ∃ ψ ∈ (𝒟 n (lamF n) (TF n)).support, (ψ : EuclideanSpace ℂ (Qubits n)) ∉ P.no n
      then h.choose else (hne n).some
    have hψsupp : ∀ n, ψf n ∈ (𝒟 n (lamF n) (TF n)).support := by
      intro n
      simp only [ψf]
      split_ifs with h
      · exact h.choose_spec.1
      · exact (hne n).some_mem
    have hfam : ∃ q' : Polynomial ℕ, ∀ n, ∃ (w : ℕ) (cc : Circuit S (n + w)), cc ∈ C (n + w) ∧
        cc.size ≤ q'.eval n ∧ ApproxPrepares cc (ψf n : EuclideanSpace ℂ (Qubits n)) (ε n) := by
      refine ⟨q.comp (Polynomial.X + (Polynomial.C L * Polynomial.X + 1) + τ), fun n => ?_⟩
      obtain ⟨w, cc, hcc, hsize, hap⟩ := hq n (lamF n) (TF n) (ψf n) (hψsupp n)
      refine ⟨w, cc, hcc, ?_, hap⟩
      have : (q.comp (Polynomial.X + (Polynomial.C L * Polynomial.X + 1) + τ)).eval n =
          q.eval (n + lamF n + TF n) := by
        simp [Polynomial.eval_comp, lamF, TF]
      rw [this]
      exact hsize
    have hgood := huse ψf hfam
    obtain ⟨n, hbad, hgoodn⟩ := (hcon.and_eventually hgood).exists
    have hex : ∃ ψ ∈ (𝒟 n (lamF n) (TF n)).support,
        (ψ : EuclideanSpace ℂ (Qubits n)) ∉ P.no n := by
      by_contra hne'
      apply hbad
      intro ψ hψ
      by_contra hψno
      exact hne' ⟨ψ, hψ, hψno⟩
    have hψf : ψf n = hex.choose := by
      simp only [ψf]
      rw [dif_pos hex]
    rw [hψf] at hgoodn
    exact hex.choose_spec.2 hgoodn
  -- the main contradiction at one large `n`
  obtain ⟨n, hn1, hn2, hn3⟩ := (hev.and (hsupp.and hlarge)).exists
  have hT := hτ n (TF n) le_rfl
  have hD0 : alProb (𝒟 n (lamF n) (TF n)) (TF n)
      (fun s => A.prob (n, lamF n, s) (· = [true])) = 0 := by
    unfold alProb
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hs : Fn (QAlgorithms.Complexity.encNat n ++ List.ofFn s) = [true]
    · have hz : (𝒟 n (lamF n) (TF n))
          {ψ | al (TF n) (ψ : EuclideanSpace ℂ (Qubits n)) = List.ofFn s} = 0 := by
        refine measure_mono_null (fun ψ hψ => ?_) (Measure.measure_compl_support)
        intro hψs
        have hfalse := hT.2 _ (hn2 ψ hψs)
        have hψ' : al (TF n) (ψ : EuclideanSpace ℂ (Qubits n)) = List.ofFn s := hψ
        rw [hψ', hs] at hfalse
        exact absurd hfalse (by decide)
      rw [hz, ENNReal.toReal_zero, zero_mul]
    · dsimp only
      rw [hprob0 n (lamF n) _ hs, mul_zero]
  set Y : Set (sphere n) := ((↑) : sphere n → EuclideanSpace ℂ (Qubits n)) ⁻¹' P.yes n with hYdef
  set good : Finset (Fin (TF n * 2 ^ (n + 1)) → Bool) := Finset.univ.filter
    (fun s => Fn (QAlgorithms.Complexity.encNat n ++ List.ofFn s) = [true]) with hgood
  have hYsub : Y ⊆ ⋃ s ∈ good, {ψ : sphere n | al (TF n) (ψ : EuclideanSpace ℂ (Qubits n)) =
      List.ofFn s} := by
    intro ψ hψ
    have hlen := length_al (TF n) n (ψ : EuclideanSpace ℂ (Qubits n))
    let s₀ : Fin (TF n * 2 ^ (n + 1)) → Bool := fun i =>
      (al (TF n) (ψ : EuclideanSpace ℂ (Qubits n))).getD i false
    have hs₀ : List.ofFn s₀ = al (TF n) (ψ : EuclideanSpace ℂ (Qubits n)) := by
      apply List.ext_getElem
      · rw [List.length_ofFn, hlen]
      · intro i h₁ h₂
        rw [List.getElem_ofFn]
        simp only [s₀]
        rw [List.getD_eq_getElem _ _ h₂]
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    refine ⟨s₀, ?_, hs₀.symm⟩
    simp only [hgood, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hs₀]
    exact hT.1 _ hψ
  have hH : (haar n Y).toReal ≤ alProb (haar n) (TF n)
      (fun s => A.prob (n, lamF n, s) (· = [true])) := by
    have hsum : alProb (haar n) (TF n) (fun s => A.prob (n, lamF n, s) (· = [true])) =
        ∑ s ∈ good, (haar n {ψ : sphere n | al (TF n) (ψ : EuclideanSpace ℂ (Qubits n)) =
          List.ofFn s}).toReal := by
      unfold alProb
      rw [hgood, Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ => ?_
      dsimp only
      split_ifs with hs
      · rw [hprob1 n (lamF n) _ hs, mul_one]
      · rw [hprob0 n (lamF n) _ hs, mul_zero]
    rw [hsum, ← ENNReal.toReal_sum (fun s _ => haar_ne_top n _)]
    refine ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun s _ => haar_ne_top n _) ?_
    exact (measure_mono hYsub).trans (measure_biUnion_finset_le _ _)
  have hY : (2 : ℝ) ^ (-(c * (n : ℝ))) ≤ (haar n Y).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal (haar_ne_top n _)).1 hn3
  rw [hD0, zero_sub, abs_neg] at hn1
  have h1 : (2 : ℝ) ^ (-(c * (n : ℝ))) ≤ (2 : ℝ) ^ (-(lamF n : ℝ)) :=
    hY.trans (hH.trans ((le_abs_self _).trans hn1))
  have h2 : (2 : ℝ) ^ (-(lamF n : ℝ)) < (2 : ℝ) ^ (-(c * (n : ℝ))) := by
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    have hcL : c ≤ (⌈c⌉₊ : ℝ) := Nat.le_ceil c
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have : ((lamF n : ℕ) : ℝ) = ((⌈c⌉₊ : ℝ) + 1) * n + 1 := by
      simp only [lamF, hL]; push_cast; ring
    rw [this]
    nlinarith
  linarith

end T21

open QNatProofs
open QAlgorithms

/-- **Theorem 2.1 (Quantum natural-proofs barrier)** (Li, Parham, *Natural proofs for quantum
state preparation lower bounds*, arXiv:2610.06826 (held copy sha256 b604fa11…), p.10): "Let `C` be a
quantum circuit model and let `ε : ℕ → [0, 1)`. Suppose there exists a PRAL family `{D_{n,λ,T}}`
that is efficiently `ε`-approximate `C`-preparable. Then there are no natural promise properties
that are `ε`-useful against `C_poly`." -/
theorem solution {S : Set Gate} (C : CircuitClass S) (ε : ℕ → ℝ) (𝒟 : PRALFamilyData)
    (hPRAL : IsPRAL 𝒟) (hprep : EffApproxPreparable 𝒟 C ε) :
    ¬ ∃ P : PromiseProperty, P.IsNatural ∧ P.IsUseful C ε :=
  T21.main C ε 𝒟 hPRAL hprep

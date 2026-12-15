-- Prove2me | solution 1 for SimpleOmega94.local_conc_step9
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T23:37:16.525769+00:00
-- url     : https://prove2.me/submissions/d57ce0f8-1d32-45c9-bf93-9ecdfe0fb86f

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Theorems.hex_92.hex_52.Thm_SimpleOmega94_local_conc_step4
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Log

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94.LocalConcStep9

/-! ### Section 1: Prefix-Free Binary & Elias-Gamma Codecs for Gather-Tree `auxB` -/

private def p9_natToFixed : ℕ → ℕ → List Bool
  | 0, _ => []
  | L + 1, n => (n % 2 == 1) :: p9_natToFixed L (n / 2)

private lemma p9_natToFixed_length (L n : ℕ) : (p9_natToFixed L n).length = L := by
  induction L generalizing n with
  | zero => rfl
  | succ L ih => simp [p9_natToFixed, ih]

private def p9_fixedToNat : ℕ → List Bool → Option (ℕ × List Bool)
  | 0, bs => some (0, bs)
  | _ + 1, [] => none
  | L + 1, b :: bs =>
    match p9_fixedToNat L bs with
    | none => none
    | some (v, rest) => some ((if b then 1 else 0) + 2 * v, rest)

private lemma p9_fixed_roundtrip (L : ℕ) :
    ∀ (n : ℕ) (rest : List Bool), n < 2 ^ L →
      p9_fixedToNat L (p9_natToFixed L n ++ rest) = some (n, rest) := by
  induction L with
  | zero =>
    intro n rest hn
    have hn0 : n = 0 := by simp at hn; omega
    subst hn0; rfl
  | succ L ih =>
    intro n rest hn
    have hdiv : n / 2 < 2 ^ L := by
      have : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ, mul_comm]
      omega
    simp only [p9_natToFixed, List.cons_append, p9_fixedToNat]
    rw [ih (n / 2) rest hdiv]
    simp only [Option.some.injEq, Prod.mk.injEq, and_true]
    by_cases h : n % 2 = 1
    · simp [h]; omega
    · have h0 : n % 2 = 0 := by omega
      simp [h0]; omega

private def p9_natToGamma (n : ℕ) : List Bool :=
  let m := n + 1
  let k := Nat.log 2 m
  List.replicate k false ++ true :: p9_natToFixed k (m - 2 ^ k)

private lemma p9_natToGamma_length (n : ℕ) :
    (p9_natToGamma n).length ≤ 2 * (Nat.log 2 n + 1) + 1 := by
  dsimp only [p9_natToGamma]
  rw [List.length_append, List.length_replicate, List.length_cons, p9_natToFixed_length]
  have hlog : Nat.log 2 (n + 1) ≤ Nat.log 2 n + 1 := by
    by_cases hn : n = 0
    · subst hn; simp
    · have hlt : n + 1 < 2 ^ (Nat.log 2 n + 2) := by
        have h1 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
        have h2 : 2 ^ (Nat.log 2 n + 2) = 2 * 2 ^ (Nat.log 2 n + 1) := by rw [pow_succ, mul_comm]
        have h3 : 1 ≤ 2 ^ (Nat.log 2 n + 1) := Nat.one_le_pow _ _ (by norm_num)
        omega
      exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) hlt)
  omega

private def p9_gammaToNatAux : ℕ → List Bool → Option (ℕ × List Bool)
  | _, [] => none
  | k, false :: bs => p9_gammaToNatAux (k + 1) bs
  | k, true :: bs =>
    match p9_fixedToNat k bs with
    | none => none
    | some (r, rest) => some (2 ^ k + r - 1, rest)

private def p9_gammaToNat (bs : List Bool) : Option (ℕ × List Bool) :=
  p9_gammaToNatAux 0 bs

private lemma p9_gammaToNatAux_rep (j k : ℕ) (bs : List Bool) :
    p9_gammaToNatAux j (List.replicate k false ++ bs) = p9_gammaToNatAux (j + k) bs := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, p9_gammaToNatAux]
    rw [ih (j + 1)]
    have : j + 1 + k = j + (k + 1) := by omega
    rw [this]

private lemma p9_gamma_roundtrip (n : ℕ) (rest : List Bool) :
    p9_gammaToNat (p9_natToGamma n ++ rest) = some (n, rest) := by
  dsimp only [p9_gammaToNat, p9_natToGamma]
  rw [List.append_assoc, p9_gammaToNatAux_rep, zero_add]
  simp only [List.cons_append, p9_gammaToNatAux]
  have hlt : n + 1 - 2 ^ Nat.log 2 (n + 1) < 2 ^ Nat.log 2 (n + 1) := by
    have h1 : n + 1 < 2 ^ (Nat.log 2 (n + 1) + 1) := Nat.lt_pow_succ_log_self (by norm_num) (n + 1)
    have h2 : 2 ^ (Nat.log 2 (n + 1) + 1) = 2 * 2 ^ Nat.log 2 (n + 1) := by rw [pow_succ, mul_comm]
    omega
  have hge : 2 ^ Nat.log 2 (n + 1) ≤ n + 1 := Nat.pow_log_le_self 2 (by omega)
  rw [p9_fixed_roundtrip _ _ rest hlt]
  simp only [Option.some.injEq, Prod.mk.injEq, and_true]
  omega

private def p9_packGammaList : List ℕ → List Bool
  | [] => []
  | a :: as => p9_natToGamma a ++ p9_packGammaList as

private def p9_unpackGammaList : ℕ → List Bool → Option (List ℕ × List Bool)
  | 0, bs => some ([], bs)
  | k + 1, bs =>
    match p9_gammaToNat bs with
    | none => none
    | some (a, bs1) =>
      match p9_unpackGammaList k bs1 with
      | none => none
      | some (as, rest) => some (a :: as, rest)

private lemma p9_gammaList_roundtrip (l : List ℕ) (rest : List Bool) :
    p9_unpackGammaList l.length (p9_packGammaList l ++ rest) = some (l, rest) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.length_cons, p9_packGammaList, List.append_assoc, p9_unpackGammaList]
    rw [p9_gamma_roundtrip]; dsimp only
    rw [ih]

private lemma p9_packGammaList_length (l : List ℕ) (M : ℕ) (hl : ∀ a ∈ l, a ≤ M) :
    (p9_packGammaList l).length ≤ l.length * (2 * (Nat.log 2 M + 1) + 1) := by
  induction l with
  | nil => simp [p9_packGammaList]
  | cons a as ih =>
    simp only [p9_packGammaList, List.length_append, List.length_cons]
    have h1 := p9_natToGamma_length a
    have hlog : Nat.log 2 a ≤ Nat.log 2 M := Nat.log_mono_right (hl a (List.mem_cons_self ..))
    have h2 := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have hmul : (as.length + 1) * (2 * (Nat.log 2 M + 1) + 1) =
        as.length * (2 * (Nat.log 2 M + 1) + 1) + (2 * (Nat.log 2 M + 1) + 1) := by ring
    omega

private def p9_packPairs (L1 L2 : ℕ) : List (ℕ × ℕ) → List Bool
  | [] => []
  | p :: ps => p9_natToFixed L1 p.1 ++ p9_natToFixed L2 p.2 ++ p9_packPairs L1 L2 ps

private def p9_unpackPairs (L1 L2 : ℕ) : ℕ → List Bool → Option (List (ℕ × ℕ) × List Bool)
  | 0, bs => some ([], bs)
  | k + 1, bs =>
    match p9_fixedToNat L1 bs with
    | none => none
    | some (a, bs1) =>
      match p9_fixedToNat L2 bs1 with
      | none => none
      | some (b, bs2) =>
        match p9_unpackPairs L1 L2 k bs2 with
        | none => none
        | some (ps, rest) => some ((a, b) :: ps, rest)

private lemma p9_pairs_roundtrip (L1 L2 : ℕ) (ps : List (ℕ × ℕ)) (rest : List Bool)
    (hbd : ∀ p ∈ ps, p.1 < 2 ^ L1 ∧ p.2 < 2 ^ L2) :
    p9_unpackPairs L1 L2 ps.length (p9_packPairs L1 L2 ps ++ rest) = some (ps, rest) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hp := hbd p (List.mem_cons_self ..)
    simp only [List.length_cons, p9_packPairs, List.append_assoc, p9_unpackPairs]
    rw [p9_fixed_roundtrip L1 p.1 _ hp.1]; dsimp only
    rw [p9_fixed_roundtrip L2 p.2 _ hp.2]; dsimp only
    rw [ih (fun q hq => hbd q (List.mem_cons_of_mem _ hq))]

private lemma p9_packPairs_length (L1 L2 : ℕ) (ps : List (ℕ × ℕ)) :
    (p9_packPairs L1 L2 ps).length = ps.length * (L1 + L2) := by
  induction ps with
  | nil => simp [p9_packPairs]
  | cons p ps ih =>
    simp only [p9_packPairs, List.length_append, List.length_cons, p9_natToFixed_length, ih]
    ring

private def p9_readMask : ℕ → List Bool → Option (List Bool × List Bool)
  | 0, bs => some ([], bs)
  | _ + 1, [] => none
  | k + 1, b :: bs =>
    match p9_readMask k bs with
    | none => none
    | some (ms, rest) => some (b :: ms, rest)

private lemma p9_readMask_roundtrip (ms rest : List Bool) :
    p9_readMask ms.length (ms ++ rest) = some (ms, rest) := by
  induction ms with
  | nil => rfl
  | cons b ms ih => simp [p9_readMask, ih]

private def p9_packTreeAux (D_c M_ch K_hub C_D : ℕ)
    (w_min myColVal jVal : ℕ) (mask : List Bool)
    (wList : List ℕ) (extCS : List (ℕ × ℕ)) (uVal : ℕ) (hubAux : List Bool) : List Bool :=
  let L_C := Nat.log 2 C_D + 1
  let L_M := Nat.log 2 M_ch + 1
  let L_D := Nat.log 2 D_c + 1
  let L_U := Nat.log 2 (2 * K_hub) + 1
  p9_natToGamma w_min ++
  p9_natToFixed L_C myColVal ++
  p9_natToFixed L_M jVal ++
  mask ++
  p9_packGammaList wList ++
  p9_packPairs L_C L_D extCS ++
  p9_natToFixed L_U uVal ++
  hubAux

private def p9_unpackTreeAux (D_c M_ch K_hub C_D : ℕ) (bs : List Bool) :
    Option (ℕ × ℕ × ℕ × List Bool × List ℕ × List (ℕ × ℕ) × ℕ × List Bool) :=
  let L_C := Nat.log 2 C_D + 1
  let L_M := Nat.log 2 M_ch + 1
  let L_D := Nat.log 2 D_c + 1
  let L_U := Nat.log 2 (2 * K_hub) + 1
  match p9_gammaToNat bs with
  | none => none
  | some (w_min, bs1) =>
    match p9_fixedToNat L_C bs1 with
    | none => none
    | some (myColVal, bs2) =>
      match p9_fixedToNat L_M bs2 with
      | none => none
      | some (jVal, bs3) =>
        match p9_readMask K_hub bs3 with
        | none => none
        | some (mask, bs4) =>
          let k := mask.count true
          match p9_unpackGammaList k bs4 with
          | none => none
          | some (wList, bs5) =>
            match p9_unpackPairs L_C L_D k bs5 with
            | none => none
            | some (extCS, bs6) =>
              match p9_fixedToNat L_U bs6 with
              | none => none
              | some (uVal, hubAux) =>
                some (w_min, myColVal, jVal, mask, wList, extCS, uVal, hubAux)

private lemma p9_lt_two_pow_log_succ (a b : ℕ) (hab : a < b) : a < 2 ^ (Nat.log 2 b + 1) :=
  lt_trans hab (Nat.lt_pow_succ_log_self (by norm_num) b)

private lemma p9_treeAux_roundtrip (D_c M_ch K_hub C_D : ℕ)
    (w_min myColVal jVal : ℕ) (mask : List Bool)
    (wList : List ℕ) (extCS : List (ℕ × ℕ)) (uVal : ℕ) (hubAux : List Bool)
    (hCol : myColVal < C_D) (hJ : jVal < M_ch)
    (hMlen : mask.length = K_hub)
    (hWlen : wList.length = mask.count true)
    (hElen : extCS.length = mask.count true)
    (hEbd : ∀ p ∈ extCS, p.1 < C_D ∧ p.2 < D_c)
    (hU : uVal < 2 * K_hub) :
    p9_unpackTreeAux D_c M_ch K_hub C_D
      (p9_packTreeAux D_c M_ch K_hub C_D w_min myColVal jVal mask wList extCS uVal hubAux) =
    some (w_min, myColVal, jVal, mask, wList, extCS, uVal, hubAux) := by
  dsimp only [p9_unpackTreeAux, p9_packTreeAux]
  simp only [List.append_assoc]
  rw [p9_gamma_roundtrip]; dsimp only
  rw [p9_fixed_roundtrip _ _ _ (p9_lt_two_pow_log_succ _ _ hCol)]; dsimp only
  rw [p9_fixed_roundtrip _ _ _ (p9_lt_two_pow_log_succ _ _ hJ)]; dsimp only
  rw [← hMlen, p9_readMask_roundtrip]; dsimp only
  rw [← hWlen, p9_gammaList_roundtrip]; dsimp only
  rw [hWlen, ← hElen, p9_pairs_roundtrip _ _ _ _ (fun p hp =>
    ⟨p9_lt_two_pow_log_succ _ _ (hEbd p hp).1, p9_lt_two_pow_log_succ _ _ (hEbd p hp).2⟩)]; dsimp only
  rw [hMlen, p9_fixed_roundtrip _ _ _ (p9_lt_two_pow_log_succ _ _ hU)]

private def p9_B_aux (D_c M_ch K_hub C_D : ℕ) : ℕ :=
  let L_C := Nat.log 2 C_D + 1
  let L_M := Nat.log 2 M_ch + 1
  let L_D := Nat.log 2 D_c + 1
  let L_U := Nat.log 2 (2 * K_hub) + 1
  5 + L_C + L_M + L_U + K_hub * (4 + L_C + L_D)

private lemma p9_packTreeAux_length (D_c M_ch K_hub C_D : ℕ)
    (w_min myColVal jVal : ℕ) (mask : List Bool)
    (wList : List ℕ) (extCS : List (ℕ × ℕ)) (uVal : ℕ) (hubAux : List Bool)
    (maxW : ℕ)
    (hMlen : mask.length = K_hub)
    (hWlen : wList.length ≤ K_hub) (hElen : extCS.length ≤ K_hub)
    (hWbd : ∀ a ∈ wList, a ≤ maxW) :
    2 + (p9_packTreeAux D_c M_ch K_hub C_D w_min myColVal jVal mask wList extCS uVal hubAux).length ≤
      p9_B_aux D_c M_ch K_hub C_D * (Nat.log 2 (max w_min maxW) + 1) + hubAux.length := by
  dsimp only [p9_packTreeAux, p9_B_aux]
  set L_C := Nat.log 2 C_D + 1
  set L_M := Nat.log 2 M_ch + 1
  set L_D := Nat.log 2 D_c + 1
  set L_U := Nat.log 2 (2 * K_hub) + 1
  set Lg := Nat.log 2 (max w_min maxW) + 1
  have hLg1 : 1 ≤ Lg := Nat.succ_pos _
  simp only [List.length_append, p9_natToFixed_length, p9_packPairs_length, hMlen]
  have h1 : (p9_natToGamma w_min).length ≤ 2 * Lg + 1 := by
    have := p9_natToGamma_length w_min
    have hlm : Nat.log 2 w_min ≤ Nat.log 2 (max w_min maxW) := Nat.log_mono_right (le_max_left _ _)
    omega
  have h2 : (p9_packGammaList wList).length ≤ K_hub * (2 * Lg + 1) := by
    have h2a := p9_packGammaList_length wList maxW hWbd
    have hlm : Nat.log 2 maxW ≤ Nat.log 2 (max w_min maxW) := Nat.log_mono_right (le_max_right _ _)
    exact le_trans h2a (Nat.mul_le_mul hWlen (by omega))
  have h3 : extCS.length * (L_C + L_D) ≤ K_hub * (L_C + L_D) := Nat.mul_le_mul_right _ hElen
  have h4 : L_C + L_M + L_U ≤ (L_C + L_M + L_U) * Lg := Nat.le_mul_of_pos_right _ hLg1
  have h5 : K_hub * (2 * Lg + 1) + K_hub + K_hub * (L_C + L_D) ≤ K_hub * (4 + L_C + L_D) * Lg := by
    have h5a : 2 * Lg + 1 + 1 + (L_C + L_D) ≤ (4 + L_C + L_D) * Lg := by
      have : (2 + L_C + L_D) ≤ (2 + L_C + L_D) * Lg := Nat.le_mul_of_pos_right _ hLg1
      nlinarith only [hLg1, this]
    calc K_hub * (2 * Lg + 1) + K_hub + K_hub * (L_C + L_D)
        = K_hub * (2 * Lg + 1 + 1 + (L_C + L_D)) := by ring
      _ ≤ K_hub * ((4 + L_C + L_D) * Lg) := Nat.mul_le_mul_left K_hub h5a
      _ = K_hub * (4 + L_C + L_D) * Lg := by ring
  have h6 : 2 + (2 * Lg + 1) ≤ 5 * Lg := by omega
  have h7 : (5 + L_C + L_M + L_U + K_hub * (4 + L_C + L_D)) * Lg =
      5 * Lg + (L_C + L_M + L_U) * Lg + K_hub * (4 + L_C + L_D) * Lg := by ring
  omega

/-! ### Section 2: Canonical Gather-Tree Wrapper over `local_conc_step4.2.2.1` (`step4.3`) -/

private structure P9Tree (k : ℕ) (w : Fin k → ℕ) (w_min : ℕ) where
  nNodes : ℕ
  nInt : ℕ
  rootIdx : Fin nNodes
  leafIdx : Fin k → Fin nNodes
  edgeEnd : Fin nInt → Fin nNodes × Fin nNodes
  edgeW : Fin nInt → ℕ
  hnNodes : nNodes ≤ 2 * k
  hnInt : nInt ≤ 2 * k
  hLeafInj : Function.Injective leafIdx
  hNoLoop : ∀ e, (edgeEnd e).1 ≠ (edgeEnd e).2
  hEdgeInj : ∀ e₁ e₂, edgeEnd e₁ = edgeEnd e₂ → e₁ = e₂
  hEdgeW : ∀ e, w_min ≤ edgeW e
  hDeg : ∀ u : Fin nNodes,
    (Finset.univ.filter fun e : Fin nInt => (edgeEnd e).1 = u ∨ (edgeEnd e).2 = u).card +
    (Finset.univ.filter fun i : Fin k => leafIdx i = u).card ≤ 3
  hNodeAr : ∀ u : Fin nNodes,
    (∑ e ∈ Finset.univ.filter (fun e : Fin nInt => (edgeEnd e).1 = u ∨ (edgeEnd e).2 = u), edgeW e) +
    (∑ i ∈ Finset.univ.filter (fun i : Fin k => leafIdx i = u), max (w i) w_min) ≤
      2 * (∑ i : Fin k, w i) + 3 * w_min
  hTotAr : (∑ u : Fin nNodes,
    ((∑ e ∈ Finset.univ.filter (fun e : Fin nInt => (edgeEnd e).1 = u ∨ (edgeEnd e).2 = u), edgeW e) +
     (∑ i ∈ Finset.univ.filter (fun i : Fin k => leafIdx i = u), max (w i) w_min))) ≤
    (2 * Nat.log 2 k + 3) * (∑ i : Fin k, w i) + 6 * k * w_min
  hTable : ∀ (K : Type) [Field K] (hubTable : (∀ i : Fin k, Fin (w i) → Bool) → K),
    ∃ (nodeTable : ∀ (u : Fin nNodes),
        (∀ e : Fin nInt, (edgeEnd e).1 = u ∨ (edgeEnd e).2 = u → Fin (edgeW e) → Bool) →
        (∀ i : Fin k, leafIdx i = u → Fin (max (w i) w_min) → Bool) → K),
      ∀ (ext : ∀ i : Fin k, Fin (max (w i) w_min) → Bool),
        (∑ assign : ∀ e : Fin nInt, Fin (edgeW e) → Bool,
          ∏ u : Fin nNodes, nodeTable u (fun e _ => assign e) (fun i _ => ext i)) =
        if ∀ (i : Fin k) (p : Fin (max (w i) w_min)), w i ≤ p.1 → ext i p = false then
          hubTable (fun i p => ext i ⟨p.1, lt_of_lt_of_le p.2 (le_max_left _ _)⟩)
        else 0

private noncomputable def p9_tree (k : ℕ) (hk : 1 ≤ k) (w : Fin k → ℕ) (w_min : ℕ) (hwm : 1 ≤ w_min) :
    P9Tree k w w_min :=
  Classical.choice (by
    rcases local_conc_step4.2.2.1 k hk w w_min hwm with
      ⟨nNodes, nInt, rootIdx, leafIdx, edgeEnd, edgeW,
       hnNodes, hnInt, hLeafInj, hNoLoop, hEdgeInj, hEdgeW, hDeg, hNodeAr, hTotAr, hTable⟩
    exact ⟨⟨nNodes, nInt, rootIdx, leafIdx, edgeEnd, edgeW,
      hnNodes, hnInt, hLeafInj, hNoLoop, hEdgeInj, hEdgeW, hDeg, hNodeAr, hTotAr, hTable⟩⟩)

private noncomputable def p9_nNodes (k : ℕ) (hk : 1 ≤ k) (w : Fin k → ℕ) (w_min : ℕ) (hwm : 1 ≤ w_min) : ℕ :=
  (p9_tree k hk w w_min hwm).nNodes

private noncomputable def p9_nInt (k : ℕ) (hk : 1 ≤ k) (w : Fin k → ℕ) (w_min : ℕ) (hwm : 1 ≤ w_min) : ℕ :=
  (p9_tree k hk w w_min hwm).nInt

private noncomputable def p9_leafIdx (k : ℕ) (hk : 1 ≤ k) (w : Fin k → ℕ) (w_min : ℕ) (hwm : 1 ≤ w_min) :
    Fin k → Fin (p9_nNodes k hk w w_min hwm) :=
  (p9_tree k hk w w_min hwm).leafIdx

private noncomputable def p9_edgeEnd (k : ℕ) (hk : 1 ≤ k) (w : Fin k → ℕ) (w_min : ℕ) (hwm : 1 ≤ w_min) :
    Fin (p9_nInt k hk w w_min hwm) →
      Fin (p9_nNodes k hk w w_min hwm) × Fin (p9_nNodes k hk w w_min hwm) :=
  (p9_tree k hk w w_min hwm).edgeEnd

private noncomputable def p9_edgeW (k : ℕ) (hk : 1 ≤ k) (w : Fin k → ℕ) (w_min : ℕ) (hwm : 1 ≤ w_min) :
    Fin (p9_nInt k hk w w_min hwm) → ℕ :=
  (p9_tree k hk w w_min hwm).edgeW

private noncomputable def p9_nodeTable (K : Type) [Field K]
    (k : ℕ) (hk : 1 ≤ k) (w : Fin k → ℕ) (w_min : ℕ) (hwm : 1 ≤ w_min)
    (hubTable : (∀ i : Fin k, Fin (w i) → Bool) → K) :
    ∀ u : Fin (p9_nNodes k hk w w_min hwm),
      (∀ e : Fin (p9_nInt k hk w w_min hwm),
        (p9_edgeEnd k hk w w_min hwm e).1 = u ∨ (p9_edgeEnd k hk w w_min hwm e).2 = u →
        Fin (p9_edgeW k hk w w_min hwm e) → Bool) →
      (∀ i : Fin k, p9_leafIdx k hk w w_min hwm i = u → Fin (max (w i) w_min) → Bool) → K :=
  Classical.choose ((p9_tree k hk w w_min hwm).hTable K hubTable)

private lemma p9_nodeTable_spec (K : Type) [Field K]
    (k : ℕ) (hk : 1 ≤ k) (w : Fin k → ℕ) (w_min : ℕ) (hwm : 1 ≤ w_min)
    (hubTable : (∀ i : Fin k, Fin (w i) → Bool) → K)
    (ext : ∀ i : Fin k, Fin (max (w i) w_min) → Bool) :
    (∑ assign : ∀ e : Fin (p9_nInt k hk w w_min hwm), Fin (p9_edgeW k hk w w_min hwm e) → Bool,
      ∏ u : Fin (p9_nNodes k hk w w_min hwm),
        p9_nodeTable K k hk w w_min hwm hubTable u (fun e _ => assign e) (fun i _ => ext i)) =
    if ∀ (i : Fin k) (p : Fin (max (w i) w_min)), w i ≤ p.1 → ext i p = false then
      hubTable (fun i p => ext i ⟨p.1, lt_of_lt_of_le p.2 (le_max_left _ _)⟩)
    else 0 :=
  Classical.choose_spec ((p9_tree k hk w w_min hwm).hTable K hubTable) ext

/-- Canonical slot placement `Fin nNodes → Fin (2 * K_hub)`: active leaf `leafIdx i` maps to
its fixed canonical leaf slot `(eLeaf i).1 < K_hub`, and non-leaf internal nodes map injectively
into `[K_hub, 2 * K_hub)`. -/
private noncomputable def p9_nonLeaves {K_hub : ℕ} (S_act : Finset (Fin K_hub))
    (hk : 1 ≤ S_act.card) (w : Fin S_act.card → ℕ) (w_min : ℕ) (hwm : 1 ≤ w_min) :
    Finset (Fin (p9_nNodes S_act.card hk w w_min hwm)) :=
  Finset.univ.filter fun u => ∀ i : Fin S_act.card, p9_leafIdx S_act.card hk w w_min hwm i ≠ u

private lemma p9_nonLeaves_card_le {K_hub : ℕ} (S_act : Finset (Fin K_hub))
    (hk : 1 ≤ S_act.card) (w : Fin S_act.card → ℕ) (w_min : ℕ) (hwm : 1 ≤ w_min) :
    (p9_nonLeaves S_act hk w w_min hwm).card ≤ K_hub := by
  have hNodes : p9_nNodes S_act.card hk w w_min hwm ≤ 2 * S_act.card :=
    (p9_tree S_act.card hk w w_min hwm).hnNodes
  have hInj : Function.Injective (p9_leafIdx S_act.card hk w w_min hwm) :=
    (p9_tree S_act.card hk w w_min hwm).hLeafInj
  let imgLeaves := Finset.univ.image (p9_leafIdx S_act.card hk w w_min hwm)
  have himg_card : imgLeaves.card = S_act.card := by
    rw [Finset.card_image_of_injective _ hInj, Finset.card_fin]
  have hcompl : p9_nonLeaves S_act hk w w_min hwm = Finset.univ \ imgLeaves := by
    ext u; simp [p9_nonLeaves, imgLeaves]
  have hS_le : S_act.card ≤ K_hub := by
    calc S_act.card ≤ (Finset.univ : Finset (Fin K_hub)).card := Finset.card_le_univ _
      _ = K_hub := Finset.card_fin K_hub
  rw [hcompl, Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, himg_card]
  omega

private noncomputable def p9_slotOf {K_hub : ℕ} (S_act : Finset (Fin K_hub))
    (hk : 1 ≤ S_act.card) (w : Fin S_act.card → ℕ) (w_min : ℕ) (hwm : 1 ≤ w_min)
    (u : Fin (p9_nNodes S_act.card hk w w_min hwm)) : Fin (2 * K_hub) :=
  if hex : ∃ i : Fin S_act.card, p9_leafIdx S_act.card hk w w_min hwm i = u then
    let i := Classical.choose hex
    let pos : Fin K_hub := (S_act.orderIsoOfFin rfl i).1
    ⟨pos.1, by have := pos.2; omega⟩
  else
    let nonL := p9_nonLeaves S_act hk w w_min hwm
    have hu : u ∈ nonL := by
      simp only [nonL, p9_nonLeaves, Finset.mem_filter, Finset.mem_univ, true_and]
      intro i hi; exact hex ⟨i, hi⟩
    let idx := (nonL.orderIsoOfFin rfl).symm ⟨u, hu⟩
    ⟨K_hub + idx.1, by
      have h1 : idx.1 < nonL.card := idx.2
      have h2 : nonL.card ≤ K_hub := p9_nonLeaves_card_le S_act hk w w_min hwm
      omega⟩

private lemma p9_slotOf_leaf {K_hub : ℕ} (S_act : Finset (Fin K_hub))
    (hk : 1 ≤ S_act.card) (w : Fin S_act.card → ℕ) (w_min : ℕ) (hwm : 1 ≤ w_min)
    (i : Fin S_act.card) :
    (p9_slotOf S_act hk w w_min hwm (p9_leafIdx S_act.card hk w w_min hwm i)).1 =
      ((S_act.orderIsoOfFin rfl i).1 : Fin K_hub).1 := by
  have hex : ∃ j : Fin S_act.card,
      p9_leafIdx S_act.card hk w w_min hwm j = p9_leafIdx S_act.card hk w w_min hwm i := ⟨i, rfl⟩
  dsimp only [p9_slotOf]
  rw [dif_pos hex]
  dsimp only
  have hEq : Classical.choose hex = i :=
    (p9_tree S_act.card hk w w_min hwm).hLeafInj (Classical.choose_spec hex)
  rw [hEq]

private lemma p9_slotOf_nonLeaf_ge {K_hub : ℕ} (S_act : Finset (Fin K_hub))
    (hk : 1 ≤ S_act.card) (w : Fin S_act.card → ℕ) (w_min : ℕ) (hwm : 1 ≤ w_min)
    (u : Fin (p9_nNodes S_act.card hk w w_min hwm))
    (hnl : ∀ i : Fin S_act.card, p9_leafIdx S_act.card hk w w_min hwm i ≠ u) :
    K_hub ≤ (p9_slotOf S_act hk w w_min hwm u).1 := by
  have hnex : ¬ ∃ i : Fin S_act.card, p9_leafIdx S_act.card hk w w_min hwm i = u := by
    rintro ⟨i, hi⟩; exact hnl i hi
  dsimp only [p9_slotOf]; rw [dif_neg hnex]; dsimp; omega

private lemma p9_slotOf_injective {K_hub : ℕ} (S_act : Finset (Fin K_hub))
    (hk : 1 ≤ S_act.card) (w : Fin S_act.card → ℕ) (w_min : ℕ) (hwm : 1 ≤ w_min) :
    Function.Injective (p9_slotOf S_act hk w w_min hwm) := by
  intro u₁ u₂ heq
  by_cases h1 : ∃ i : Fin S_act.card, p9_leafIdx S_act.card hk w w_min hwm i = u₁ <;>
  by_cases h2 : ∃ i : Fin S_act.card, p9_leafIdx S_act.card hk w w_min hwm i = u₂
  · obtain ⟨i₁, rfl⟩ := h1; obtain ⟨i₂, rfl⟩ := h2
    have hv := congrArg Fin.val heq
    rw [p9_slotOf_leaf, p9_slotOf_leaf] at hv
    have hi : i₁ = i₂ := (S_act.orderIsoOfFin rfl).injective (Subtype.ext (Fin.ext hv))
    rw [hi]
  · obtain ⟨i₁, rfl⟩ := h1
    have hlt : (p9_slotOf S_act hk w w_min hwm (p9_leafIdx S_act.card hk w w_min hwm i₁)).1 < K_hub := by
      rw [p9_slotOf_leaf]; exact ((S_act.orderIsoOfFin rfl i₁).1 : Fin K_hub).2
    have hge := p9_slotOf_nonLeaf_ge S_act hk w w_min hwm u₂ (fun i hi => h2 ⟨i, hi⟩)
    have hv := congrArg Fin.val heq; omega
  · obtain ⟨i₂, rfl⟩ := h2
    have hlt : (p9_slotOf S_act hk w w_min hwm (p9_leafIdx S_act.card hk w w_min hwm i₂)).1 < K_hub := by
      rw [p9_slotOf_leaf]; exact ((S_act.orderIsoOfFin rfl i₂).1 : Fin K_hub).2
    have hge := p9_slotOf_nonLeaf_ge S_act hk w w_min hwm u₁ (fun i hi => h1 ⟨i, hi⟩)
    have hv := congrArg Fin.val heq; omega
  · have hv := congrArg Fin.val heq
    dsimp only [p9_slotOf] at hv
    rw [dif_neg h1, dif_neg h2] at hv
    dsimp only at hv
    have hidx : ((p9_nonLeaves S_act hk w w_min hwm).orderIsoOfFin rfl).symm
        ⟨u₁, by simp [p9_nonLeaves]; intro i hi; exact h1 ⟨i, hi⟩⟩ =
        ((p9_nonLeaves S_act hk w w_min hwm).orderIsoOfFin rfl).symm
        ⟨u₂, by simp [p9_nonLeaves]; intro i hi; exact h2 ⟨i, hi⟩⟩ :=
      Fin.ext (by omega)
    exact congrArg Subtype.val (((p9_nonLeaves S_act hk w w_min hwm).orderIsoOfFin rfl).symm.injective hidx)

/-- Slot base for chunk `j : Fin M_ch`. -/
private def p9_chunkBase {M_ch : ℕ} (K_anc K_hub K_rel : ℕ) (j : Fin M_ch) : ℕ :=
  K_anc + j.1 * (2 * K_hub + K_rel)

private lemma p9_chunkBase_add_lt {D_c M_ch K_anc K_seam K_rel : ℕ}
    (hDc : K_anc + M_ch * (2 * (K_anc + K_seam + K_rel) + K_rel) ≤ D_c)
    (j : Fin M_ch) (off : ℕ) (hoff : off < 2 * (K_anc + K_seam + K_rel) + K_rel) :
    p9_chunkBase K_anc (K_anc + K_seam + K_rel) K_rel j + off < D_c := by
  dsimp only [p9_chunkBase]
  have h1 : (j.1 + 1) * (2 * (K_anc + K_seam + K_rel) + K_rel) ≤
      M_ch * (2 * (K_anc + K_seam + K_rel) + K_rel) := Nat.mul_le_mul_right _ j.2
  have h2 : (j.1 + 1) * (2 * (K_anc + K_seam + K_rel) + K_rel) =
      j.1 * (2 * (K_anc + K_seam + K_rel) + K_rel) + (2 * (K_anc + K_seam + K_rel) + K_rel) := by ring
  omega

/-- Canonical slot for a relay endpoint `(isPass, idx)` in chunk `j`. -/
private def p9_relSlot {D_c M_ch K_anc K_seam K_rel : ℕ}
    (hDc : K_anc + M_ch * (2 * (K_anc + K_seam + K_rel) + K_rel) ≤ D_c)
    (j : Fin M_ch) (isPass : Bool) (idx : Fin K_rel) : Fin D_c :=
  if isPass then
    ⟨p9_chunkBase K_anc (K_anc + K_seam + K_rel) K_rel j + 2 * (K_anc + K_seam + K_rel) + idx.1, by
      have := p9_chunkBase_add_lt hDc j (2 * (K_anc + K_seam + K_rel) + idx.1) (by have := idx.2; omega)
      omega⟩
  else
    ⟨p9_chunkBase K_anc (K_anc + K_seam + K_rel) K_rel j + (K_anc + K_seam) + idx.1, by
      have := p9_chunkBase_add_lt hDc j (K_anc + K_seam + idx.1) (by have := idx.2; omega)
      omega⟩

/-- Pure `Fin C_D × Fin D_c`-indexed neighbor bandwidth of gather-tree node `u`. -/
private noncomputable def p9_treeNbrBW_CD {D_c M_ch K_anc K_seam K_rel C_D : ℕ}
    (hDc : K_anc + M_ch * (2 * (K_anc + K_seam + K_rel) + K_rel) ≤ D_c)
    (myColCD : Fin C_D) (j : Fin M_ch)
    (S_act : Finset (Fin (K_anc + K_seam + K_rel)))
    (hk : 1 ≤ S_act.card) (w : Fin S_act.card → ℕ) (w_min : ℕ) (hwm : 1 ≤ w_min)
    (leafExtCS : Fin S_act.card → Fin C_D × Fin D_c)
    (u : Fin (p9_nNodes S_act.card hk w w_min hwm))
    (cs : Fin C_D × Fin D_c) : ℕ :=
  let K_hub := K_anc + K_seam + K_rel
  let edgeEnd := p9_edgeEnd S_act.card hk w w_min hwm
  let edgeW := p9_edgeW S_act.card hk w w_min hwm
  let leafIdx := p9_leafIdx S_act.card hk w w_min hwm
  let slotOf := p9_slotOf S_act hk w w_min hwm
  let nodeSlot : Fin (p9_nNodes S_act.card hk w w_min hwm) → Fin D_c := fun v =>
    ⟨p9_chunkBase K_anc K_hub K_rel j + (slotOf v).1,
      p9_chunkBase_add_lt hDc j (slotOf v).1 (by have := (slotOf v).2; omega)⟩
  (∑ e ∈ Finset.univ.filter (fun e : Fin (p9_nInt S_act.card hk w w_min hwm) =>
      ((edgeEnd e).1 = u ∧ (myColCD, nodeSlot (edgeEnd e).2) = cs) ∨
      ((edgeEnd e).2 = u ∧ (myColCD, nodeSlot (edgeEnd e).1) = cs)),
    edgeW e) +
  (∑ i ∈ Finset.univ.filter (fun i : Fin S_act.card => leafIdx i = u ∧ leafExtCS i = cs),
    max (w i) w_min)

/-- Evaluate a gather-tree node `u` directly from its canonical lexicographically ordered `Fin d_out → Bool` port vector. -/
private noncomputable def p9_evalTreeNode {K : Type} [Field K]
    {D_c M_ch K_anc K_seam K_rel C_D : ℕ}
    (hDc : K_anc + M_ch * (2 * (K_anc + K_seam + K_rel) + K_rel) ≤ D_c)
    (hubEvalSym : List Bool → ∀ (k : ℕ) (w : Fin k → ℕ), (∀ i : Fin k, Fin (w i) → Bool) → K)
    (hubAux : List Bool) (myColCD : Fin C_D) (j : Fin M_ch)
    (S_act : Finset (Fin (K_anc + K_seam + K_rel)))
    (hk : 1 ≤ S_act.card) (w : Fin S_act.card → ℕ) (w_min : ℕ) (hwm : 1 ≤ w_min)
    (leafExtCS : Fin S_act.card → Fin C_D × Fin D_c)
    (u : Fin (p9_nNodes S_act.card hk w w_min hwm))
    (d_out : ℕ) (bits : Fin d_out → Bool) : K :=
  let K_hub := K_anc + K_seam + K_rel
  let edgeEnd := p9_edgeEnd S_act.card hk w w_min hwm
  let edgeW := p9_edgeW S_act.card hk w w_min hwm
  let slotOf := p9_slotOf S_act hk w w_min hwm
  let nodeSlot : Fin (p9_nNodes S_act.card hk w w_min hwm) → Fin D_c := fun v =>
    ⟨p9_chunkBase K_anc K_hub K_rel j + (slotOf v).1,
      p9_chunkBase_add_lt hDc j (slotOf v).1 (by have := (slotOf v).2; omega)⟩
  let bw := p9_treeNbrBW_CD hDc myColCD j S_act hk w w_min hwm leafExtCS u
  let prefOf : Fin C_D × Fin D_c → ℕ := fun cs =>
    ∑ cs' ∈ Finset.univ.filter (fun cs' : Fin C_D × Fin D_c =>
      cs'.1.1 * D_c + cs'.2.1 < cs.1.1 * D_c + cs.2.1), bw cs'
  let edgeBits : ∀ e : Fin (p9_nInt S_act.card hk w w_min hwm),
      (edgeEnd e).1 = u ∨ (edgeEnd e).2 = u → Fin (edgeW e) → Bool := fun e _ p =>
    let v := if (edgeEnd e).1 = u then (edgeEnd e).2 else (edgeEnd e).1
    let cs : Fin C_D × Fin D_c := (myColCD, nodeSlot v)
    let subOff : ℕ := ∑ e' ∈ Finset.univ.filter (fun e' : Fin (p9_nInt S_act.card hk w w_min hwm) =>
        e'.1 < e.1 ∧ (((edgeEnd e').1 = u ∧ (edgeEnd e').2 = v) ∨
                      ((edgeEnd e').2 = u ∧ (edgeEnd e').1 = v))), edgeW e'
    let idx := prefOf cs + subOff + p.1
    if h : idx < d_out then bits ⟨idx, h⟩ else false
  let leafBits : ∀ i : Fin S_act.card,
      p9_leafIdx S_act.card hk w w_min hwm i = u → Fin (max (w i) w_min) → Bool := fun i _ p =>
    let idx := prefOf (leafExtCS i) + p.1
    if h : idx < d_out then bits ⟨idx, h⟩ else false
  p9_nodeTable K S_act.card hk w w_min hwm (hubEvalSym hubAux S_act.card w) u edgeBits leafBits

/-! ### Section 3: Universal `evalSym` and Purely Local `compileCell` -/

private noncomputable def p9_evalSym (K : Type) [Field K]
    (D_c M_ch K_anc K_seam K_rel C_D : ℕ)
    (hDc : K_anc + M_ch * (2 * (K_anc + K_seam + K_rel) + K_rel) ≤ D_c)
    (ancEvalSym :
      ∀ (d_out : ℕ) (refDegs : List ℕ), List Bool →
        ((i : Fin refDegs.length) → (Fin (refDegs[i]) → Bool) → K) → (Fin d_out → Bool) → K)
    (hubEvalSym :
      List Bool → ∀ (k : ℕ) (w : Fin k → ℕ), (∀ i : Fin k, Fin (w i) → Bool) → K)
    (d_out : ℕ) (refDegs : List ℕ) (auxB : List Bool)
    (refTables : (i : Fin refDegs.length) → (Fin (refDegs[i]) → Bool) → K)
    (bits : Fin d_out → Bool) : K :=
  let K_hub := K_anc + K_seam + K_rel
  match auxB with
  | false :: false :: rest => ancEvalSym d_out refDegs rest refTables bits
  | false :: true :: rest =>
    match p9_unpackTreeAux D_c M_ch K_hub C_D rest with
    | none => 0
    | some (w_min, myColVal, jVal, mask, wList, extCS, uVal, hubAux) =>
      if hCond : 1 ≤ w_min ∧ myColVal < C_D ∧ jVal < M_ch ∧ mask.length = K_hub then
        let S_act : Finset (Fin K_hub) :=
          Finset.univ.filter fun i : Fin K_hub => mask[i.1]'(hCond.2.2.2.symm ▸ i.2) = true
        if hk : 1 ≤ S_act.card then
          let w : Fin S_act.card → ℕ := fun i => wList.getD i.1 0
          let leafExtCS : Fin S_act.card → Fin C_D × Fin D_c := fun i =>
            let p := extCS.getD i.1 (0, 0)
            if hp : p.1 < C_D ∧ p.2 < D_c then (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩)
            else
              have hS_le : S_act.card ≤ K_hub := (Finset.card_le_univ _).trans (by simp)
              have hDc_pos : 0 < D_c := by
                have hM1 : 1 ≤ M_ch := by omega
                have hK1 : 1 ≤ 2 * (K_anc + K_seam + K_rel) + K_rel := by
                  have : S_act.card ≤ K_anc + K_seam + K_rel := hS_le
                  omega
                have hmul : 1 * 1 ≤ M_ch * (2 * (K_anc + K_seam + K_rel) + K_rel) :=
                  Nat.mul_le_mul hM1 hK1
                omega
              (⟨0, by omega⟩, ⟨0, hDc_pos⟩)
          if hu : uVal < p9_nNodes S_act.card hk w w_min hCond.1 then
            p9_evalTreeNode hDc hubEvalSym hubAux ⟨myColVal, hCond.2.1⟩ ⟨jVal, hCond.2.2.1⟩
              S_act hk w w_min hCond.1 leafExtCS ⟨uVal, hu⟩ d_out bits
          else 0
        else 0
      else 0
  | true :: false :: _ =>
    if h : d_out % 2 = 0 ∧
        ∀ p : Fin (d_out / 2), bits ⟨p.1, by omega⟩ = bits ⟨d_out / 2 + p.1, by omega⟩ then 1 else 0
  | _ => 0

/-- Active leaf set of a single cell `h` from its local presence flags. -/
private def p9_cellActLeafSet {K_anc K_seam K_rel : ℕ}
    (ancPres : Fin K_anc → Bool) (seamPres : Fin K_seam → Bool) (hubRelPres : Fin K_rel → Bool) :
    Finset (Fin (K_anc + K_seam + K_rel)) :=
  Finset.univ.filter fun i : Fin (K_anc + K_seam + K_rel) =>
    if h1 : i.1 < K_anc then ancPres ⟨i.1, h1⟩ = true
    else if h2 : i.1 < K_anc + K_seam then
      seamPres ⟨i.1 - K_anc, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) h2⟩ = true
    else
      hubRelPres ⟨i.1 - (K_anc + K_seam), Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h2) i.2⟩ = true

private def p9_cellLeafW {M_ch K_anc K_seam K_rel : ℕ}
    (ancPres : Fin K_anc → Bool) (ancChunkW : Fin K_anc → Fin M_ch → ℕ)
    (seamPres : Fin K_seam → Bool) (seamChunkW : Fin K_seam → Fin M_ch → ℕ)
    (hubRelPres : Fin K_rel → Bool) (hubRelW : Fin K_rel → Fin M_ch → ℕ)
    (j : Fin M_ch)
    (idx : Fin (p9_cellActLeafSet ancPres seamPres hubRelPres).card) : ℕ :=
  let i : Fin (K_anc + K_seam + K_rel) :=
    ((p9_cellActLeafSet ancPres seamPres hubRelPres).orderIsoOfFin rfl idx).1
  if h1 : i.1 < K_anc then ancChunkW ⟨i.1, h1⟩ j
  else if h2 : i.1 < K_anc + K_seam then
    seamChunkW ⟨i.1 - K_anc, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) h2⟩ j
  else
    hubRelW ⟨i.1 - (K_anc + K_seam), Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h2) i.2⟩ j

private def p9_cellLeafExtCS {D_c M_ch K_anc K_seam K_rel numCols : ℕ}
    (hDc : K_anc + M_ch * (2 * (K_anc + K_seam + K_rel) + K_rel) ≤ D_c)
    (myCol : Fin numCols)
    (ancPres : Fin K_anc → Bool)
    (seamPres : Fin K_seam → Bool) (seamNbrCol : Fin K_seam → Fin numCols)
    (seamNbrIdx : Fin K_seam → Fin K_seam)
    (hubRelPres : Fin K_rel → Bool) (hubRelNbrCol : Fin K_rel → Fin numCols)
    (hubRelNbrIsPass : Fin K_rel → Bool) (hubRelNbrIdx : Fin K_rel → Fin K_rel)
    (j : Fin M_ch)
    (idx : Fin (p9_cellActLeafSet ancPres seamPres hubRelPres).card) : Fin numCols × Fin D_c :=
  let K_hub := K_anc + K_seam + K_rel
  let i : Fin K_hub := ((p9_cellActLeafSet ancPres seamPres hubRelPres).orderIsoOfFin rfl idx).1
  if h1 : i.1 < K_anc then
    (myCol, ⟨i.1, Nat.lt_of_lt_of_le h1 (le_trans (Nat.le_add_right _ _) hDc)⟩)
  else if h2 : i.1 < K_anc + K_seam then
    let r : Fin K_seam := ⟨i.1 - K_anc, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) h2⟩
    let r' := seamNbrIdx r
    (seamNbrCol r, ⟨p9_chunkBase K_anc (K_anc + K_seam + K_rel) K_rel j + K_anc + r'.1, by
      have := p9_chunkBase_add_lt hDc j (K_anc + r'.1) (by have := r'.2; omega)
      omega⟩)
  else
    let q : Fin K_rel :=
      ⟨i.1 - (K_anc + K_seam), Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h2) i.2⟩
    (hubRelNbrCol q, p9_relSlot hDc j (hubRelNbrIsPass q) (hubRelNbrIdx q))

private noncomputable def p9_compileCell (D_c M_ch K_anc K_seam K_rel C_D : ℕ)
    (hDc : K_anc + M_ch * (2 * (K_anc + K_seam + K_rel) + K_rel) ≤ D_c)
    (numCols w_min : ℕ) (myCol : Fin numCols) (hubPres : Bool)
    (ancPres : Fin K_anc → Bool) (ancExtCnt : Fin K_anc → ℕ)
    (ancRefs : Fin K_anc → List (Fin C_D)) (ancAux : Fin K_anc → List Bool)
    (ancChunkW : Fin K_anc → Fin M_ch → ℕ)
    (seamPres : Fin K_seam → Bool) (seamNbrCol : Fin K_seam → Fin numCols)
    (seamNbrIdx : Fin K_seam → Fin K_seam) (seamChunkW : Fin K_seam → Fin M_ch → ℕ)
    (hubRelPres : Fin K_rel → Bool) (hubRelNbrCol : Fin K_rel → Fin numCols)
    (hubRelNbrIsPass : Fin K_rel → Bool) (hubRelNbrIdx : Fin K_rel → Fin K_rel)
    (hubRelW : Fin K_rel → Fin M_ch → ℕ) (hubAux : Fin M_ch → List Bool)
    (passPres : Fin K_rel → Bool)
    (passEnd : Fin K_rel → Fin 2 → Fin numCols × Bool × Fin K_rel)
    (s : Fin D_c) :
    Option (Bool × ℕ × List (Fin C_D) × List Bool × ℕ × (Fin numCols × Fin D_c → ℕ)) :=
  let K_hub := K_anc + K_seam + K_rel
  let blk := 2 * K_hub + K_rel
  if hnc : numCols ≤ C_D then
    if hwm : 1 ≤ w_min then
      if ha : s.1 < K_anc then
        let a : Fin K_anc := ⟨s.1, ha⟩
        if ancPres a = true then
          let nbrBW : Fin numCols × Fin D_c → ℕ := fun cs =>
            if hcs : cs.1 = myCol ∧ ∃ j : Fin M_ch, cs.2.1 = p9_chunkBase K_anc K_hub K_rel j + a.1 then
              max (ancChunkW a (Classical.choose hcs.2)) w_min
            else 0
          some (true, ancExtCnt a + ∑ cs : Fin numCols × Fin D_c, nbrBW cs,
            ancRefs a, false :: false :: ancAux a, ancExtCnt a, nbrBW)
        else none
      else if hblk : 0 < blk ∧ (s.1 - K_anc) / blk < M_ch then
        let j : Fin M_ch := ⟨(s.1 - K_anc) / blk, hblk.2⟩
        let off : ℕ := (s.1 - K_anc) % blk
        if hoff : off < 2 * K_hub then
          if hubPres = true then
            let S_act := p9_cellActLeafSet ancPres seamPres hubRelPres
            if hk : 1 ≤ S_act.card then
              let w := p9_cellLeafW ancPres ancChunkW seamPres seamChunkW hubRelPres hubRelW j
              if hu : ∃ u : Fin (p9_nNodes S_act.card hk w w_min hwm),
                  (p9_slotOf S_act hk w w_min hwm u).1 = off then
                let u := Classical.choose hu
                let leafExt := p9_cellLeafExtCS hDc myCol ancPres seamPres seamNbrCol seamNbrIdx
                  hubRelPres hubRelNbrCol hubRelNbrIsPass hubRelNbrIdx j
                let leafExtCD : Fin S_act.card → Fin C_D × Fin D_c := fun i =>
                  (⟨(leafExt i).1.1, lt_of_lt_of_le (leafExt i).1.2 hnc⟩, (leafExt i).2)
                let myColCD : Fin C_D := ⟨myCol.1, lt_of_lt_of_le myCol.2 hnc⟩
                let nbrBW : Fin numCols × Fin D_c → ℕ := fun cs =>
                  if cs = (myCol, s) then 0
                  else p9_treeNbrBW_CD hDc myColCD j S_act hk w w_min hwm leafExtCD u
                    (⟨cs.1.1, lt_of_lt_of_le cs.1.2 hnc⟩, cs.2)
                let mask : List Bool := List.ofFn fun i : Fin K_hub => decide (i ∈ S_act)
                let wList : List ℕ := List.ofFn w
                let extCSList : List (ℕ × ℕ) := List.ofFn fun i => ((leafExt i).1.1, (leafExt i).2.1)
                let auxB : List Bool := false :: true ::
                  p9_packTreeAux D_c M_ch K_hub C_D w_min myCol.1 j.1 mask wList extCSList u.1 (hubAux j)
                some (false, ∑ cs : Fin numCols × Fin D_c, nbrBW cs, [], auxB, 0, nbrBW)
              else none
            else none
          else none
        else
          let p : Fin K_rel := ⟨off - 2 * K_hub, by
            have hrem : off < blk := Nat.mod_lt _ hblk.1; dsimp only [blk] at hrem; omega⟩
          if passPres p = true then
            let e0 := passEnd p 0
            let e1 := passEnd p 1
            let cs0 : Fin numCols × Fin D_c := (e0.1, p9_relSlot hDc j e0.2.1 e0.2.2)
            let cs1 : Fin numCols × Fin D_c := (e1.1, p9_relSlot hDc j e1.2.1 e1.2.2)
            let nbrBW : Fin numCols × Fin D_c → ℕ := fun cs =>
              if cs = (myCol, s) then 0
              else (if cs = cs0 then w_min else 0) + (if cs = cs1 then w_min else 0)
            some (false, ∑ cs : Fin numCols × Fin D_c, nbrBW cs, [], [true, false], 0, nbrBW)
          else none
      else none
    else none
  else none

/-! ### Section 3b: Purely Local Slot-Spec Invariants of `p9_compileCell` -/

private lemma p9_B_aux_pos (D_c M_ch K_hub C_D : ℕ) :
    5 ≤ p9_B_aux D_c M_ch K_hub C_D := by
  dsimp only [p9_B_aux]; omega

private lemma p9_chunkBase_injective {M_ch K_anc K_hub K_rel : ℕ} (hPos : 0 < 2 * K_hub + K_rel)
    {j₁ j₂ : Fin M_ch}
    (h : p9_chunkBase K_anc K_hub K_rel j₁ = p9_chunkBase K_anc K_hub K_rel j₂) :
    j₁ = j₂ := by
  dsimp only [p9_chunkBase] at h
  apply Fin.ext
  have h1 : j₁.1 * (2 * K_hub + K_rel) = j₂.1 * (2 * K_hub + K_rel) := by omega
  exact Nat.eq_of_mul_eq_mul_right hPos h1

private lemma p9_chunkBase_lt_iff {M_ch K_anc K_hub K_rel : ℕ} (hPos : 0 < 2 * K_hub + K_rel)
    (j₁ j₂ : Fin M_ch) :
    p9_chunkBase K_anc K_hub K_rel j₁ < p9_chunkBase K_anc K_hub K_rel j₂ ↔ j₁.1 < j₂.1 := by
  dsimp only [p9_chunkBase]
  constructor
  · intro h
    have h1 : j₁.1 * (2 * K_hub + K_rel) < j₂.1 * (2 * K_hub + K_rel) := by omega
    exact (Nat.mul_lt_mul_right hPos).mp h1
  · intro h
    have h1 : j₁.1 * (2 * K_hub + K_rel) < j₂.1 * (2 * K_hub + K_rel) :=
      (Nat.mul_lt_mul_right hPos).mpr h
    omega

private lemma p9_anc_nbrBW_props {D_c M_ch K_anc K_seam K_rel numCols : ℕ} (w_min : ℕ)
    (hKanc : 1 ≤ K_anc)
    (hDc : K_anc + M_ch * (2 * (K_anc + K_seam + K_rel) + K_rel) ≤ D_c)
    (myCol : Fin numCols) (ancChunkW : Fin K_anc → Fin M_ch → ℕ) (a : Fin K_anc) :
    let K_hub := K_anc + K_seam + K_rel
    let nbrBW : Fin numCols × Fin D_c → ℕ := fun cs =>
      if hcs : cs.1 = myCol ∧ ∃ j : Fin M_ch, cs.2.1 = p9_chunkBase K_anc K_hub K_rel j + a.1 then
        max (ancChunkW a (Classical.choose hcs.2)) w_min
      else 0
    nbrBW (myCol, ⟨a.1, Nat.lt_of_lt_of_le a.2 (le_trans (Nat.le_add_right _ _) hDc)⟩) = 0 ∧
    (∑ cs : Fin numCols × Fin D_c, nbrBW cs) = ∑ j : Fin M_ch, max (ancChunkW a j) w_min ∧
    (∀ j : Fin M_ch,
      (∑ cs' ∈ Finset.univ.filter (fun cs' : Fin numCols × Fin D_c =>
          cs'.1.1 * D_c + cs'.2.1 <
            myCol.1 * D_c + (p9_chunkBase K_anc K_hub K_rel j + a.1)),
        nbrBW cs') =
      ∑ j' ∈ Finset.univ.filter (fun j' : Fin M_ch => j'.1 < j.1), max (ancChunkW a j') w_min) := by
  intro K_hub nbrBW
  have hPos : 0 < 2 * K_hub + K_rel := by dsimp only [K_hub]; omega
  let slotOfJ : Fin M_ch → Fin numCols × Fin D_c := fun j =>
    (myCol, ⟨p9_chunkBase K_anc K_hub K_rel j + a.1,
      p9_chunkBase_add_lt hDc j a.1 (by have := a.2; omega)⟩)
  have hSlotInj : Function.Injective slotOfJ := by
    intro j₁ j₂ h
    have hv : p9_chunkBase K_anc K_hub K_rel j₁ + a.1 = p9_chunkBase K_anc K_hub K_rel j₂ + a.1 :=
      congrArg (fun x => x.2.1) h
    have hcb : p9_chunkBase K_anc K_hub K_rel j₁ = p9_chunkBase K_anc K_hub K_rel j₂ := by omega
    exact p9_chunkBase_injective hPos hcb
  have hValAt : ∀ j : Fin M_ch, nbrBW (slotOfJ j) = max (ancChunkW a j) w_min := by
    intro j
    have hcs : (slotOfJ j).1 = myCol ∧ ∃ j' : Fin M_ch, (slotOfJ j).2.1 = p9_chunkBase K_anc K_hub K_rel j' + a.1 :=
      ⟨rfl, ⟨j, rfl⟩⟩
    dsimp only [nbrBW]; rw [dif_pos hcs]
    have hEq : Classical.choose hcs.2 = j := by
      have hsp := Classical.choose_spec hcs.2
      dsimp only [slotOfJ] at hsp
      have hcb : p9_chunkBase K_anc K_hub K_rel (Classical.choose hcs.2) =
          p9_chunkBase K_anc K_hub K_rel j := by omega
      exact p9_chunkBase_injective hPos hcb
    rw [hEq]
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [nbrBW]
    rw [dif_neg]
    rintro ⟨_, ⟨j, hj⟩⟩
    dsimp only [p9_chunkBase] at hj
    have := a.2; omega
  · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image slotOfJ))]
    · rw [Finset.sum_image (fun x _ y _ h => hSlotInj h)]
      exact Finset.sum_congr rfl fun j _ => hValAt j
    · intro cs _ hnot
      dsimp only [nbrBW]; rw [dif_neg]
      rintro ⟨hc, ⟨j, hj⟩⟩
      apply hnot
      refine Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩
      exact Prod.ext hc.symm (Fin.ext hj.symm)
  · intro j
    let S_lt := Finset.univ.filter (fun j' : Fin M_ch => j'.1 < j.1)
    let T_lt := Finset.univ.filter (fun cs' : Fin numCols × Fin D_c =>
      cs'.1.1 * D_c + cs'.2.1 < myCol.1 * D_c + (p9_chunkBase K_anc K_hub K_rel j + a.1))
    have hSub : S_lt.image slotOfJ ⊆ T_lt := by
      intro cs hcs
      rcases Finset.mem_image.mp hcs with ⟨j', hj', rfl⟩
      simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hj'
      simp only [T_lt, Finset.mem_filter, Finset.mem_univ, true_and, slotOfJ]
      have hlt := (p9_chunkBase_lt_iff (K_anc := K_anc) hPos j' j).mpr hj'
      omega
    rw [← Finset.sum_subset hSub]
    · rw [Finset.sum_image (fun x _ y _ h => hSlotInj h)]
      exact Finset.sum_congr rfl fun j' _ => hValAt j'
    · intro cs hcs hnot
      simp only [T_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hcs
      dsimp only [nbrBW]; rw [dif_neg]
      rintro ⟨hc, ⟨j', hj'⟩⟩
      apply hnot
      refine Finset.mem_image.mpr ⟨j', ?_, Prod.ext hc.symm (Fin.ext hj'.symm)⟩
      simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hc, hj'] at hcs
      have hlt : p9_chunkBase K_anc K_hub K_rel j' < p9_chunkBase K_anc K_hub K_rel j := by omega
      exact (p9_chunkBase_lt_iff hPos j' j).mp hlt

private lemma p9_part1_local_invariants
    (D_c M_ch K_anc K_seam K_rel C_D : ℕ)
    (hKanc : 1 ≤ K_anc)
    (hDc : K_anc + M_ch * (2 * (K_anc + K_seam + K_rel) + K_rel) ≤ D_c) :
    let K_hub := K_anc + K_seam + K_rel
    ∀ (numCols w_min : ℕ) (_hnc : numCols ≤ C_D) (_hwm : 1 ≤ w_min)
      (myCol : Fin numCols) (hubPres : Bool)
      (ancPres : Fin K_anc → Bool) (ancExtCnt : Fin K_anc → ℕ)
      (ancRefs : Fin K_anc → List (Fin C_D)) (ancAux : Fin K_anc → List Bool)
      (ancChunkW : Fin K_anc → Fin M_ch → ℕ)
      (seamPres : Fin K_seam → Bool) (seamNbrCol : Fin K_seam → Fin numCols)
      (seamNbrIdx : Fin K_seam → Fin K_seam) (seamChunkW : Fin K_seam → Fin M_ch → ℕ)
      (hubRelPres : Fin K_rel → Bool) (hubRelNbrCol : Fin K_rel → Fin numCols)
      (hubRelNbrIsPass : Fin K_rel → Bool) (hubRelNbrIdx : Fin K_rel → Fin K_rel)
      (hubRelW : Fin K_rel → Fin M_ch → ℕ) (hubAux : Fin M_ch → List Bool)
      (passPres : Fin K_rel → Bool)
      (passEnd : Fin K_rel → Fin 2 → Fin numCols × Bool × Fin K_rel)
      (maxW maxHubAux : ℕ),
      (∀ a j, ancPres a = true → ancChunkW a j ≤ maxW) →
      (∀ r j, seamPres r = true → seamChunkW r j ≤ maxW) →
      (∀ q j, hubRelPres q = true → hubRelW q j ≤ w_min) →
      (∀ j, (hubAux j).length ≤ maxHubAux) →
      ∀ s : Fin D_c,
        match p9_compileCell D_c M_ch K_anc K_seam K_rel C_D hDc numCols w_min myCol hubPres
            ancPres ancExtCnt ancRefs ancAux ancChunkW seamPres seamNbrCol seamNbrIdx seamChunkW
            hubRelPres hubRelNbrCol hubRelNbrIsPass hubRelNbrIdx hubRelW hubAux passPres passEnd s with
        | none => True
        | some (isFrz, dOut, refIdxs, auxB, extCnt, nbrBW) =>
          dOut = extCnt + ∑ cs : Fin numCols × Fin D_c, nbrBW cs ∧
          nbrBW (myCol, s) = 0 ∧
          (isFrz = true →
            ∃ a : Fin K_anc,
              s.1 = a.1 ∧ ancPres a = true ∧ refIdxs = ancRefs a ∧
              auxB.length = 2 + (ancAux a).length ∧
              extCnt = ancExtCnt a ∧
              dOut = ancExtCnt a + ∑ j : Fin M_ch, max (ancChunkW a j) w_min) ∧
          (isFrz = false →
            refIdxs = [] ∧ extCnt = 0 ∧
            auxB.length ≤ p9_B_aux D_c M_ch K_hub C_D * (Nat.log 2 (max w_min maxW) + 1) + maxHubAux) := by
  intro K_hub numCols w_min hnc hwm myCol hubPres ancPres ancExtCnt ancRefs ancAux ancChunkW
    seamPres seamNbrCol seamNbrIdx seamChunkW hubRelPres hubRelNbrCol hubRelNbrIsPass hubRelNbrIdx
    hubRelW hubAux passPres passEnd maxW maxHubAux hAncW hSeamW hRelW hHubAux s
  dsimp only [p9_compileCell]
  rw [dif_pos hnc, dif_pos hwm]
  by_cases ha : s.1 < K_anc
  · rw [dif_pos ha]
    set a : Fin K_anc := ⟨s.1, ha⟩
    by_cases hap : ancPres a = true
    · rw [if_pos hap]; dsimp only
      have hProps := p9_anc_nbrBW_props w_min hKanc hDc myCol ancChunkW a
      refine ⟨rfl, hProps.1, ?_, fun h => absurd h (by decide)⟩
      intro _; refine ⟨a, rfl, hap, rfl, ?_, rfl, ?_⟩
      · simp only [a, List.length_cons]; omega
      · rw [hProps.2.1]
    · rw [if_neg hap]; trivial
  · rw [dif_neg ha]
    let blk := 2 * (K_anc + K_seam + K_rel) + K_rel
    by_cases hblk : 0 < blk ∧ (s.1 - K_anc) / blk < M_ch
    · rw [dif_pos hblk]
      let j : Fin M_ch := ⟨(s.1 - K_anc) / blk, hblk.2⟩
      let off : ℕ := (s.1 - K_anc) % blk
      by_cases hoff : off < 2 * (K_anc + K_seam + K_rel)
      · rw [dif_pos hoff]
        by_cases hhp : hubPres = true
        · rw [if_pos hhp]
          let S_act := p9_cellActLeafSet ancPres seamPres hubRelPres
          by_cases hk : 1 ≤ S_act.card
          · rw [dif_pos hk]
            let w := p9_cellLeafW ancPres ancChunkW seamPres seamChunkW hubRelPres hubRelW j
            by_cases hu : ∃ u : Fin (p9_nNodes S_act.card hk w w_min hwm),
                (p9_slotOf S_act hk w w_min hwm u).1 = off
            · rw [dif_pos hu]; dsimp only
              refine ⟨by omega, by simp, fun h => absurd h (by decide), ?_⟩
              intro _; refine ⟨rfl, rfl, ?_⟩
              have hS_le : S_act.card ≤ K_hub :=
                (Finset.card_le_univ _).trans (by simp [K_hub])
              have hWbd : ∀ x ∈ List.ofFn w, x ≤ max w_min maxW := by
                intro x hx
                rcases List.mem_ofFn.mp hx with ⟨idx, rfl⟩
                dsimp only [w, p9_cellLeafW]
                set i := ((p9_cellActLeafSet ancPres seamPres hubRelPres).orderIsoOfFin rfl idx).1
                have hiMem : i ∈ p9_cellActLeafSet ancPres seamPres hubRelPres :=
                  ((p9_cellActLeafSet ancPres seamPres hubRelPres).orderIsoOfFin rfl idx).2
                simp only [p9_cellActLeafSet, Finset.mem_filter, Finset.mem_univ, true_and] at hiMem
                by_cases h1 : i.1 < K_anc
                · rw [dif_pos h1] at hiMem ⊢
                  exact le_trans (hAncW ⟨i.1, h1⟩ j hiMem) (le_max_right _ _)
                · rw [dif_neg h1] at hiMem ⊢
                  by_cases h2 : i.1 < K_anc + K_seam
                  · rw [dif_pos h2] at hiMem ⊢
                    exact le_trans (hSeamW _ j hiMem) (le_max_right _ _)
                  · rw [dif_neg h2] at hiMem ⊢
                    exact le_trans (hRelW _ j hiMem) (le_max_left _ _)
              have hLen := p9_packTreeAux_length D_c M_ch K_hub C_D w_min myCol.1 j.1
                (List.ofFn fun i : Fin K_hub => decide (i ∈ S_act))
                (List.ofFn w)
                (List.ofFn fun i => ((p9_cellLeafExtCS hDc myCol ancPres seamPres seamNbrCol
                  seamNbrIdx hubRelPres hubRelNbrCol hubRelNbrIsPass hubRelNbrIdx j i).1.1,
                  (p9_cellLeafExtCS hDc myCol ancPres seamPres seamNbrCol seamNbrIdx
                    hubRelPres hubRelNbrCol hubRelNbrIsPass hubRelNbrIdx j i).2.1))
                (Classical.choose hu).1 (hubAux j) (max w_min maxW)
                (by simp) (by rw [List.length_ofFn]; exact hS_le)
                (by rw [List.length_ofFn]; exact hS_le) hWbd
              have hMaxEq : max w_min (max w_min maxW) = max w_min maxW := by omega
              rw [hMaxEq] at hLen
              have hH := hHubAux j
              calc (false :: true :: p9_packTreeAux D_c M_ch K_hub C_D w_min myCol.1 j.1
                    (List.ofFn fun i : Fin K_hub => decide (i ∈ S_act))
                    (List.ofFn w)
                    (List.ofFn fun i => ((p9_cellLeafExtCS hDc myCol ancPres seamPres seamNbrCol
                      seamNbrIdx hubRelPres hubRelNbrCol hubRelNbrIsPass hubRelNbrIdx j i).1.1,
                      (p9_cellLeafExtCS hDc myCol ancPres seamPres seamNbrCol seamNbrIdx
                        hubRelPres hubRelNbrCol hubRelNbrIsPass hubRelNbrIdx j i).2.1))
                    (Classical.choose hu).1 (hubAux j)).length
                  = 2 + (p9_packTreeAux D_c M_ch K_hub C_D w_min myCol.1 j.1
                    (List.ofFn fun i : Fin K_hub => decide (i ∈ S_act))
                    (List.ofFn w)
                    (List.ofFn fun i => ((p9_cellLeafExtCS hDc myCol ancPres seamPres seamNbrCol
                      seamNbrIdx hubRelPres hubRelNbrCol hubRelNbrIsPass hubRelNbrIdx j i).1.1,
                      (p9_cellLeafExtCS hDc myCol ancPres seamPres seamNbrCol seamNbrIdx
                        hubRelPres hubRelNbrCol hubRelNbrIsPass hubRelNbrIdx j i).2.1))
                    (Classical.choose hu).1 (hubAux j)).length := by
                      simp only [List.length_cons]; omega
                _ ≤ p9_B_aux D_c M_ch K_hub C_D * (Nat.log 2 (max w_min maxW) + 1) + (hubAux j).length := hLen
                _ ≤ p9_B_aux D_c M_ch K_hub C_D * (Nat.log 2 (max w_min maxW) + 1) + maxHubAux :=
                      Nat.add_le_add_left hH _
            · rw [dif_neg hu]; trivial
          · rw [dif_neg hk]; trivial
        · rw [if_neg hhp]; trivial
      · rw [dif_neg hoff]
        let p : Fin K_rel := ⟨off - 2 * (K_anc + K_seam + K_rel), by
          have hrem : off < blk := Nat.mod_lt _ hblk.1; dsimp only [blk] at hrem; omega⟩
        by_cases hpp : passPres p = true
        · rw [if_pos hpp]; dsimp only
          refine ⟨by omega, by simp, fun h => absurd h (by decide), ?_⟩
          intro _; refine ⟨rfl, rfl, ?_⟩
          have hB5 := p9_B_aux_pos D_c M_ch K_hub C_D
          have hLg : 1 ≤ Nat.log 2 (max w_min maxW) + 1 := Nat.succ_pos _
          have hMul : 5 * 1 ≤ p9_B_aux D_c M_ch K_hub C_D * (Nat.log 2 (max w_min maxW) + 1) :=
            Nat.mul_le_mul hB5 hLg
          simp only [List.length_cons, List.length_nil]
          omega
        · rw [if_neg hpp]; trivial
    · rw [dif_neg hblk]; trivial

/-! ### Section 4: Global Environment, Symmetry, `step4.2` Build, and Structural Bounds -/

private structure P9Env (D_c M_ch K_anc K_seam K_rel C_D : ℕ)
    (hM : 1 ≤ M_ch) (hKanc : 1 ≤ K_anc) (hCD : 1 ≤ C_D)
    (hDc : K_anc + M_ch * (2 * (K_anc + K_seam + K_rel) + K_rel) ≤ D_c) where
  numHost : ℕ
  numCols : ℕ
  nExt : ℕ
  w_min : ℕ
  hnc : numCols ≤ C_D
  hwm : 1 ≤ w_min
  adj : Fin numHost → Fin numHost → Bool
  hadj_sym : ∀ u v, adj u v = adj v u
  hadj_irref : ∀ u, adj u u = false
  col : Fin numHost → Fin numCols
  hcol2 : ∀ u v, u ≠ v →
    (adj u v = true ∨ ∃ w, adj u w = true ∧ adj w v = true) → col u ≠ col v
  hubPres : Fin numHost → Bool
  ancPres : Fin numHost → Fin K_anc → Bool
  ancExtCnt : Fin numHost → Fin K_anc → ℕ
  ancExtBit : ∀ h a, Fin (ancExtCnt h a) → Fin nExt
  ancRefs : Fin numHost → Fin K_anc → List (Fin C_D)
  ancAux : Fin numHost → Fin K_anc → List Bool
  ancChunkW : Fin numHost → Fin K_anc → Fin M_ch → ℕ
  seamPres : Fin numHost → Fin K_seam → Bool
  seamNbrCol : Fin numHost → Fin K_seam → Fin numCols
  seamNbrIdx : Fin numHost → Fin K_seam → Fin K_seam
  seamChunkW : Fin numHost → Fin K_seam → Fin M_ch → ℕ
  hubRelPres : Fin numHost → Fin K_rel → Bool
  hubRelNbrCol : Fin numHost → Fin K_rel → Fin numCols
  hubRelNbrIsPass : Fin numHost → Fin K_rel → Bool
  hubRelNbrIdx : Fin numHost → Fin K_rel → Fin K_rel
  hubRelW : Fin numHost → Fin K_rel → Fin M_ch → ℕ
  hubAux : Fin numHost → Fin M_ch → List Bool
  passPres : Fin numHost → Fin K_rel → Bool
  passEnd : Fin numHost → Fin K_rel → Fin 2 → Fin numCols × Bool × Fin K_rel
  nSeams : ℕ
  seamEnd : Fin nSeams → (Fin numHost × Fin K_seam) × (Fin numHost × Fin K_seam)
  seamW : Fin nSeams → Fin M_ch → ℕ
  nRelays : ℕ
  relLen : Fin nRelays → ℕ
  relNode : ∀ ρ : Fin nRelays, Fin (relLen ρ + 1) → Fin numHost × Bool × Fin K_rel
  relW : Fin nRelays → Fin M_ch → ℕ
  hHubAnc : ∀ h, hubPres h = true → ancPres h ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hKanc⟩ = true
  hAncHub : ∀ h a, ancPres h a = true → hubPres h = true
  hSeamHub : ∀ h r, seamPres h r = true → hubPres h = true
  hRelHub : ∀ h q, hubRelPres h q = true → hubPres h = true
  hExtInj : ∀ h₁ a₁ p₁ h₂ a₂ p₂,
    ancPres h₁ a₁ = true → ancPres h₂ a₂ = true →
    ancExtBit h₁ a₁ p₁ = ancExtBit h₂ a₂ p₂ → h₁ = h₂ ∧ a₁ = a₂ ∧ p₁.1 = p₂.1
  hSeamSpec : ∀ e : Fin nSeams,
    let p₁ := (seamEnd e).1
    let p₂ := (seamEnd e).2
    adj p₁.1 p₂.1 = true ∧
    seamPres p₁.1 p₁.2 = true ∧ seamPres p₂.1 p₂.2 = true ∧
    seamNbrCol p₁.1 p₁.2 = col p₂.1 ∧ seamNbrIdx p₁.1 p₁.2 = p₂.2 ∧
    seamNbrCol p₂.1 p₂.2 = col p₁.1 ∧ seamNbrIdx p₂.1 p₂.2 = p₁.2 ∧
    (∀ j, seamChunkW p₁.1 p₁.2 j = seamW e j ∧ seamChunkW p₂.1 p₂.2 j = seamW e j)
  hSeamInj1 : ∀ e₁ e₂ : Fin nSeams, (seamEnd e₁).1 = (seamEnd e₂).1 → e₁ = e₂
  hSeamInj2 : ∀ e₁ e₂ : Fin nSeams, (seamEnd e₁).2 = (seamEnd e₂).2 → e₁ = e₂
  hSeamDisj : ∀ e₁ e₂ : Fin nSeams, (seamEnd e₁).1 ≠ (seamEnd e₂).2
  hSeamCov : ∀ h r, seamPres h r = true →
    ∃ e : Fin nSeams, (seamEnd e).1 = (h, r) ∨ (seamEnd e).2 = (h, r)
  hRelPos : ∀ ρ, 1 ≤ relLen ρ
  hRelW : ∀ ρ j, relW ρ j ≤ w_min
  hRelEndFalse : ∀ ρ, (relNode ρ ⟨0, Nat.succ_pos _⟩).2.1 = false ∧
    (relNode ρ ⟨relLen ρ, Nat.lt_succ_self _⟩).2.1 = false
  hRelMidTrue : ∀ ρ (t : Fin (relLen ρ + 1)), 0 < t.1 → t.1 < relLen ρ → (relNode ρ t).2.1 = true
  hRelAdj : ∀ ρ (t : Fin (relLen ρ)),
    adj (relNode ρ ⟨t.1, Nat.lt_succ_of_lt t.2⟩).1
        (relNode ρ ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩).1 = true
  hRelInj : ∀ ρ₁ t₁ ρ₂ t₂, relNode ρ₁ t₁ = relNode ρ₂ t₂ → ρ₁ = ρ₂ ∧ t₁.1 = t₂.1
  hRelEndSpec : ∀ ρ,
    let n0 := relNode ρ ⟨0, Nat.succ_pos _⟩
    let n1 := relNode ρ ⟨1, Nat.lt_succ_of_le (hRelPos ρ)⟩
    let nL := relNode ρ ⟨relLen ρ, Nat.lt_succ_self _⟩
    let nLm := relNode ρ ⟨relLen ρ - 1, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩
    hubRelPres n0.1 n0.2.2 = true ∧
    hubRelNbrCol n0.1 n0.2.2 = col n1.1 ∧
    hubRelNbrIsPass n0.1 n0.2.2 = n1.2.1 ∧
    hubRelNbrIdx n0.1 n0.2.2 = n1.2.2 ∧
    (∀ j, hubRelW n0.1 n0.2.2 j = relW ρ j) ∧
    hubRelPres nL.1 nL.2.2 = true ∧
    hubRelNbrCol nL.1 nL.2.2 = col nLm.1 ∧
    hubRelNbrIsPass nL.1 nL.2.2 = nLm.2.1 ∧
    hubRelNbrIdx nL.1 nL.2.2 = nLm.2.2 ∧
    (∀ j, hubRelW nL.1 nL.2.2 j = relW ρ j)
  hRelPassSpec : ∀ ρ (t : Fin (relLen ρ + 1)) (_ht0 : 0 < t.1) (htL : t.1 < relLen ρ),
    let nt := relNode ρ t
    let np := relNode ρ ⟨t.1 - 1, Nat.lt_succ_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) htL)⟩
    let nn := relNode ρ ⟨t.1 + 1, Nat.succ_lt_succ htL⟩
    passPres nt.1 nt.2.2 = true ∧
    passEnd nt.1 nt.2.2 0 = (col np.1, np.2.1, np.2.2) ∧
    passEnd nt.1 nt.2.2 1 = (col nn.1, nn.2.1, nn.2.2)
  hHubRelCov : ∀ h q, hubRelPres h q = true →
    ∃ ρ : Fin nRelays,
      relNode ρ ⟨0, Nat.succ_pos _⟩ = (h, false, q) ∨
      relNode ρ ⟨relLen ρ, Nat.lt_succ_self _⟩ = (h, false, q)
  hPassCov : ∀ h p, passPres h p = true →
    ∃ (ρ : Fin nRelays) (t : Fin (relLen ρ + 1)),
      0 < t.1 ∧ t.1 < relLen ρ ∧ relNode ρ t = (h, true, p)

namespace P9Env

variable {D_c M_ch K_anc K_seam K_rel C_D : ℕ}
  {hM : 1 ≤ M_ch} {hKanc : 1 ≤ K_anc} {hCD : 1 ≤ C_D}
  {hDc : K_anc + M_ch * (2 * (K_anc + K_seam + K_rel) + K_rel) ≤ D_c}

private abbrev blk (_E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc) : ℕ :=
  2 * (K_anc + K_seam + K_rel) + K_rel

private lemma blk_pos (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc) : 0 < E.blk := by
  dsimp only [blk]; omega

private lemma dc_pos (_E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc) : 1 ≤ D_c := by
  omega

private noncomputable abbrev cellSlot (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (h : Fin E.numHost) (s : Fin D_c) :=
  p9_compileCell D_c M_ch K_anc K_seam K_rel C_D hDc E.numCols E.w_min (E.col h) (E.hubPres h)
    (E.ancPres h) (E.ancExtCnt h) (E.ancRefs h) (E.ancAux h) (E.ancChunkW h)
    (E.seamPres h) (E.seamNbrCol h) (E.seamNbrIdx h) (E.seamChunkW h)
    (E.hubRelPres h) (E.hubRelNbrCol h) (E.hubRelNbrIsPass h) (E.hubRelNbrIdx h)
    (E.hubRelW h) (E.hubAux h) (E.passPres h) (E.passEnd h) s

private noncomputable abbrev occ (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (h : Fin E.numHost) (s : Fin D_c) : Bool := (E.cellSlot h s).isSome

private noncomputable abbrev isFrz (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (h : Fin E.numHost) (s : Fin D_c) : Bool :=
  match E.cellSlot h s with | none => false | some x => x.1

private noncomputable abbrev extCnt (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (h : Fin E.numHost) (s : Fin D_c) : ℕ :=
  match E.cellSlot h s with | none => 0 | some x => x.2.2.2.2.1

private noncomputable abbrev nbrBW (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (h : Fin E.numHost) (s : Fin D_c) : Fin E.numCols × Fin D_c → ℕ :=
  match E.cellSlot h s with | none => fun _ => 0 | some x => x.2.2.2.2.2

private lemma extCnt_pos_imp (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (h : Fin E.numHost) (s : Fin D_c) (hpos : 0 < E.extCnt h s) :
    ∃ (ha : s.1 < K_anc), E.ancPres h ⟨s.1, ha⟩ = true ∧ E.extCnt h s = E.ancExtCnt h ⟨s.1, ha⟩ := by
  have hinv := p9_part1_local_invariants D_c M_ch K_anc K_seam K_rel C_D hKanc hDc
    E.numCols E.w_min E.hnc E.hwm (E.col h) (E.hubPres h)
    (E.ancPres h) (E.ancExtCnt h) (E.ancRefs h) (E.ancAux h) (E.ancChunkW h)
    (E.seamPres h) (E.seamNbrCol h) (E.seamNbrIdx h) (E.seamChunkW h)
    (E.hubRelPres h) (E.hubRelNbrCol h) (E.hubRelNbrIsPass h) (E.hubRelNbrIdx h)
    (E.hubRelW h) (E.hubAux h) (E.passPres h) (E.passEnd h)
    (max (Finset.univ.sup fun p : Fin K_anc × Fin M_ch => E.ancChunkW h p.1 p.2)
         (Finset.univ.sup fun p : Fin K_seam × Fin M_ch => E.seamChunkW h p.1 p.2))
    (Finset.univ.sup fun j : Fin M_ch => (E.hubAux h j).length)
    (fun a j _ => le_trans (Finset.le_sup (f := fun p : Fin K_anc × Fin M_ch => E.ancChunkW h p.1 p.2)
      (Finset.mem_univ (a, j))) (le_max_left _ _))
    (fun r j _ => le_trans (Finset.le_sup (f := fun p : Fin K_seam × Fin M_ch => E.seamChunkW h p.1 p.2)
      (Finset.mem_univ (r, j))) (le_max_right _ _))
    (fun q j hq => by
      rcases E.hHubRelCov h q hq with ⟨ρ, hρ | hρ⟩
      · have hsp := E.hRelEndSpec ρ
        have h1 : (E.relNode ρ ⟨0, Nat.succ_pos _⟩).1 = h := congrArg Prod.fst hρ
        have h2 : (E.relNode ρ ⟨0, Nat.succ_pos _⟩).2.2 = q := congrArg (fun x => x.2.2) hρ
        have hw := hsp.2.2.2.2.1 j
        rw [h1, h2] at hw; rw [hw]; exact E.hRelW ρ j
      · have hsp := E.hRelEndSpec ρ
        have h1 : (E.relNode ρ ⟨E.relLen ρ, Nat.lt_succ_self _⟩).1 = h := congrArg Prod.fst hρ
        have h2 : (E.relNode ρ ⟨E.relLen ρ, Nat.lt_succ_self _⟩).2.2 = q := congrArg (fun x => x.2.2) hρ
        have hw := hsp.2.2.2.2.2.2.2.2.2 j
        rw [h1, h2] at hw; rw [hw]; exact E.hRelW ρ j)
    (fun j => Finset.le_sup (f := fun j : Fin M_ch => (E.hubAux h j).length) (Finset.mem_univ j))
    s
  dsimp only [extCnt, cellSlot] at hpos ⊢
  cases hcs : p9_compileCell D_c M_ch K_anc K_seam K_rel C_D hDc E.numCols E.w_min (E.col h)
      (E.hubPres h) (E.ancPres h) (E.ancExtCnt h) (E.ancRefs h) (E.ancAux h) (E.ancChunkW h)
      (E.seamPres h) (E.seamNbrCol h) (E.seamNbrIdx h) (E.seamChunkW h)
      (E.hubRelPres h) (E.hubRelNbrCol h) (E.hubRelNbrIsPass h) (E.hubRelNbrIdx h)
      (E.hubRelW h) (E.hubAux h) (E.passPres h) (E.passEnd h) s with
  | none => rw [hcs] at hpos; simp at hpos
  | some val =>
    rcases val with ⟨isFrz, dOut, refIdxs, auxB, ec, nb⟩
    rw [hcs] at hinv hpos; dsimp only at hinv hpos
    cases isFrz
    · have h0 := (hinv.2.2.2 rfl).2.1; omega
    · rcases hinv.2.2.1 rfl with ⟨a, hsa, hap, _, _, hec, _⟩
      have ha : s.1 < K_anc := hsa ▸ a.2
      have haEq : (⟨s.1, ha⟩ : Fin K_anc) = a := Fin.ext hsa
      exact ⟨ha, haEq ▸ hap, haEq ▸ hec⟩

private noncomputable def extBit (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (h : Fin E.numHost) (s : Fin D_c) (p : Fin (E.extCnt h s)) : Fin E.nExt :=
  have hex := E.extCnt_pos_imp h s (lt_of_le_of_lt (Nat.zero_le _) p.2)
  have ha : s.1 < K_anc := hex.choose
  have heq : E.extCnt h s = E.ancExtCnt h ⟨s.1, ha⟩ := hex.choose_spec.2
  E.ancExtBit h ⟨s.1, ha⟩ ⟨p.1, heq ▸ p.2⟩

private lemma col_ne_of_adj (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    {u v : Fin E.numHost} (h : E.adj u v = true) : E.col u ≠ E.col v := by
  have hne : u ≠ v := by intro heq; subst heq; rw [E.hadj_irref] at h; exact absurd h (by decide)
  exact E.hcol2 u v hne (Or.inl h)

private lemma unique_nbr (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    {h h₁ h₂ : Fin E.numHost}
    (ha₁ : h₁ = h ∨ E.adj h h₁ = true) (ha₂ : h₂ = h ∨ E.adj h h₂ = true)
    (hcol : E.col h₁ = E.col h₂) : h₁ = h₂ := by
  by_contra hne
  rcases ha₁ with rfl | h1 <;> rcases ha₂ with rfl | h2
  · exact hne rfl
  · exact E.col_ne_of_adj h2 hcol
  · exact E.col_ne_of_adj h1 hcol.symm
  · exact E.hcol2 h₁ h₂ hne (Or.inr ⟨h, E.hadj_sym h h₁ ▸ h1, h2⟩) hcol

private lemma relSlot_inj (_E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (j : Fin M_ch) {b₁ b₂ : Bool} {q₁ q₂ : Fin K_rel}
    (h : p9_relSlot hDc j b₁ q₁ = p9_relSlot hDc j b₂ q₂) : b₁ = b₂ ∧ q₁ = q₂ := by
  have hv := congrArg Fin.val h
  cases b₁ <;> cases b₂ <;> simp only [p9_relSlot, ↓reduceIte, Bool.false_eq_true] at hv
  · exact ⟨rfl, Fin.ext (by omega)⟩
  · have := q₁.2; have := q₂.2; omega
  · have := q₁.2; have := q₂.2; omega
  · exact ⟨rfl, Fin.ext (by omega)⟩

private abbrev actLeaf (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (h : Fin E.numHost) : Finset (Fin (K_anc + K_seam + K_rel)) :=
  p9_cellActLeafSet (E.ancPres h) (E.seamPres h) (E.hubRelPres h)

private lemma actLeaf_card_pos (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (h : Fin E.numHost) (hh : E.hubPres h = true) : 1 ≤ (E.actLeaf h).card := by
  have h0 : (⟨0, by omega⟩ : Fin (K_anc + K_seam + K_rel)) ∈ E.actLeaf h := by
    simp only [p9_cellActLeafSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [dif_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hKanc)]
    exact E.hHubAnc h hh
  exact Finset.card_pos.mpr ⟨_, h0⟩

private abbrev leafW (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (h : Fin E.numHost) (j : Fin M_ch) : Fin (E.actLeaf h).card → ℕ :=
  p9_cellLeafW (E.ancPres h) (E.ancChunkW h) (E.seamPres h) (E.seamChunkW h)
    (E.hubRelPres h) (E.hubRelW h) j

private abbrev leafExt (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (h : Fin E.numHost) (j : Fin M_ch) : Fin (E.actLeaf h).card → Fin E.numCols × Fin D_c :=
  p9_cellLeafExtCS hDc (E.col h) (E.ancPres h) (E.seamPres h) (E.seamNbrCol h) (E.seamNbrIdx h)
    (E.hubRelPres h) (E.hubRelNbrCol h) (E.hubRelNbrIsPass h) (E.hubRelNbrIdx h) j

private abbrev leafExtCD (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (h : Fin E.numHost) (j : Fin M_ch) (i : Fin (E.actLeaf h).card) : Fin C_D × Fin D_c :=
  (⟨(E.leafExt h j i).1.1, lt_of_lt_of_le (E.leafExt h j i).1.2 E.hnc⟩, (E.leafExt h j i).2)

private abbrev myColCD (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (h : Fin E.numHost) : Fin C_D :=
  ⟨(E.col h).1, lt_of_lt_of_le (E.col h).2 E.hnc⟩

private noncomputable abbrev nNodes (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (h : Fin E.numHost) (hh : E.hubPres h = true) (j : Fin M_ch) : ℕ :=
  p9_nNodes (E.actLeaf h).card (E.actLeaf_card_pos h hh) (E.leafW h j) E.w_min E.hwm

private noncomputable abbrev nInt (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (h : Fin E.numHost) (hh : E.hubPres h = true) (j : Fin M_ch) : ℕ :=
  p9_nInt (E.actLeaf h).card (E.actLeaf_card_pos h hh) (E.leafW h j) E.w_min E.hwm

private noncomputable abbrev leafIdx (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (h : Fin E.numHost) (hh : E.hubPres h = true) (j : Fin M_ch) :
    Fin (E.actLeaf h).card → Fin (E.nNodes h hh j) :=
  p9_leafIdx (E.actLeaf h).card (E.actLeaf_card_pos h hh) (E.leafW h j) E.w_min E.hwm

private noncomputable abbrev edgeEnd (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (h : Fin E.numHost) (hh : E.hubPres h = true) (j : Fin M_ch) :
    Fin (E.nInt h hh j) → Fin (E.nNodes h hh j) × Fin (E.nNodes h hh j) :=
  p9_edgeEnd (E.actLeaf h).card (E.actLeaf_card_pos h hh) (E.leafW h j) E.w_min E.hwm

private noncomputable abbrev edgeW (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (h : Fin E.numHost) (hh : E.hubPres h = true) (j : Fin M_ch) :
    Fin (E.nInt h hh j) → ℕ :=
  p9_edgeW (E.actLeaf h).card (E.actLeaf_card_pos h hh) (E.leafW h j) E.w_min E.hwm

private noncomputable abbrev slotOf (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (h : Fin E.numHost) (hh : E.hubPres h = true) (j : Fin M_ch) :
    Fin (E.nNodes h hh j) → Fin (2 * (K_anc + K_seam + K_rel)) :=
  p9_slotOf (E.actLeaf h) (E.actLeaf_card_pos h hh) (E.leafW h j) E.w_min E.hwm

private abbrev ancSlot (_E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (a : Fin K_anc) : Fin D_c :=
  ⟨a.1, Nat.lt_of_lt_of_le a.2 (le_trans (Nat.le_add_right _ _) hDc)⟩

private noncomputable abbrev treeSlot (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (h : Fin E.numHost) (hh : E.hubPres h = true) (j : Fin M_ch) (u : Fin (E.nNodes h hh j)) : Fin D_c :=
  ⟨p9_chunkBase K_anc (K_anc + K_seam + K_rel) K_rel j + (E.slotOf h hh j u).1,
    p9_chunkBase_add_lt hDc j (E.slotOf h hh j u).1 (by have := (E.slotOf h hh j u).2; omega)⟩

private abbrev passSlot (_E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (j : Fin M_ch) (p : Fin K_rel) : Fin D_c :=
  p9_relSlot hDc j true p

private abbrev hubRelSlot (_E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (j : Fin M_ch) (q : Fin K_rel) : Fin D_c :=
  p9_relSlot hDc j false q

private abbrev seamSlot (_E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (j : Fin M_ch) (r : Fin K_seam) : Fin D_c :=
  ⟨p9_chunkBase K_anc (K_anc + K_seam + K_rel) K_rel j + K_anc + r.1, by
    have := p9_chunkBase_add_lt hDc j (K_anc + r.1) (by have := r.2; omega)
    omega⟩

private lemma treeSlot_injective (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (h : Fin E.numHost) (hh : E.hubPres h = true) (j : Fin M_ch) :
    Function.Injective (E.treeSlot h hh j) := by
  intro u₁ u₂ heq
  have hv := congrArg Fin.val heq
  dsimp only [treeSlot, slotOf] at hv
  exact p9_slotOf_injective _ _ _ _ _ (Fin.ext (by omega))

private lemma cellSlot_at_anc (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (h : Fin E.numHost) (a : Fin K_anc) (ha : E.ancPres h a = true) :
    let nbrBW : Fin E.numCols × Fin D_c → ℕ := fun cs =>
      if hcs : cs.1 = E.col h ∧ ∃ j : Fin M_ch,
          cs.2.1 = p9_chunkBase K_anc (K_anc + K_seam + K_rel) K_rel j + a.1 then
        max (E.ancChunkW h a (Classical.choose hcs.2)) E.w_min
      else 0
    E.cellSlot h (E.ancSlot a) =
      some (true, E.ancExtCnt h a + ∑ cs : Fin E.numCols × Fin D_c, nbrBW cs,
        E.ancRefs h a, false :: false :: E.ancAux h a, E.ancExtCnt h a, nbrBW) := by
  dsimp only [cellSlot, p9_compileCell, ancSlot]
  rw [dif_pos E.hnc, dif_pos E.hwm, dif_pos a.2, if_pos ha]

private lemma cellSlot_at_tree (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (h : Fin E.numHost) (hh : E.hubPres h = true) (j : Fin M_ch) (u : Fin (E.nNodes h hh j)) :
    let s := E.treeSlot h hh j u
    let nbrBW : Fin E.numCols × Fin D_c → ℕ := fun cs =>
      if cs = (E.col h, s) then 0
      else p9_treeNbrBW_CD hDc (E.myColCD h) j (E.actLeaf h) (E.actLeaf_card_pos h hh)
        (E.leafW h j) E.w_min E.hwm (E.leafExtCD h j) u
        (⟨cs.1.1, lt_of_lt_of_le cs.1.2 E.hnc⟩, cs.2)
    let mask : List Bool := List.ofFn fun i : Fin (K_anc + K_seam + K_rel) => decide (i ∈ E.actLeaf h)
    let wList : List ℕ := List.ofFn (E.leafW h j)
    let extCSList : List (ℕ × ℕ) := List.ofFn fun i => ((E.leafExt h j i).1.1, (E.leafExt h j i).2.1)
    let auxB : List Bool := false :: true ::
      p9_packTreeAux D_c M_ch (K_anc + K_seam + K_rel) C_D E.w_min (E.col h).1 j.1
        mask wList extCSList u.1 (E.hubAux h j)
    E.cellSlot h s = some (false, ∑ cs : Fin E.numCols × Fin D_c, nbrBW cs, [], auxB, 0, nbrBW) := by
  intro s nbrBW mask wList extCSList auxB
  have hPos : 0 < E.blk := E.blk_pos
  have huLt : (E.slotOf h hh j u).1 < E.blk := by
    have := (E.slotOf h hh j u).2; dsimp only [blk]; omega
  have hSub : s.1 - K_anc = j.1 * E.blk + (E.slotOf h hh j u).1 := by
    dsimp only [s, treeSlot, p9_chunkBase, blk]; omega
  have hDiv : (s.1 - K_anc) / E.blk = j.1 := by
    rw [hSub, Nat.add_comm, Nat.add_mul_div_right _ _ hPos, Nat.div_eq_of_lt huLt, zero_add]
  have hMod : (s.1 - K_anc) % E.blk = (E.slotOf h hh j u).1 := by
    rw [hSub, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt huLt]
  have hna : ¬ s.1 < K_anc := by dsimp only [s, treeSlot, p9_chunkBase]; omega
  have hblk : 0 < E.blk ∧ (s.1 - K_anc) / E.blk < M_ch := ⟨hPos, hDiv ▸ j.2⟩
  have hjEq : (⟨(s.1 - K_anc) / E.blk, hblk.2⟩ : Fin M_ch) = j := Fin.ext hDiv
  dsimp only [cellSlot, p9_compileCell]
  rw [dif_pos E.hnc, dif_pos E.hwm, dif_neg hna, dif_pos hblk]
  have hoff : (s.1 - K_anc) % E.blk < 2 * (K_anc + K_seam + K_rel) := by
    rw [hMod]; exact (E.slotOf h hh j u).2
  rw [dif_pos hoff, if_pos hh, dif_pos (E.actLeaf_card_pos h hh)]
  have huEx : ∃ u' : Fin (p9_nNodes (E.actLeaf h).card (E.actLeaf_card_pos h hh)
        (E.leafW h ⟨(s.1 - K_anc) / E.blk, hblk.2⟩) E.w_min E.hwm),
      (p9_slotOf (E.actLeaf h) (E.actLeaf_card_pos h hh)
        (E.leafW h ⟨(s.1 - K_anc) / E.blk, hblk.2⟩) E.w_min E.hwm u').1 =
      (s.1 - K_anc) % E.blk := by
    rw [hjEq, hMod]; exact ⟨u, rfl⟩
  rw [dif_pos huEx]
  have hFinal : ∀ (j' : Fin M_ch) (hj' : j' = j)
      (hu' : ∃ u' : Fin (p9_nNodes (E.actLeaf h).card (E.actLeaf_card_pos h hh)
          (E.leafW h j') E.w_min E.hwm),
        (p9_slotOf (E.actLeaf h) (E.actLeaf_card_pos h hh)
          (E.leafW h j') E.w_min E.hwm u').1 = (s.1 - K_anc) % E.blk),
      let u' := Classical.choose hu'
      let nb' : Fin E.numCols × Fin D_c → ℕ := fun cs =>
        if cs = (E.col h, s) then 0
        else p9_treeNbrBW_CD hDc (E.myColCD h) j' (E.actLeaf h) (E.actLeaf_card_pos h hh)
          (E.leafW h j') E.w_min E.hwm (E.leafExtCD h j') u'
          (⟨cs.1.1, lt_of_lt_of_le cs.1.2 E.hnc⟩, cs.2)
      let ax' : List Bool := false :: true ::
        p9_packTreeAux D_c M_ch (K_anc + K_seam + K_rel) C_D E.w_min (E.col h).1 j'.1
          mask (List.ofFn (E.leafW h j'))
          (List.ofFn fun i => ((E.leafExt h j' i).1.1, (E.leafExt h j' i).2.1))
          u'.1 (E.hubAux h j')
      some (false, ∑ cs : Fin E.numCols × Fin D_c, nb' cs, ([] : List (Fin C_D)), ax', 0, nb') =
        some (false, ∑ cs : Fin E.numCols × Fin D_c, nbrBW cs, ([] : List (Fin C_D)), auxB, 0, nbrBW) := by
    rintro j' rfl hu'
    have huEq : Classical.choose hu' = u := by
      have hsp := Classical.choose_spec hu'
      exact p9_slotOf_injective _ _ _ _ _ (Fin.ext (hsp.trans hMod))
    simp only [huEq, nbrBW, mask, wList, extCSList, auxB]
  exact hFinal ⟨(s.1 - K_anc) / E.blk, hblk.2⟩ hjEq huEx

private lemma cellSlot_at_pass (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (h : Fin E.numHost) (j : Fin M_ch) (p : Fin K_rel) (hp : E.passPres h p = true) :
    let s := E.passSlot j p
    let e0 := E.passEnd h p 0
    let e1 := E.passEnd h p 1
    let cs0 : Fin E.numCols × Fin D_c := (e0.1, p9_relSlot hDc j e0.2.1 e0.2.2)
    let cs1 : Fin E.numCols × Fin D_c := (e1.1, p9_relSlot hDc j e1.2.1 e1.2.2)
    let nbrBW : Fin E.numCols × Fin D_c → ℕ := fun cs =>
      if cs = (E.col h, s) then 0
      else (if cs = cs0 then E.w_min else 0) + (if cs = cs1 then E.w_min else 0)
    E.cellSlot h s = some (false, ∑ cs : Fin E.numCols × Fin D_c, nbrBW cs, [], [true, false], 0, nbrBW) := by
  intro s e0 e1 cs0 cs1 nbrBW
  have hPos : 0 < E.blk := E.blk_pos
  have hpLt : 2 * (K_anc + K_seam + K_rel) + p.1 < E.blk := by
    have := p.2; dsimp only [blk]; omega
  have hSub : s.1 - K_anc = j.1 * E.blk + (2 * (K_anc + K_seam + K_rel) + p.1) := by
    simp only [s, p9_relSlot, ↓reduceIte, p9_chunkBase, blk]; omega
  have hDiv : (s.1 - K_anc) / E.blk = j.1 := by
    rw [hSub, Nat.add_comm, Nat.add_mul_div_right _ _ hPos, Nat.div_eq_of_lt hpLt, zero_add]
  have hMod : (s.1 - K_anc) % E.blk = 2 * (K_anc + K_seam + K_rel) + p.1 := by
    rw [hSub, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hpLt]
  have hna : ¬ s.1 < K_anc := by
    simp only [s, p9_relSlot, ↓reduceIte, p9_chunkBase]; omega
  have hblk : 0 < E.blk ∧ (s.1 - K_anc) / E.blk < M_ch := ⟨hPos, hDiv ▸ j.2⟩
  have hjEq : (⟨(s.1 - K_anc) / E.blk, hblk.2⟩ : Fin M_ch) = j := Fin.ext hDiv
  have hnoff : ¬ (s.1 - K_anc) % E.blk < 2 * (K_anc + K_seam + K_rel) := by rw [hMod]; omega
  have hpEq : (⟨(s.1 - K_anc) % E.blk - 2 * (K_anc + K_seam + K_rel), by
      have hrem : (s.1 - K_anc) % E.blk < E.blk := Nat.mod_lt _ hblk.1
      dsimp only [blk] at hrem ⊢; omega⟩ : Fin K_rel) = p := Fin.ext (by dsimp only; rw [hMod]; omega)
  dsimp only [cellSlot, p9_compileCell]
  rw [dif_pos E.hnc, dif_pos E.hwm, dif_neg hna, dif_pos hblk, dif_neg hnoff]
  simp only [hpEq, hjEq, hp, ↓reduceIte, nbrBW, cs0, cs1, e0, e1]

private lemma occ_cases (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (h : Fin E.numHost) (s : Fin D_c) (hocc : E.occ h s = true) :
    (∃ a : Fin K_anc, s = E.ancSlot a ∧ E.ancPres h a = true) ∨
    (∃ (hh : E.hubPres h = true) (j : Fin M_ch) (u : Fin (E.nNodes h hh j)), s = E.treeSlot h hh j u) ∨
    (∃ (j : Fin M_ch) (p : Fin K_rel), s = E.passSlot j p ∧ E.passPres h p = true) := by
  dsimp only [occ, cellSlot, p9_compileCell] at hocc
  rw [dif_pos E.hnc, dif_pos E.hwm] at hocc
  by_cases ha : s.1 < K_anc
  · rw [dif_pos ha] at hocc
    by_cases hap : E.ancPres h ⟨s.1, ha⟩ = true
    · exact Or.inl ⟨⟨s.1, ha⟩, Fin.ext rfl, hap⟩
    · rw [if_neg hap] at hocc; simp at hocc
  · rw [dif_neg ha] at hocc
    by_cases hblk : 0 < E.blk ∧ (s.1 - K_anc) / E.blk < M_ch
    · rw [dif_pos hblk] at hocc
      let j : Fin M_ch := ⟨(s.1 - K_anc) / E.blk, hblk.2⟩
      let off : ℕ := (s.1 - K_anc) % E.blk
      have hDivMod : E.blk * j.1 + off = s.1 - K_anc := Nat.div_add_mod (s.1 - K_anc) E.blk
      by_cases hoff : off < 2 * (K_anc + K_seam + K_rel)
      · rw [dif_pos hoff] at hocc
        by_cases hh : E.hubPres h = true
        · rw [if_pos hh] at hocc
          have hk : 1 ≤ (E.actLeaf h).card := E.actLeaf_card_pos h hh
          rw [dif_pos hk] at hocc
          by_cases hu : ∃ u : Fin (E.nNodes h hh j), (E.slotOf h hh j u).1 = off
          · rcases hu with ⟨u, huEq⟩
            refine Or.inr (Or.inl ⟨hh, j, u, Fin.ext ?_⟩)
            dsimp only [treeSlot, p9_chunkBase, blk] at hDivMod ⊢
            have hmul : (2 * (K_anc + K_seam + K_rel) + K_rel) * j.1 =
                j.1 * (2 * (K_anc + K_seam + K_rel) + K_rel) := Nat.mul_comm _ _
            rw [huEq]; omega
          · rw [dif_neg hu] at hocc; simp at hocc
        · rw [if_neg hh] at hocc; simp at hocc
      · rw [dif_neg hoff] at hocc
        let p : Fin K_rel := ⟨off - 2 * (K_anc + K_seam + K_rel), by
          have hrem : off < E.blk := Nat.mod_lt _ hblk.1; dsimp only [blk] at hrem; omega⟩
        by_cases hpp : E.passPres h p = true
        · refine Or.inr (Or.inr ⟨j, p, Fin.ext ?_, hpp⟩)
          simp only [passSlot, p9_relSlot, ↓reduceIte, p9_chunkBase, blk, p] at hDivMod ⊢
          have hmul : (2 * (K_anc + K_seam + K_rel) + K_rel) * j.1 =
              j.1 * (2 * (K_anc + K_seam + K_rel) + K_rel) := Nat.mul_comm _ _
          omega
        · rw [if_neg hpp] at hocc; simp at hocc
    · rw [dif_neg hblk] at hocc; simp at hocc

private lemma leafExt_ne_treeSlot (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (h : Fin E.numHost) (hh : E.hubPres h = true) (j : Fin M_ch)
    (idx : Fin (E.actLeaf h).card) (v : Fin (E.nNodes h hh j)) :
    E.leafExt h j idx ≠ (E.col h, E.treeSlot h hh j v) := by
  intro heq
  dsimp only [leafExt, p9_cellLeafExtCS] at heq
  set i := ((E.actLeaf h).orderIsoOfFin rfl idx).1
  have hiMem : i ∈ E.actLeaf h := ((E.actLeaf h).orderIsoOfFin rfl idx).2
  simp only [actLeaf, p9_cellActLeafSet, Finset.mem_filter, Finset.mem_univ, true_and] at hiMem
  by_cases h1 : i.1 < K_anc
  · rw [dif_pos h1] at heq
    have hs := congrArg (fun x => x.2.1) heq
    dsimp only [treeSlot, p9_chunkBase] at hs
    have hi1 : (((p9_cellActLeafSet (E.ancPres h) (E.seamPres h) (E.hubRelPres h)).orderIsoOfFin rfl idx).1 :
        Fin (K_anc + K_seam + K_rel)).1 < K_anc := h1
    omega
  · rw [dif_neg h1] at heq hiMem
    by_cases h2 : i.1 < K_anc + K_seam
    · rw [dif_pos h2] at heq hiMem
      have hc : E.seamNbrCol h ⟨i.1 - K_anc, _⟩ = E.col h := congrArg Prod.fst heq
      rcases E.hSeamCov h ⟨i.1 - K_anc, _⟩ hiMem with ⟨e, he | he⟩
      · have hsp := E.hSeamSpec e
        rw [he] at hsp
        exact E.col_ne_of_adj hsp.1 (hc.symm.trans hsp.2.2.2.1)
      · have hsp := E.hSeamSpec e
        rw [he] at hsp
        exact E.col_ne_of_adj (E.hadj_sym _ _ ▸ hsp.1) (hc.symm.trans hsp.2.2.2.2.2.1)
    · rw [dif_neg h2] at heq hiMem
      have hc : E.hubRelNbrCol h ⟨i.1 - (K_anc + K_seam), _⟩ = E.col h := congrArg Prod.fst heq
      rcases E.hHubRelCov h ⟨i.1 - (K_anc + K_seam), _⟩ hiMem with ⟨ρ, hρ | hρ⟩
      · have hsp := E.hRelEndSpec ρ
        have hadj := E.hRelAdj ρ ⟨0, E.hRelPos ρ⟩
        have h1' : (E.relNode ρ ⟨0, Nat.succ_pos _⟩).1 = h := congrArg Prod.fst hρ
        have h2' : (E.relNode ρ ⟨0, Nat.succ_pos _⟩).2.2 = ⟨i.1 - (K_anc + K_seam), _⟩ :=
          congrArg (fun x => x.2.2) hρ
        have hnc := hsp.2.1
        rw [h1', h2'] at hnc
        rw [h1'] at hadj
        exact E.col_ne_of_adj hadj (hc.symm.trans hnc)
      · have hsp := E.hRelEndSpec ρ
        have hpos := E.hRelPos ρ
        have hadj := E.hRelAdj ρ ⟨E.relLen ρ - 1, by omega⟩
        have h1' : (E.relNode ρ ⟨E.relLen ρ, Nat.lt_succ_self _⟩).1 = h := congrArg Prod.fst hρ
        have h2' : (E.relNode ρ ⟨E.relLen ρ, Nat.lt_succ_self _⟩).2.2 = ⟨i.1 - (K_anc + K_seam), _⟩ :=
          congrArg (fun x => x.2.2) hρ
        have hnc := hsp.2.2.2.2.2.2.1
        rw [h1', h2'] at hnc
        have hL_eq : (⟨E.relLen ρ - 1 + 1, Nat.succ_lt_succ (by omega : E.relLen ρ - 1 < E.relLen ρ)⟩ :
            Fin (E.relLen ρ + 1)) = ⟨E.relLen ρ, Nat.lt_succ_self _⟩ := Fin.ext (by dsimp only; omega)
        rw [hL_eq, h1'] at hadj
        exact E.col_ne_of_adj (E.hadj_sym _ _ ▸ hadj) (hc.symm.trans hnc)

private def leafIdxOf (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (h : Fin E.numHost) (i : Fin (K_anc + K_seam + K_rel)) (hi : i ∈ E.actLeaf h) :
    Fin (E.actLeaf h).card :=
  ((E.actLeaf h).orderIsoOfFin rfl).symm ⟨i, hi⟩

private lemma orderIso_leafIdxOf (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (h : Fin E.numHost) (i : Fin (K_anc + K_seam + K_rel)) (hi : i ∈ E.actLeaf h) :
    ((E.actLeaf h).orderIsoOfFin rfl (E.leafIdxOf h i hi)).1 = i := by
  dsimp only [leafIdxOf]
  exact congrArg Subtype.val (((E.actLeaf h).orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩)

private lemma treeSlot_leafIdxOf (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (h : Fin E.numHost) (hh : E.hubPres h = true) (j : Fin M_ch)
    (i : Fin (K_anc + K_seam + K_rel)) (hi : i ∈ E.actLeaf h) :
    (E.treeSlot h hh j (E.leafIdx h hh j (E.leafIdxOf h i hi))).1 =
      p9_chunkBase K_anc (K_anc + K_seam + K_rel) K_rel j + i.1 := by
  dsimp only [treeSlot, slotOf, leafIdx]
  rw [p9_slotOf_leaf, E.orderIso_leafIdxOf h i hi]

private lemma mem_actLeaf_anc (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (h : Fin E.numHost) (a : Fin K_anc) (ha : E.ancPres h a = true) :
    (⟨a.1, by have := a.2; omega⟩ : Fin (K_anc + K_seam + K_rel)) ∈ E.actLeaf h := by
  simp only [p9_cellActLeafSet, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [dif_pos a.2]; exact ha

private lemma mem_actLeaf_seam (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (h : Fin E.numHost) (r : Fin K_seam) (hr : E.seamPres h r = true) :
    (⟨K_anc + r.1, by have := r.2; omega⟩ : Fin (K_anc + K_seam + K_rel)) ∈ E.actLeaf h := by
  simp only [p9_cellActLeafSet, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [dif_neg (by omega), dif_pos (by have := r.2; omega)]
  have hrEq : (⟨K_anc + r.1 - K_anc, by have := r.2; omega⟩ : Fin K_seam) = r := Fin.ext (by dsimp; omega)
  rw [hrEq]; exact hr

private lemma mem_actLeaf_hubRel (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (h : Fin E.numHost) (q : Fin K_rel) (hq : E.hubRelPres h q = true) :
    (⟨K_anc + K_seam + q.1, by have := q.2; omega⟩ : Fin (K_anc + K_seam + K_rel)) ∈ E.actLeaf h := by
  simp only [p9_cellActLeafSet, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [dif_neg (by omega), dif_neg (by omega)]
  have hqEq : (⟨K_anc + K_seam + q.1 - (K_anc + K_seam), by have := q.2; omega⟩ : Fin K_rel) = q :=
    Fin.ext (by dsimp; omega)
  rw [hqEq]; exact hq

private lemma p9_eq_of_CD_eq {numCols C_D D_c : ℕ} (hnc : numCols ≤ C_D)
    {a b : Fin numCols × Fin D_c}
    (h : ((⟨a.1.1, lt_of_lt_of_le a.1.2 hnc⟩ : Fin C_D), a.2) =
         ((⟨b.1.1, lt_of_lt_of_le b.1.2 hnc⟩ : Fin C_D), b.2)) : a = b :=
  Prod.ext (Fin.ext (congrArg (fun x : Fin C_D × Fin D_c => x.1.1) h))
    (congrArg (fun x : Fin C_D × Fin D_c => x.2) h)

private lemma leafExt_anc (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (h : Fin E.numHost) (j : Fin M_ch) (a : Fin K_anc) (ha : E.ancPres h a = true) :
    E.leafExt h j (E.leafIdxOf h ⟨a.1, by have := a.2; omega⟩ (E.mem_actLeaf_anc h a ha)) =
      (E.col h, E.ancSlot a) := by
  dsimp only [leafExt, p9_cellLeafExtCS]
  have hOrd := E.orderIso_leafIdxOf h ⟨a.1, by have := a.2; omega⟩ (E.mem_actLeaf_anc h a ha)
  have h1 : (((E.actLeaf h).orderIsoOfFin rfl
      (E.leafIdxOf h ⟨a.1, by have := a.2; omega⟩ (E.mem_actLeaf_anc h a ha))).1 :
      Fin (K_anc + K_seam + K_rel)).1 < K_anc := by rw [hOrd]; exact a.2
  rw [dif_pos h1]
  refine Prod.ext rfl (Fin.ext ?_)
  dsimp only [ancSlot]; rw [hOrd]

private lemma leafW_anc (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (h : Fin E.numHost) (j : Fin M_ch) (a : Fin K_anc) (ha : E.ancPres h a = true) :
    E.leafW h j (E.leafIdxOf h ⟨a.1, by have := a.2; omega⟩ (E.mem_actLeaf_anc h a ha)) =
      E.ancChunkW h a j := by
  dsimp only [leafW, p9_cellLeafW]
  have hOrd := E.orderIso_leafIdxOf h ⟨a.1, by have := a.2; omega⟩ (E.mem_actLeaf_anc h a ha)
  have h1 : (((E.actLeaf h).orderIsoOfFin rfl
      (E.leafIdxOf h ⟨a.1, by have := a.2; omega⟩ (E.mem_actLeaf_anc h a ha))).1 :
      Fin (K_anc + K_seam + K_rel)).1 < K_anc := by rw [hOrd]; exact a.2
  rw [dif_pos h1]
  congr 1; apply Fin.ext; dsimp only; rw [hOrd]

private lemma leafExt_seam (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (h : Fin E.numHost) (j : Fin M_ch) (r : Fin K_seam) (hr : E.seamPres h r = true) :
    E.leafExt h j (E.leafIdxOf h ⟨K_anc + r.1, by have := r.2; omega⟩ (E.mem_actLeaf_seam h r hr)) =
      (E.seamNbrCol h r, E.seamSlot j (E.seamNbrIdx h r)) := by
  dsimp only [leafExt, p9_cellLeafExtCS]
  have hOrd := E.orderIso_leafIdxOf h ⟨K_anc + r.1, by have := r.2; omega⟩ (E.mem_actLeaf_seam h r hr)
  have h1 : ¬ (((E.actLeaf h).orderIsoOfFin rfl
      (E.leafIdxOf h ⟨K_anc + r.1, by have := r.2; omega⟩ (E.mem_actLeaf_seam h r hr))).1 :
      Fin (K_anc + K_seam + K_rel)).1 < K_anc := by rw [hOrd]; dsimp only; omega
  have h2 : (((E.actLeaf h).orderIsoOfFin rfl
      (E.leafIdxOf h ⟨K_anc + r.1, by have := r.2; omega⟩ (E.mem_actLeaf_seam h r hr))).1 :
      Fin (K_anc + K_seam + K_rel)).1 < K_anc + K_seam := by rw [hOrd]; dsimp only; have := r.2; omega
  rw [dif_neg h1, dif_pos h2]
  have hrEq : (⟨(((E.actLeaf h).orderIsoOfFin rfl
      (E.leafIdxOf h ⟨K_anc + r.1, by have := r.2; omega⟩ (E.mem_actLeaf_seam h r hr))).1 :
      Fin (K_anc + K_seam + K_rel)).1 - K_anc,
      Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) h2⟩ : Fin K_seam) = r := by
    apply Fin.ext; dsimp only; rw [hOrd]; dsimp only; omega
  have h1st : E.seamNbrCol h ⟨(((E.actLeaf h).orderIsoOfFin rfl
      (E.leafIdxOf h ⟨K_anc + r.1, by have := r.2; omega⟩ (E.mem_actLeaf_seam h r hr))).1 :
      Fin (K_anc + K_seam + K_rel)).1 - K_anc,
      Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) h2⟩ = E.seamNbrCol h r :=
    congrArg (E.seamNbrCol h) hrEq
  refine Prod.ext h1st (Fin.ext ?_)
  dsimp only [seamSlot]; rw [hrEq]

private lemma leafW_seam (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (h : Fin E.numHost) (j : Fin M_ch) (r : Fin K_seam) (hr : E.seamPres h r = true) :
    E.leafW h j (E.leafIdxOf h ⟨K_anc + r.1, by have := r.2; omega⟩ (E.mem_actLeaf_seam h r hr)) =
      E.seamChunkW h r j := by
  dsimp only [leafW, p9_cellLeafW]
  have hOrd := E.orderIso_leafIdxOf h ⟨K_anc + r.1, by have := r.2; omega⟩ (E.mem_actLeaf_seam h r hr)
  have h1 : ¬ (((E.actLeaf h).orderIsoOfFin rfl
      (E.leafIdxOf h ⟨K_anc + r.1, by have := r.2; omega⟩ (E.mem_actLeaf_seam h r hr))).1 :
      Fin (K_anc + K_seam + K_rel)).1 < K_anc := by rw [hOrd]; dsimp only; omega
  have h2 : (((E.actLeaf h).orderIsoOfFin rfl
      (E.leafIdxOf h ⟨K_anc + r.1, by have := r.2; omega⟩ (E.mem_actLeaf_seam h r hr))).1 :
      Fin (K_anc + K_seam + K_rel)).1 < K_anc + K_seam := by rw [hOrd]; dsimp only; have := r.2; omega
  rw [dif_neg h1, dif_pos h2]
  congr 1; apply Fin.ext; dsimp only; rw [hOrd]; dsimp only; omega

private lemma leafExt_hubRel (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (h : Fin E.numHost) (j : Fin M_ch) (q : Fin K_rel) (hq : E.hubRelPres h q = true) :
    E.leafExt h j (E.leafIdxOf h ⟨K_anc + K_seam + q.1, by have := q.2; omega⟩
        (E.mem_actLeaf_hubRel h q hq)) =
      (E.hubRelNbrCol h q, p9_relSlot hDc j (E.hubRelNbrIsPass h q) (E.hubRelNbrIdx h q)) := by
  dsimp only [leafExt, p9_cellLeafExtCS]
  have hOrd := E.orderIso_leafIdxOf h ⟨K_anc + K_seam + q.1, by have := q.2; omega⟩
    (E.mem_actLeaf_hubRel h q hq)
  have h1 : ¬ (((E.actLeaf h).orderIsoOfFin rfl
      (E.leafIdxOf h ⟨K_anc + K_seam + q.1, by have := q.2; omega⟩
        (E.mem_actLeaf_hubRel h q hq))).1 : Fin (K_anc + K_seam + K_rel)).1 < K_anc := by
    rw [hOrd]; dsimp only; omega
  have h2 : ¬ (((E.actLeaf h).orderIsoOfFin rfl
      (E.leafIdxOf h ⟨K_anc + K_seam + q.1, by have := q.2; omega⟩
        (E.mem_actLeaf_hubRel h q hq))).1 : Fin (K_anc + K_seam + K_rel)).1 < K_anc + K_seam := by
    rw [hOrd]; dsimp only; omega
  rw [dif_neg h1, dif_neg h2]
  have hqEq : (⟨(((E.actLeaf h).orderIsoOfFin rfl
      (E.leafIdxOf h ⟨K_anc + K_seam + q.1, by have := q.2; omega⟩
        (E.mem_actLeaf_hubRel h q hq))).1 : Fin (K_anc + K_seam + K_rel)).1 - (K_anc + K_seam),
      Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h2)
        (((E.actLeaf h).orderIsoOfFin rfl
          (E.leafIdxOf h ⟨K_anc + K_seam + q.1, by have := q.2; omega⟩
            (E.mem_actLeaf_hubRel h q hq))).1 : Fin (K_anc + K_seam + K_rel)).2⟩ : Fin K_rel) = q := by
    apply Fin.ext; dsimp only; rw [hOrd]; dsimp only; omega
  rw [hqEq]

private lemma leafW_hubRel (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (h : Fin E.numHost) (j : Fin M_ch) (q : Fin K_rel) (hq : E.hubRelPres h q = true) :
    E.leafW h j (E.leafIdxOf h ⟨K_anc + K_seam + q.1, by have := q.2; omega⟩
        (E.mem_actLeaf_hubRel h q hq)) =
      E.hubRelW h q j := by
  dsimp only [leafW, p9_cellLeafW]
  have hOrd := E.orderIso_leafIdxOf h ⟨K_anc + K_seam + q.1, by have := q.2; omega⟩
    (E.mem_actLeaf_hubRel h q hq)
  have h1 : ¬ (((E.actLeaf h).orderIsoOfFin rfl
      (E.leafIdxOf h ⟨K_anc + K_seam + q.1, by have := q.2; omega⟩
        (E.mem_actLeaf_hubRel h q hq))).1 : Fin (K_anc + K_seam + K_rel)).1 < K_anc := by
    rw [hOrd]; dsimp only; omega
  have h2 : ¬ (((E.actLeaf h).orderIsoOfFin rfl
      (E.leafIdxOf h ⟨K_anc + K_seam + q.1, by have := q.2; omega⟩
        (E.mem_actLeaf_hubRel h q hq))).1 : Fin (K_anc + K_seam + K_rel)).1 < K_anc + K_seam := by
    rw [hOrd]; dsimp only; omega
  rw [dif_neg h1, dif_neg h2]
  congr 1; apply Fin.ext; dsimp only; rw [hOrd]; dsimp only; omega

private lemma treeNbrBW_CD_zero_ge (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (h : Fin E.numHost) (hh : E.hubPres h = true) (j : Fin M_ch)
    (u : Fin (E.nNodes h hh j)) (cs : Fin C_D × Fin D_c) (hge : E.numCols ≤ cs.1.1) :
    p9_treeNbrBW_CD hDc (E.myColCD h) j (E.actLeaf h) (E.actLeaf_card_pos h hh)
      (E.leafW h j) E.w_min E.hwm (E.leafExtCD h j) u cs = 0 := by
  dsimp only [p9_treeNbrBW_CD]
  have h1 : (Finset.univ.filter fun e : Fin (E.nInt h hh j) =>
      ((E.edgeEnd h hh j e).1 = u ∧ (E.myColCD h, E.treeSlot h hh j (E.edgeEnd h hh j e).2) = cs) ∨
      ((E.edgeEnd h hh j e).2 = u ∧ (E.myColCD h, E.treeSlot h hh j (E.edgeEnd h hh j e).1) = cs)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro e _ hcond
    rcases hcond with ⟨_, hcs⟩ | ⟨_, hcs⟩ <;>
    · have hfst : (E.col h).1 = cs.1.1 := congrArg (fun x : Fin C_D × Fin D_c => x.1.1) hcs
      have := (E.col h).2; omega
  have h2 : (Finset.univ.filter fun i : Fin (E.actLeaf h).card =>
      E.leafIdx h hh j i = u ∧ E.leafExtCD h j i = cs) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro i _ hcond
    have hfst : (E.leafExt h j i).1.1 = cs.1.1 := congrArg (fun x : Fin C_D × Fin D_c => x.1.1) hcond.2
    have := (E.leafExt h j i).1.2; omega
  rw [h1, h2]; simp

private lemma treeNbrBW_CD_zero_self (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (h : Fin E.numHost) (hh : E.hubPres h = true) (j : Fin M_ch)
    (u : Fin (E.nNodes h hh j)) :
    p9_treeNbrBW_CD hDc (E.myColCD h) j (E.actLeaf h) (E.actLeaf_card_pos h hh)
      (E.leafW h j) E.w_min E.hwm (E.leafExtCD h j) u (E.myColCD h, E.treeSlot h hh j u) = 0 := by
  dsimp only [p9_treeNbrBW_CD]
  have hNoLoop := (p9_tree (E.actLeaf h).card (E.actLeaf_card_pos h hh) (E.leafW h j) E.w_min E.hwm).hNoLoop
  have h1 : (Finset.univ.filter fun e : Fin (E.nInt h hh j) =>
      ((E.edgeEnd h hh j e).1 = u ∧ (E.myColCD h, E.treeSlot h hh j (E.edgeEnd h hh j e).2) =
        (E.myColCD h, E.treeSlot h hh j u)) ∨
      ((E.edgeEnd h hh j e).2 = u ∧ (E.myColCD h, E.treeSlot h hh j (E.edgeEnd h hh j e).1) =
        (E.myColCD h, E.treeSlot h hh j u))) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro e _ hcond
    rcases hcond with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hNoLoop e (h1.trans (E.treeSlot_injective h hh j (congrArg Prod.snd h2)).symm)
    · exact hNoLoop e ((E.treeSlot_injective h hh j (congrArg Prod.snd h2)).trans h1.symm)
  have h2 : (Finset.univ.filter fun i : Fin (E.actLeaf h).card =>
      E.leafIdx h hh j i = u ∧ E.leafExtCD h j i = (E.myColCD h, E.treeSlot h hh j u)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro i _ hcond
    exact E.leafExt_ne_treeSlot h hh j i u (p9_eq_of_CD_eq E.hnc hcond.2)
  rw [h1, h2]; simp

private lemma nbrBW_at_tree_eq (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (h : Fin E.numHost) (hh : E.hubPres h = true) (j : Fin M_ch)
    (u : Fin (E.nNodes h hh j)) (cs : Fin E.numCols × Fin D_c) :
    E.nbrBW h (E.treeSlot h hh j u) cs =
      p9_treeNbrBW_CD hDc (E.myColCD h) j (E.actLeaf h) (E.actLeaf_card_pos h hh)
        (E.leafW h j) E.w_min E.hwm (E.leafExtCD h j) u
        (⟨cs.1.1, lt_of_lt_of_le cs.1.2 E.hnc⟩, cs.2) := by
  dsimp only [nbrBW]
  rw [E.cellSlot_at_tree h hh j u]; dsimp only
  split_ifs with hself
  · subst hself; symm; exact E.treeNbrBW_CD_zero_self h hh j u
  · rfl

private lemma treeNbrBW_at_node (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (h : Fin E.numHost) (hh : E.hubPres h = true) (j : Fin M_ch)
    (u v : Fin (E.nNodes h hh j)) :
    E.nbrBW h (E.treeSlot h hh j u) (E.col h, E.treeSlot h hh j v) =
      ∑ e ∈ Finset.univ.filter (fun e : Fin (E.nInt h hh j) =>
          ((E.edgeEnd h hh j e).1 = u ∧ (E.edgeEnd h hh j e).2 = v) ∨
          ((E.edgeEnd h hh j e).2 = u ∧ (E.edgeEnd h hh j e).1 = v)),
        E.edgeW h hh j e := by
  rw [E.nbrBW_at_tree_eq h hh j u]
  dsimp only [p9_treeNbrBW_CD]
  have hLeaf0 : (Finset.univ.filter fun i : Fin (E.actLeaf h).card =>
      E.leafIdx h hh j i = u ∧ E.leafExtCD h j i = (E.myColCD h, E.treeSlot h hh j v)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro i _ hcond
    exact E.leafExt_ne_treeSlot h hh j i v (p9_eq_of_CD_eq E.hnc hcond.2)
  rw [hLeaf0, Finset.sum_empty, add_zero]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, true_and]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1, E.treeSlot_injective h hh j h2⟩
    · exact Or.inr ⟨h1, E.treeSlot_injective h hh j h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1, congrArg (E.treeSlot h hh j) h2⟩
    · exact Or.inr ⟨h1, congrArg (E.treeSlot h hh j) h2⟩

private lemma treeNbrBW_at_leaf (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (h : Fin E.numHost) (hh : E.hubPres h = true) (j : Fin M_ch)
    (idx : Fin (E.actLeaf h).card) :
    E.nbrBW h (E.treeSlot h hh j (E.leafIdx h hh j idx)) (E.leafExt h j idx) =
      max (E.leafW h j idx) E.w_min := by
  rw [E.nbrBW_at_tree_eq h hh j]
  dsimp only [p9_treeNbrBW_CD]
  have hEdge0 : (Finset.univ.filter fun e : Fin (E.nInt h hh j) =>
      ((E.edgeEnd h hh j e).1 = E.leafIdx h hh j idx ∧
        (E.myColCD h, E.treeSlot h hh j (E.edgeEnd h hh j e).2) = E.leafExtCD h j idx) ∨
      ((E.edgeEnd h hh j e).2 = E.leafIdx h hh j idx ∧
        (E.myColCD h, E.treeSlot h hh j (E.edgeEnd h hh j e).1) = E.leafExtCD h j idx)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro e _ hcond
    rcases hcond with ⟨_, hEq⟩ | ⟨_, hEq⟩ <;>
    · exact E.leafExt_ne_treeSlot h hh j idx _ (p9_eq_of_CD_eq E.hnc hEq.symm)
  have hLeafInj := (p9_tree (E.actLeaf h).card (E.actLeaf_card_pos h hh) (E.leafW h j) E.w_min E.hwm).hLeafInj
  have hLeafSingle : (Finset.univ.filter fun i : Fin (E.actLeaf h).card =>
      E.leafIdx h hh j i = E.leafIdx h hh j idx ∧ E.leafExtCD h j i = E.leafExtCD h j idx) = {idx} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hi; exact hLeafInj hi.1
    · rintro rfl; exact ⟨rfl, rfl⟩
  rw [hEdge0, Finset.sum_empty, zero_add, hLeafSingle, Finset.sum_singleton]

private lemma treeNbrBW_pos_cases (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (h : Fin E.numHost) (hh : E.hubPres h = true) (j : Fin M_ch)
    (u : Fin (E.nNodes h hh j)) (cs : Fin E.numCols × Fin D_c)
    (hpos : 0 < E.nbrBW h (E.treeSlot h hh j u) cs) :
    (∃ v : Fin (E.nNodes h hh j), v ≠ u ∧ cs = (E.col h, E.treeSlot h hh j v) ∧
      E.w_min ≤ E.nbrBW h (E.treeSlot h hh j u) cs) ∨
    (∃ idx : Fin (E.actLeaf h).card, E.leafIdx h hh j idx = u ∧ cs = E.leafExt h j idx ∧
      E.nbrBW h (E.treeSlot h hh j u) cs = max (E.leafW h j idx) E.w_min) := by
  rw [E.nbrBW_at_tree_eq h hh j u] at hpos
  dsimp only [p9_treeNbrBW_CD] at hpos
  by_cases h1 : 0 < ∑ e ∈ Finset.univ.filter (fun e : Fin (E.nInt h hh j) =>
      ((E.edgeEnd h hh j e).1 = u ∧ (E.myColCD h, E.treeSlot h hh j (E.edgeEnd h hh j e).2) =
        (⟨cs.1.1, lt_of_lt_of_le cs.1.2 E.hnc⟩, cs.2)) ∨
      ((E.edgeEnd h hh j e).2 = u ∧ (E.myColCD h, E.treeSlot h hh j (E.edgeEnd h hh j e).1) =
        (⟨cs.1.1, lt_of_lt_of_le cs.1.2 E.hnc⟩, cs.2))), E.edgeW h hh j e
  · obtain ⟨e, heMem, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.pos_iff_ne_zero.mp h1)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at heMem
    have hNoLoop := (p9_tree (E.actLeaf h).card (E.actLeaf_card_pos h hh) (E.leafW h j) E.w_min E.hwm).hNoLoop e
    have hEdgeW := (p9_tree (E.actLeaf h).card (E.actLeaf_card_pos h hh) (E.leafW h j) E.w_min E.hwm).hEdgeW e
    rcases heMem with ⟨hu1, hcs⟩ | ⟨hu2, hcs⟩
    · refine Or.inl ⟨(E.edgeEnd h hh j e).2, fun heq => hNoLoop (hu1.trans heq.symm),
        p9_eq_of_CD_eq E.hnc hcs.symm, ?_⟩
      rw [E.nbrBW_at_tree_eq h hh j u]; dsimp only [p9_treeNbrBW_CD]
      have hle : E.edgeW h hh j e ≤ ∑ e' ∈ Finset.univ.filter (fun e' : Fin (E.nInt h hh j) =>
          ((E.edgeEnd h hh j e').1 = u ∧ (E.myColCD h, E.treeSlot h hh j (E.edgeEnd h hh j e').2) =
            (⟨cs.1.1, lt_of_lt_of_le cs.1.2 E.hnc⟩, cs.2)) ∨
          ((E.edgeEnd h hh j e').2 = u ∧ (E.myColCD h, E.treeSlot h hh j (E.edgeEnd h hh j e').1) =
            (⟨cs.1.1, lt_of_lt_of_le cs.1.2 E.hnc⟩, cs.2))), E.edgeW h hh j e' :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hu1, hcs⟩⟩)
      exact le_trans hEdgeW (le_trans hle (Nat.le_add_right _ _))
    · refine Or.inl ⟨(E.edgeEnd h hh j e).1, fun heq => hNoLoop (heq.trans hu2.symm),
        p9_eq_of_CD_eq E.hnc hcs.symm, ?_⟩
      rw [E.nbrBW_at_tree_eq h hh j u]; dsimp only [p9_treeNbrBW_CD]
      have hle : E.edgeW h hh j e ≤ ∑ e' ∈ Finset.univ.filter (fun e' : Fin (E.nInt h hh j) =>
          ((E.edgeEnd h hh j e').1 = u ∧ (E.myColCD h, E.treeSlot h hh j (E.edgeEnd h hh j e').2) =
            (⟨cs.1.1, lt_of_lt_of_le cs.1.2 E.hnc⟩, cs.2)) ∨
          ((E.edgeEnd h hh j e').2 = u ∧ (E.myColCD h, E.treeSlot h hh j (E.edgeEnd h hh j e').1) =
            (⟨cs.1.1, lt_of_lt_of_le cs.1.2 E.hnc⟩, cs.2))), E.edgeW h hh j e' :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hu2, hcs⟩⟩)
      exact le_trans hEdgeW (le_trans hle (Nat.le_add_right _ _))
  · have h2 : 0 < ∑ i ∈ Finset.univ.filter (fun i : Fin (E.actLeaf h).card =>
        E.leafIdx h hh j i = u ∧ E.leafExtCD h j i =
          (⟨cs.1.1, lt_of_lt_of_le cs.1.2 E.hnc⟩, cs.2)), max (E.leafW h j i) E.w_min := by
      have h1z : (∑ e ∈ Finset.univ.filter (fun e : Fin (E.nInt h hh j) =>
        ((E.edgeEnd h hh j e).1 = u ∧ (E.myColCD h, E.treeSlot h hh j (E.edgeEnd h hh j e).2) =
          (⟨cs.1.1, lt_of_lt_of_le cs.1.2 E.hnc⟩, cs.2)) ∨
        ((E.edgeEnd h hh j e).2 = u ∧ (E.myColCD h, E.treeSlot h hh j (E.edgeEnd h hh j e).1) =
          (⟨cs.1.1, lt_of_lt_of_le cs.1.2 E.hnc⟩, cs.2))), E.edgeW h hh j e) = 0 := Nat.eq_zero_of_not_pos h1
      rw [h1z, zero_add] at hpos; exact hpos
    obtain ⟨idx, hidxMem, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.pos_iff_ne_zero.mp h2)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidxMem
    have hcsEq : cs = E.leafExt h j idx := p9_eq_of_CD_eq E.hnc hidxMem.2.symm
    refine Or.inr ⟨idx, hidxMem.1, hcsEq, ?_⟩
    rw [← hidxMem.1, hcsEq]
    exact E.treeNbrBW_at_leaf h hh j idx

private lemma treeNbrBW_sum_eq (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (h : Fin E.numHost) (hh : E.hubPres h = true) (j : Fin M_ch)
    (u : Fin (E.nNodes h hh j)) :
    (∑ cs : Fin E.numCols × Fin D_c, E.nbrBW h (E.treeSlot h hh j u) cs) =
      (∑ e ∈ Finset.univ.filter (fun e : Fin (E.nInt h hh j) =>
          (E.edgeEnd h hh j e).1 = u ∨ (E.edgeEnd h hh j e).2 = u), E.edgeW h hh j e) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin (E.actLeaf h).card => E.leafIdx h hh j i = u),
        max (E.leafW h j i) E.w_min) := by
  have hNoLoop := (p9_tree (E.actLeaf h).card (E.actLeaf_card_pos h hh) (E.leafW h j) E.w_min E.hwm).hNoLoop
  calc (∑ cs : Fin E.numCols × Fin D_c, E.nbrBW h (E.treeSlot h hh j u) cs)
      = ∑ cs : Fin E.numCols × Fin D_c,
          ((∑ e ∈ Finset.univ.filter (fun e : Fin (E.nInt h hh j) =>
              ((E.edgeEnd h hh j e).1 = u ∧ (E.myColCD h, E.treeSlot h hh j (E.edgeEnd h hh j e).2) =
                (⟨cs.1.1, lt_of_lt_of_le cs.1.2 E.hnc⟩, cs.2)) ∨
              ((E.edgeEnd h hh j e).2 = u ∧ (E.myColCD h, E.treeSlot h hh j (E.edgeEnd h hh j e).1) =
                (⟨cs.1.1, lt_of_lt_of_le cs.1.2 E.hnc⟩, cs.2))), E.edgeW h hh j e) +
           (∑ i ∈ Finset.univ.filter (fun i : Fin (E.actLeaf h).card =>
              E.leafIdx h hh j i = u ∧ E.leafExtCD h j i =
                (⟨cs.1.1, lt_of_lt_of_le cs.1.2 E.hnc⟩, cs.2)), max (E.leafW h j i) E.w_min)) := by
        refine Finset.sum_congr rfl fun cs _ => ?_
        rw [E.nbrBW_at_tree_eq h hh j u cs]; rfl
    _ = (∑ cs : Fin E.numCols × Fin D_c,
          ∑ e ∈ Finset.univ.filter (fun e : Fin (E.nInt h hh j) =>
              ((E.edgeEnd h hh j e).1 = u ∧ (E.myColCD h, E.treeSlot h hh j (E.edgeEnd h hh j e).2) =
                (⟨cs.1.1, lt_of_lt_of_le cs.1.2 E.hnc⟩, cs.2)) ∨
              ((E.edgeEnd h hh j e).2 = u ∧ (E.myColCD h, E.treeSlot h hh j (E.edgeEnd h hh j e).1) =
                (⟨cs.1.1, lt_of_lt_of_le cs.1.2 E.hnc⟩, cs.2))), E.edgeW h hh j e) +
        (∑ cs : Fin E.numCols × Fin D_c,
          ∑ i ∈ Finset.univ.filter (fun i : Fin (E.actLeaf h).card =>
              E.leafIdx h hh j i = u ∧ E.leafExtCD h j i =
                (⟨cs.1.1, lt_of_lt_of_le cs.1.2 E.hnc⟩, cs.2)), max (E.leafW h j i) E.w_min) :=
        Finset.sum_add_distrib
    _ = (∑ e ∈ Finset.univ.filter (fun e : Fin (E.nInt h hh j) =>
          (E.edgeEnd h hh j e).1 = u ∨ (E.edgeEnd h hh j e).2 = u), E.edgeW h hh j e) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin (E.actLeaf h).card => E.leafIdx h hh j i = u),
          max (E.leafW h j i) E.w_min) := by
        congr 1
        · simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ => ?_
          by_cases he : (E.edgeEnd h hh j e).1 = u ∨ (E.edgeEnd h hh j e).2 = u
          · rw [if_pos he]
            let other := if (E.edgeEnd h hh j e).1 = u then (E.edgeEnd h hh j e).2 else (E.edgeEnd h hh j e).1
            rw [Finset.sum_eq_single (E.col h, E.treeSlot h hh j other)]
            · rcases he with h1 | h2
              · have hO : other = (E.edgeEnd h hh j e).2 := by simp [other, h1]
                rw [hO, if_pos (Or.inl ⟨h1, rfl⟩)]
              · have hne1 : (E.edgeEnd h hh j e).1 ≠ u := fun h1 => hNoLoop e (h1.trans h2.symm)
                have hO : other = (E.edgeEnd h hh j e).1 := by simp [other, hne1]
                rw [hO, if_pos (Or.inr ⟨h2, rfl⟩)]
            · intro cs _ hne
              rw [if_neg]
              rintro (⟨h1, hcs⟩ | ⟨h2, hcs⟩)
              · have hO : other = (E.edgeEnd h hh j e).2 := by simp [other, h1]
                apply hne; rw [hO]; exact p9_eq_of_CD_eq E.hnc hcs.symm
              · have hne1 : (E.edgeEnd h hh j e).1 ≠ u := fun h1 => hNoLoop e (h1.trans h2.symm)
                have hO : other = (E.edgeEnd h hh j e).1 := by simp [other, hne1]
                apply hne; rw [hO]; exact p9_eq_of_CD_eq E.hnc hcs.symm
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          · rw [if_neg he]
            exact Finset.sum_eq_zero fun cs _ => by
              rw [if_neg]; rintro (⟨h1, _⟩ | ⟨h2, _⟩)
              · exact he (Or.inl h1)
              · exact he (Or.inr h2)
        · simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : E.leafIdx h hh j i = u
          · rw [if_pos hi, Finset.sum_eq_single (E.leafExt h j i)]
            · rw [if_pos ⟨hi, rfl⟩]
            · intro cs _ hne
              rw [if_neg]; rintro ⟨_, hcs⟩
              exact hne (p9_eq_of_CD_eq E.hnc hcs.symm)
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          · rw [if_neg hi]
            exact Finset.sum_eq_zero fun cs _ => by rw [if_neg]; rintro ⟨h1, _⟩; exact hi h1

private lemma treeNbrBW_support_card_le (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (h : Fin E.numHost) (hh : E.hubPres h = true) (j : Fin M_ch)
    (u : Fin (E.nNodes h hh j)) :
    (Finset.univ.filter fun cs : Fin E.numCols × Fin D_c =>
      0 < E.nbrBW h (E.treeSlot h hh j u) cs).card ≤ 3 := by
  let incE := Finset.univ.filter fun e : Fin (E.nInt h hh j) =>
    (E.edgeEnd h hh j e).1 = u ∨ (E.edgeEnd h hh j e).2 = u
  let incL := Finset.univ.filter fun i : Fin (E.actLeaf h).card => E.leafIdx h hh j i = u
  let imgE := incE.image fun e =>
    (E.col h, E.treeSlot h hh j (if (E.edgeEnd h hh j e).1 = u then (E.edgeEnd h hh j e).2 else (E.edgeEnd h hh j e).1))
  let imgL := incL.image (E.leafExt h j)
  have hSub : (Finset.univ.filter fun cs : Fin E.numCols × Fin D_c =>
      0 < E.nbrBW h (E.treeSlot h hh j u) cs) ⊆ imgE ∪ imgL := by
    intro cs hcs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcs
    rw [E.nbrBW_at_tree_eq h hh j u] at hcs
    dsimp only [p9_treeNbrBW_CD] at hcs
    have hNoLoop := (p9_tree (E.actLeaf h).card (E.actLeaf_card_pos h hh) (E.leafW h j) E.w_min E.hwm).hNoLoop
    by_cases h1 : 0 < ∑ e ∈ Finset.univ.filter (fun e : Fin (E.nInt h hh j) =>
        ((E.edgeEnd h hh j e).1 = u ∧ (E.myColCD h, E.treeSlot h hh j (E.edgeEnd h hh j e).2) =
          (⟨cs.1.1, lt_of_lt_of_le cs.1.2 E.hnc⟩, cs.2)) ∨
        ((E.edgeEnd h hh j e).2 = u ∧ (E.myColCD h, E.treeSlot h hh j (E.edgeEnd h hh j e).1) =
          (⟨cs.1.1, lt_of_lt_of_le cs.1.2 E.hnc⟩, cs.2))), E.edgeW h hh j e
    · obtain ⟨e, heMem, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.pos_iff_ne_zero.mp h1)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at heMem
      refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, ?_, ?_⟩)
      · simp only [incE, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases heMem with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact Or.inl h1
        · exact Or.inr h2
      · rcases heMem with ⟨h1, hcs⟩ | ⟨h2, hcs⟩
        · simp only [h1, ↓reduceIte]; exact p9_eq_of_CD_eq E.hnc hcs
        · have hne : (E.edgeEnd h hh j e).1 ≠ u := fun h1 => hNoLoop e (h1.trans h2.symm)
          simp only [hne, ↓reduceIte]; exact p9_eq_of_CD_eq E.hnc hcs
    · have h2 : 0 < ∑ i ∈ Finset.univ.filter (fun i : Fin (E.actLeaf h).card =>
          E.leafIdx h hh j i = u ∧ E.leafExtCD h j i =
            (⟨cs.1.1, lt_of_lt_of_le cs.1.2 E.hnc⟩, cs.2)), max (E.leafW h j i) E.w_min := by
        have h1z : (∑ e ∈ Finset.univ.filter (fun e : Fin (E.nInt h hh j) =>
          ((E.edgeEnd h hh j e).1 = u ∧ (E.myColCD h, E.treeSlot h hh j (E.edgeEnd h hh j e).2) =
            (⟨cs.1.1, lt_of_lt_of_le cs.1.2 E.hnc⟩, cs.2)) ∨
          ((E.edgeEnd h hh j e).2 = u ∧ (E.myColCD h, E.treeSlot h hh j (E.edgeEnd h hh j e).1) =
            (⟨cs.1.1, lt_of_lt_of_le cs.1.2 E.hnc⟩, cs.2))), E.edgeW h hh j e) = 0 := Nat.eq_zero_of_not_pos h1
        rw [h1z, zero_add] at hcs; exact hcs
      obtain ⟨i, hiMem, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.pos_iff_ne_zero.mp h2)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hiMem
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, ?_, ?_⟩)
      · simp only [incL, Finset.mem_filter, Finset.mem_univ, true_and]; exact hiMem.1
      · exact p9_eq_of_CD_eq E.hnc hiMem.2
  calc (Finset.univ.filter fun cs : Fin E.numCols × Fin D_c =>
        0 < E.nbrBW h (E.treeSlot h hh j u) cs).card
      ≤ (imgE ∪ imgL).card := Finset.card_le_card hSub
    _ ≤ imgE.card + imgL.card := Finset.card_union_le _ _
    _ ≤ incE.card + incL.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ ≤ 3 := (p9_tree (E.actLeaf h).card (E.actLeaf_card_pos h hh) (E.leafW h j) E.w_min E.hwm).hDeg u

private lemma pass_ends_props (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (h : Fin E.numHost) (j : Fin M_ch) (p : Fin K_rel) (hp : E.passPres h p = true) :
    let e0 := E.passEnd h p 0
    let e1 := E.passEnd h p 1
    let cs0 : Fin E.numCols × Fin D_c := (e0.1, p9_relSlot hDc j e0.2.1 e0.2.2)
    let cs1 : Fin E.numCols × Fin D_c := (e1.1, p9_relSlot hDc j e1.2.1 e1.2.2)
    cs0 ≠ cs1 ∧ cs0 ≠ (E.col h, E.passSlot j p) ∧ cs1 ≠ (E.col h, E.passSlot j p) ∧
    (∀ cs, E.nbrBW h (E.passSlot j p) cs =
      (if cs = cs0 then E.w_min else 0) + (if cs = cs1 then E.w_min else 0)) ∧
    (∑ cs : Fin E.numCols × Fin D_c, E.nbrBW h (E.passSlot j p) cs) = 2 * E.w_min ∧
    (Finset.univ.filter fun cs : Fin E.numCols × Fin D_c =>
      0 < E.nbrBW h (E.passSlot j p) cs).card = 2 := by
  intro e0 e1 cs0 cs1
  rcases E.hPassCov h p hp with ⟨ρ, t, ht0, htL, hnt⟩
  have hsp := E.hRelPassSpec ρ t ht0 htL
  let np := E.relNode ρ ⟨t.1 - 1, Nat.lt_succ_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) htL)⟩
  let nn := E.relNode ρ ⟨t.1 + 1, Nat.succ_lt_succ htL⟩
  have hnt1 : (E.relNode ρ t).1 = h := congrArg Prod.fst hnt
  have hnt2 : (E.relNode ρ t).2.2 = p := congrArg (fun x => x.2.2) hnt
  have he0 : e0 = (E.col np.1, np.2.1, np.2.2) := by
    have := hsp.2.1; rw [hnt1, hnt2] at this; exact this
  have he1 : e1 = (E.col nn.1, nn.2.1, nn.2.2) := by
    have := hsp.2.2; rw [hnt1, hnt2] at this; exact this
  have hadj0 : E.adj np.1 h = true := by
    have ha := E.hRelAdj ρ ⟨t.1 - 1, by omega⟩
    have hEq : (⟨t.1 - 1 + 1, Nat.succ_lt_succ (by omega : t.1 - 1 < E.relLen ρ)⟩ : Fin (E.relLen ρ + 1)) = t :=
      Fin.ext (by dsimp only; omega)
    rw [hEq, hnt1] at ha; exact ha
  have hadj1 : E.adj h nn.1 = true := by
    have ha := E.hRelAdj ρ ⟨t.1, htL⟩
    have hEq : (⟨t.1, Nat.lt_succ_of_lt htL⟩ : Fin (E.relLen ρ + 1)) = t := Fin.ext rfl
    rw [hEq, hnt1] at ha; exact ha
  have hne01 : cs0 ≠ cs1 := by
    intro heq
    have hcolEq : E.col np.1 = E.col nn.1 := by
      have := congrArg Prod.fst heq; dsimp only [cs0, cs1] at this; rw [he0, he1] at this; exact this
    have hslotEq : p9_relSlot hDc j np.2.1 np.2.2 = p9_relSlot hDc j nn.2.1 nn.2.2 := by
      have := congrArg Prod.snd heq; dsimp only [cs0, cs1] at this; rw [he0, he1] at this; exact this
    have hhostEq : np.1 = nn.1 := E.unique_nbr (Or.inr (E.hadj_sym _ _ ▸ hadj0)) (Or.inr hadj1) hcolEq
    have hrestEq := E.relSlot_inj j hslotEq
    have hnodeEq : np = nn := Prod.ext hhostEq (Prod.ext hrestEq.1 hrestEq.2)
    have htEq := (E.hRelInj ρ _ ρ _ hnodeEq).2
    dsimp only at htEq; omega
  have hne0s : cs0 ≠ (E.col h, E.passSlot j p) := by
    intro heq
    have hcolEq : E.col np.1 = E.col h := by
      have := congrArg Prod.fst heq; dsimp only [cs0] at this; rw [he0] at this; exact this
    exact E.col_ne_of_adj hadj0 hcolEq
  have hne1s : cs1 ≠ (E.col h, E.passSlot j p) := by
    intro heq
    have hcolEq : E.col nn.1 = E.col h := by
      have := congrArg Prod.fst heq; dsimp only [cs1] at this; rw [he1] at this; exact this
    exact E.col_ne_of_adj hadj1 hcolEq.symm
  have hbw : ∀ cs, E.nbrBW h (E.passSlot j p) cs =
      (if cs = cs0 then E.w_min else 0) + (if cs = cs1 then E.w_min else 0) := by
    intro cs
    dsimp only [nbrBW]; rw [E.cellSlot_at_pass h j p hp]; dsimp only
    by_cases hs : cs = (E.col h, E.passSlot j p)
    · rw [if_pos hs, hs, if_neg hne0s.symm, if_neg hne1s.symm]
    · rw [if_neg hs]
  refine ⟨hne01, hne0s, hne1s, hbw, ?_, ?_⟩
  · simp_rw [hbw]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    omega
  · have hfilt : (Finset.univ.filter fun cs : Fin E.numCols × Fin D_c =>
        0 < E.nbrBW h (E.passSlot j p) cs) = {cs0, cs1} := by
      ext cs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, hbw]
      have hwm := E.hwm
      by_cases h0 : cs = cs0 <;> by_cases h1 : cs = cs1 <;> simp [h0, h1] <;> omega
    rw [hfilt, Finset.card_pair hne01]

private lemma relStep_sym (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (ρ : Fin E.nRelays) (j : Fin M_ch) (t : Fin (E.relLen ρ)) :
    let u := E.relNode ρ ⟨t.1, Nat.lt_succ_of_lt t.2⟩
    let v := E.relNode ρ ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩
    let su := p9_relSlot hDc j u.2.1 u.2.2
    let sv := p9_relSlot hDc j v.2.1 v.2.2
    E.adj u.1 v.1 = true ∧ E.occ u.1 su = true ∧ E.occ v.1 sv = true ∧
    E.nbrBW u.1 su (E.col v.1, sv) = E.w_min ∧ E.nbrBW v.1 sv (E.col u.1, su) = E.w_min := by
  intro u v su sv
  have hadj : E.adj u.1 v.1 = true := E.hRelAdj ρ t
  have hwm : max (E.relW ρ j) E.w_min = E.w_min := Nat.max_eq_right (E.hRelW ρ j)
  -- Show `(u.1, su)` is occupied with `nbrBW _ (col v.1, sv) = w_min`
  have huSpec : E.occ u.1 su = true ∧ E.nbrBW u.1 su (E.col v.1, sv) = E.w_min := by
    by_cases ht0 : t.1 = 0
    · have htEq : (⟨t.1, Nat.lt_succ_of_lt t.2⟩ : Fin (E.relLen ρ + 1)) = ⟨0, Nat.succ_pos _⟩ := Fin.ext ht0
      have ht1Eq : (⟨t.1 + 1, Nat.succ_lt_succ t.2⟩ : Fin (E.relLen ρ + 1)) =
          ⟨1, Nat.lt_succ_of_le (E.hRelPos ρ)⟩ := Fin.ext (by dsimp only; omega)
      have hsp := E.hRelEndSpec ρ
      have hfalse : u.2.1 = false := by dsimp only [u]; rw [htEq]; exact (E.hRelEndFalse ρ).1
      have hq : E.hubRelPres u.1 u.2.2 = true := by dsimp only [u]; rw [htEq]; exact hsp.1
      have hh : E.hubPres u.1 = true := E.hRelHub u.1 u.2.2 hq
      have hiMem := E.mem_actLeaf_hubRel u.1 u.2.2 hq
      let idx := E.leafIdxOf u.1 ⟨K_anc + K_seam + u.2.2.1, by have := u.2.2.2; omega⟩ hiMem
      have hsu : su = E.treeSlot u.1 hh j (E.leafIdx u.1 hh j idx) := by
        apply Fin.ext
        rw [E.treeSlot_leafIdxOf]
        simp only [su, p9_relSlot, hfalse, Bool.false_eq_true, ↓reduceIte]; omega
      have hExt : E.leafExt u.1 j idx = (E.col v.1, sv) := by
        rw [E.leafExt_hubRel u.1 j u.2.2 hq]
        have hc : E.hubRelNbrCol u.1 u.2.2 = E.col v.1 := by dsimp only [u, v]; rw [htEq, ht1Eq]; exact hsp.2.1
        have hp : E.hubRelNbrIsPass u.1 u.2.2 = v.2.1 := by dsimp only [u, v]; rw [htEq, ht1Eq]; exact hsp.2.2.1
        have hi : E.hubRelNbrIdx u.1 u.2.2 = v.2.2 := by dsimp only [u, v]; rw [htEq, ht1Eq]; exact hsp.2.2.2.1
        rw [hc, hp, hi]
      have hW : E.leafW u.1 j idx = E.relW ρ j := by
        rw [E.leafW_hubRel u.1 j u.2.2 hq]; dsimp only [u]; rw [htEq]; exact hsp.2.2.2.2.1 j
      refine ⟨?_, ?_⟩
      · rw [hsu]; dsimp only [occ]; rw [E.cellSlot_at_tree]; rfl
      · rw [hsu, ← hExt, E.treeNbrBW_at_leaf, hW, hwm]
    · have htPos : 0 < t.1 := by omega
      have htL : t.1 < E.relLen ρ := t.2
      have hsp := E.hRelPassSpec ρ ⟨t.1, Nat.lt_succ_of_lt htL⟩ htPos htL
      have htrue : u.2.1 = true := E.hRelMidTrue ρ ⟨t.1, Nat.lt_succ_of_lt htL⟩ htPos htL
      have hp : E.passPres u.1 u.2.2 = true := hsp.1
      have hsu : su = E.passSlot j u.2.2 := by simp only [su, passSlot, htrue]
      have hpp := E.pass_ends_props u.1 j u.2.2 hp
      have he1 : E.passEnd u.1 u.2.2 1 = (E.col v.1, v.2.1, v.2.2) := hsp.2.2
      have hcs1 : (E.col v.1, sv) = ((E.passEnd u.1 u.2.2 1).1,
          p9_relSlot hDc j (E.passEnd u.1 u.2.2 1).2.1 (E.passEnd u.1 u.2.2 1).2.2) := by
        rw [he1]
      refine ⟨?_, ?_⟩
      · rw [hsu]; dsimp only [occ]; rw [E.cellSlot_at_pass u.1 j u.2.2 hp]; rfl
      · rw [hsu, hpp.2.2.2.1, hcs1, if_pos rfl, if_neg hpp.1.symm, zero_add]
  -- Symmetrically for `(v.1, sv)`
  have hvSpec : E.occ v.1 sv = true ∧ E.nbrBW v.1 sv (E.col u.1, su) = E.w_min := by
    by_cases htEnd : t.1 + 1 = E.relLen ρ
    · have htLEq : (⟨t.1 + 1, Nat.succ_lt_succ t.2⟩ : Fin (E.relLen ρ + 1)) =
          ⟨E.relLen ρ, Nat.lt_succ_self _⟩ := Fin.ext htEnd
      have htLmEq : (⟨t.1, Nat.lt_succ_of_lt t.2⟩ : Fin (E.relLen ρ + 1)) =
          ⟨E.relLen ρ - 1, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩ := Fin.ext (by dsimp only; omega)
      have hsp := E.hRelEndSpec ρ
      have hfalse : v.2.1 = false := by dsimp only [v]; rw [htLEq]; exact (E.hRelEndFalse ρ).2
      have hq : E.hubRelPres v.1 v.2.2 = true := by dsimp only [v]; rw [htLEq]; exact hsp.2.2.2.2.2.1
      have hh : E.hubPres v.1 = true := E.hRelHub v.1 v.2.2 hq
      have hiMem := E.mem_actLeaf_hubRel v.1 v.2.2 hq
      let idx := E.leafIdxOf v.1 ⟨K_anc + K_seam + v.2.2.1, by have := v.2.2.2; omega⟩ hiMem
      have hsv : sv = E.treeSlot v.1 hh j (E.leafIdx v.1 hh j idx) := by
        apply Fin.ext
        rw [E.treeSlot_leafIdxOf]
        simp only [sv, p9_relSlot, hfalse, Bool.false_eq_true, ↓reduceIte]; omega
      have hExt : E.leafExt v.1 j idx = (E.col u.1, su) := by
        rw [E.leafExt_hubRel v.1 j v.2.2 hq]
        have hc : E.hubRelNbrCol v.1 v.2.2 = E.col u.1 := by dsimp only [u, v]; rw [htLEq, htLmEq]; exact hsp.2.2.2.2.2.2.1
        have hp : E.hubRelNbrIsPass v.1 v.2.2 = u.2.1 := by dsimp only [u, v]; rw [htLEq, htLmEq]; exact hsp.2.2.2.2.2.2.2.1
        have hi : E.hubRelNbrIdx v.1 v.2.2 = u.2.2 := by dsimp only [u, v]; rw [htLEq, htLmEq]; exact hsp.2.2.2.2.2.2.2.2.1
        rw [hc, hp, hi]
      have hW : E.leafW v.1 j idx = E.relW ρ j := by
        rw [E.leafW_hubRel v.1 j v.2.2 hq]; dsimp only [v]; rw [htLEq]; exact hsp.2.2.2.2.2.2.2.2.2 j
      refine ⟨?_, ?_⟩
      · rw [hsv]; dsimp only [occ]; rw [E.cellSlot_at_tree]; rfl
      · rw [hsv, ← hExt, E.treeNbrBW_at_leaf, hW, hwm]
    · have htPos : 0 < t.1 + 1 := Nat.succ_pos _
      have htL : t.1 + 1 < E.relLen ρ := by have := t.2; omega
      have hsp := E.hRelPassSpec ρ ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩ htPos htL
      have htrue : v.2.1 = true := E.hRelMidTrue ρ ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩ htPos htL
      have hp : E.passPres v.1 v.2.2 = true := hsp.1
      have hsv : sv = E.passSlot j v.2.2 := by simp only [sv, passSlot, htrue]
      have hpp := E.pass_ends_props v.1 j v.2.2 hp
      have he0 : E.passEnd v.1 v.2.2 0 = (E.col u.1, u.2.1, u.2.2) := by
        have hEq : (⟨t.1 + 1 - 1, Nat.lt_succ_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) htL)⟩ :
            Fin (E.relLen ρ + 1)) = ⟨t.1, Nat.lt_succ_of_lt t.2⟩ := Fin.ext (by dsimp only; omega)
        have h0 := hsp.2.1; rw [hEq] at h0; exact h0
      have hcs0 : (E.col u.1, su) = ((E.passEnd v.1 v.2.2 0).1,
          p9_relSlot hDc j (E.passEnd v.1 v.2.2 0).2.1 (E.passEnd v.1 v.2.2 0).2.2) := by
        rw [he0]
      refine ⟨?_, ?_⟩
      · rw [hsv]; dsimp only [occ]; rw [E.cellSlot_at_pass v.1 j v.2.2 hp]; rfl
      · rw [hsv, hpp.2.2.2.1, hcs0, if_pos rfl, if_neg hpp.1, add_zero]
  exact ⟨hadj, huSpec.1, hvSpec.1, huSpec.2, hvSpec.2⟩

private lemma nbrBW_sym (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (h : Fin E.numHost) (s : Fin D_c) (c' : Fin E.numCols) (s' : Fin D_c)
    (hocc : E.occ h s = true) (hpos : 0 < E.nbrBW h s (c', s')) :
    ∃ h' : Fin E.numHost, (h' = h ∨ E.adj h h' = true) ∧ E.col h' = c' ∧
      E.occ h' s' = true ∧ E.nbrBW h' s' (E.col h, s) = E.nbrBW h s (c', s') := by
  rcases E.occ_cases h s hocc with ⟨a, rfl, ha⟩ | ⟨hh, j, u, rfl⟩ | ⟨j, p, rfl, hp⟩
  · -- Case 1: Frozen anchor `(h, a)`
    dsimp only [nbrBW] at hpos ⊢
    rw [E.cellSlot_at_anc h a ha] at hpos ⊢; dsimp only at hpos ⊢
    split_ifs at hpos with hcs
    · rw [dif_pos hcs]
      rcases hcs with ⟨hcEq, hExJ⟩
      let j := Classical.choose hExJ
      have hs'Eq : s'.1 = p9_chunkBase K_anc (K_anc + K_seam + K_rel) K_rel j + a.1 := Classical.choose_spec hExJ
      have hh : E.hubPres h = true := E.hAncHub h a ha
      have hiMem := E.mem_actLeaf_anc h a ha
      let idx := E.leafIdxOf h ⟨a.1, by have := a.2; omega⟩ hiMem
      have hs'Tree : s' = E.treeSlot h hh j (E.leafIdx h hh j idx) := by
        apply Fin.ext; rw [E.treeSlot_leafIdxOf]; exact hs'Eq
      have hExt : E.leafExt h j idx = (E.col h, E.ancSlot a) := E.leafExt_anc h j a ha
      have hW : E.leafW h j idx = E.ancChunkW h a j := E.leafW_anc h j a ha
      refine ⟨h, Or.inl rfl, hcEq.symm, ?_, ?_⟩
      · rw [hs'Tree]; dsimp only [occ]; rw [E.cellSlot_at_tree]; rfl
      · have hLeaf := E.treeNbrBW_at_leaf h hh j idx
        rw [hExt, hW] at hLeaf
        change E.nbrBW h s' (E.col h, E.ancSlot a) = _
        conv_lhs => rw [hs'Tree]
        exact hLeaf
    · omega
  · -- Case 2: Gather-tree node `(h, j, u)`
    rcases E.treeNbrBW_pos_cases h hh j u (c', s') hpos with
      ⟨v, _, hcsEq, _⟩ | ⟨idx, huEq, hcsEq, hbwEq⟩
    · have hcEq : c' = E.col h := congrArg Prod.fst hcsEq
      have hs'Eq : s' = E.treeSlot h hh j v := congrArg Prod.snd hcsEq
      subst hcEq hs'Eq
      refine ⟨h, Or.inl rfl, rfl, ?_, ?_⟩
      · dsimp only [occ]; rw [E.cellSlot_at_tree]; rfl
      · rw [E.treeNbrBW_at_node h hh j v u, E.treeNbrBW_at_node h hh j u v]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    · subst huEq
      set i := ((E.actLeaf h).orderIsoOfFin rfl idx).1
      have hiMem : i ∈ E.actLeaf h := ((E.actLeaf h).orderIsoOfFin rfl idx).2
      have hIdxEq : idx = E.leafIdxOf h i hiMem := by
        dsimp only [leafIdxOf, i]
        exact (((E.actLeaf h).orderIsoOfFin rfl).symm_apply_apply idx).symm
      have hiSpec := hiMem
      simp only [p9_cellActLeafSet, Finset.mem_filter, Finset.mem_univ, true_and] at hiSpec
      by_cases h1 : i.1 < K_anc
      · -- Anchor leaf `a`
        rw [dif_pos h1] at hiSpec
        let a : Fin K_anc := ⟨i.1, h1⟩
        have hExt : E.leafExt h j idx = (E.col h, E.ancSlot a) := by
          dsimp only [leafExt, p9_cellLeafExtCS]; rw [dif_pos h1]
        have hW : E.leafW h j idx = E.ancChunkW h a j := by
          dsimp only [leafW, p9_cellLeafW]; rw [dif_pos h1]
        have hcEq : c' = E.col h := congrArg Prod.fst (hcsEq.trans hExt)
        have hs'Eq : s' = E.ancSlot a := congrArg Prod.snd (hcsEq.trans hExt)
        subst hcEq hs'Eq
        have hSlotEq : (E.treeSlot h hh j (E.leafIdx h hh j idx)).1 =
            p9_chunkBase K_anc (K_anc + K_seam + K_rel) K_rel j + a.1 := by
          rw [hIdxEq, E.treeSlot_leafIdxOf]
        refine ⟨h, Or.inl rfl, rfl, ?_, ?_⟩
        · dsimp only [occ]; rw [E.cellSlot_at_anc h a hiSpec]; rfl
        · dsimp only [nbrBW]; rw [E.cellSlot_at_anc h a hiSpec]; dsimp only
          have hcond : E.col h = E.col h ∧ ∃ j' : Fin M_ch,
              (E.treeSlot h hh j (E.leafIdx h hh j idx)).1 =
                p9_chunkBase K_anc (K_anc + K_seam + K_rel) K_rel j' + a.1 := ⟨rfl, ⟨j, hSlotEq⟩⟩
          rw [dif_pos hcond]
          have hjChoose : Classical.choose hcond.2 = j := by
            have hsp := Classical.choose_spec hcond.2
            have hcb : p9_chunkBase K_anc (K_anc + K_seam + K_rel) K_rel (Classical.choose hcond.2) =
                p9_chunkBase K_anc (K_anc + K_seam + K_rel) K_rel j := by omega
            exact p9_chunkBase_injective E.blk_pos hcb
          rw [hjChoose, ← hW, ← hbwEq]
      · rw [dif_neg h1] at hiSpec
        by_cases h2 : i.1 < K_anc + K_seam
        · -- Seam leaf `r`
          rw [dif_pos h2] at hiSpec
          let r : Fin K_seam := ⟨i.1 - K_anc, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) h2⟩
          have hExt : E.leafExt h j idx = (E.seamNbrCol h r, E.seamSlot j (E.seamNbrIdx h r)) := by
            dsimp only [leafExt, p9_cellLeafExtCS]; rw [dif_neg h1, dif_pos h2]
          have hW : E.leafW h j idx = E.seamChunkW h r j := by
            dsimp only [leafW, p9_cellLeafW]; rw [dif_neg h1, dif_pos h2]
          have hSlotSelf : E.treeSlot h hh j (E.leafIdx h hh j idx) = E.seamSlot j r := by
            apply Fin.ext; rw [hIdxEq, E.treeSlot_leafIdxOf]
            dsimp only [seamSlot, r]; omega
          rcases E.hSeamCov h r hiSpec with ⟨e, he | he⟩
          · have hsp := E.hSeamSpec e
            let h' := (E.seamEnd e).2.1
            let r' := (E.seamEnd e).2.2
            have h1Eq : (E.seamEnd e).1 = (h, r) := he
            rw [h1Eq] at hsp
            have hExt' : (c', s') = (E.col h', E.seamSlot j r') := by
              rw [hcsEq, hExt, hsp.2.2.2.1, hsp.2.2.2.2.1]
            have hcEq : c' = E.col h' := congrArg Prod.fst hExt'
            have hs'Eq : s' = E.seamSlot j r' := congrArg Prod.snd hExt'
            subst hcEq hs'Eq
            have hh' : E.hubPres h' = true := E.hSeamHub h' r' hsp.2.2.1
            have hi'Mem := E.mem_actLeaf_seam h' r' hsp.2.2.1
            let idx' := E.leafIdxOf h' ⟨K_anc + r'.1, by have := r'.2; omega⟩ hi'Mem
            have hSlot' : E.seamSlot j r' = E.treeSlot h' hh' j (E.leafIdx h' hh' j idx') := by
              apply Fin.ext; rw [E.treeSlot_leafIdxOf]; dsimp only [seamSlot]; omega
            have hExtBack : E.leafExt h' j idx' = (E.col h, E.seamSlot j r) := by
              rw [E.leafExt_seam h' j r' hsp.2.2.1, hsp.2.2.2.2.2.1, hsp.2.2.2.2.2.2.1]
            have hW' : E.leafW h' j idx' = E.seamW e j := by
              rw [E.leafW_seam h' j r' hsp.2.2.1]; exact (hsp.2.2.2.2.2.2.2 j).2
            refine ⟨h', Or.inr hsp.1, rfl, ?_, ?_⟩
            · rw [hSlot']; dsimp only [occ]; rw [E.cellSlot_at_tree]; rfl
            · rw [hbwEq, hW, (hsp.2.2.2.2.2.2.2 j).1, hSlot', hSlotSelf, ← hExtBack, E.treeNbrBW_at_leaf, hW']
          · have hsp := E.hSeamSpec e
            let h' := (E.seamEnd e).1.1
            let r' := (E.seamEnd e).1.2
            have h2Eq : (E.seamEnd e).2 = (h, r) := he
            rw [h2Eq] at hsp
            have hExt' : (c', s') = (E.col h', E.seamSlot j r') := by
              rw [hcsEq, hExt, hsp.2.2.2.2.2.1, hsp.2.2.2.2.2.2.1]
            have hcEq : c' = E.col h' := congrArg Prod.fst hExt'
            have hs'Eq : s' = E.seamSlot j r' := congrArg Prod.snd hExt'
            subst hcEq hs'Eq
            have hh' : E.hubPres h' = true := E.hSeamHub h' r' hsp.2.1
            have hi'Mem := E.mem_actLeaf_seam h' r' hsp.2.1
            let idx' := E.leafIdxOf h' ⟨K_anc + r'.1, by have := r'.2; omega⟩ hi'Mem
            have hSlot' : E.seamSlot j r' = E.treeSlot h' hh' j (E.leafIdx h' hh' j idx') := by
              apply Fin.ext; rw [E.treeSlot_leafIdxOf]; dsimp only [seamSlot]; omega
            have hExtBack : E.leafExt h' j idx' = (E.col h, E.seamSlot j r) := by
              rw [E.leafExt_seam h' j r' hsp.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1]
            have hW' : E.leafW h' j idx' = E.seamW e j := by
              rw [E.leafW_seam h' j r' hsp.2.1]; exact (hsp.2.2.2.2.2.2.2 j).1
            refine ⟨h', Or.inr (E.hadj_sym _ _ ▸ hsp.1), rfl, ?_, ?_⟩
            · rw [hSlot']; dsimp only [occ]; rw [E.cellSlot_at_tree]; rfl
            · rw [hbwEq, hW, (hsp.2.2.2.2.2.2.2 j).2, hSlot', hSlotSelf, ← hExtBack, E.treeNbrBW_at_leaf, hW']
        · -- Hub-relay leaf `q`
          rw [dif_neg h2] at hiSpec
          let q : Fin K_rel := ⟨i.1 - (K_anc + K_seam), Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h2) i.2⟩
          have hExt : E.leafExt h j idx =
              (E.hubRelNbrCol h q, p9_relSlot hDc j (E.hubRelNbrIsPass h q) (E.hubRelNbrIdx h q)) := by
            dsimp only [leafExt, p9_cellLeafExtCS]; rw [dif_neg h1, dif_neg h2]
          have hSlotSelf : E.treeSlot h hh j (E.leafIdx h hh j idx) = E.hubRelSlot j q := by
            apply Fin.ext; rw [hIdxEq, E.treeSlot_leafIdxOf]
            simp only [hubRelSlot, p9_relSlot, Bool.false_eq_true, ↓reduceIte, q]; omega
          rcases E.hHubRelCov h q hiSpec with ⟨ρ, hρ | hρ⟩
          · have hst := E.relStep_sym ρ j ⟨0, E.hRelPos ρ⟩
            have hsp := E.hRelEndSpec ρ
            have hu1 : (E.relNode ρ ⟨0, Nat.succ_pos _⟩).1 = h := congrArg Prod.fst hρ
            have hu2 : (E.relNode ρ ⟨0, Nat.succ_pos _⟩).2.1 = false := congrArg (fun x => x.2.1) hρ
            have hu3 : (E.relNode ρ ⟨0, Nat.succ_pos _⟩).2.2 = q := congrArg (fun x => x.2.2) hρ
            let v := E.relNode ρ ⟨1, Nat.lt_succ_of_le (E.hRelPos ρ)⟩
            have hExt' : (c', s') = (E.col v.1, p9_relSlot hDc j v.2.1 v.2.2) := by
              rw [hcsEq, hExt]
              have hc := hsp.2.1; have hp := hsp.2.2.1; have hi := hsp.2.2.2.1
              rw [hu1, hu3] at hc hp hi; rw [hc, hp, hi]
            have hcEq : c' = E.col v.1 := congrArg Prod.fst hExt'
            have hs'Eq : s' = p9_relSlot hDc j v.2.1 v.2.2 := congrArg Prod.snd hExt'
            subst hcEq hs'Eq
            have hadj : E.adj h v.1 = true := by rw [← hu1]; exact hst.1
            have hoccV : E.occ v.1 (p9_relSlot hDc j v.2.1 v.2.2) = true := hst.2.2.1
            have hbwU : E.nbrBW h (E.hubRelSlot j q) (E.col v.1, p9_relSlot hDc j v.2.1 v.2.2) = E.w_min := by
              have := hst.2.2.2.1; rw [hu1, hu2, hu3] at this; exact this
            have hbwV : E.nbrBW v.1 (p9_relSlot hDc j v.2.1 v.2.2) (E.col h, E.hubRelSlot j q) = E.w_min := by
              have := hst.2.2.2.2; rw [hu1, hu2, hu3] at this; exact this
            refine ⟨v.1, Or.inr hadj, rfl, hoccV, ?_⟩
            rw [hSlotSelf, hbwV, hbwU]
          · have hposL := E.hRelPos ρ
            have hst := E.relStep_sym ρ j ⟨E.relLen ρ - 1, by omega⟩
            have hsp := E.hRelEndSpec ρ
            have hLEq : (⟨E.relLen ρ - 1 + 1, Nat.succ_lt_succ (by omega : E.relLen ρ - 1 < E.relLen ρ)⟩ :
                Fin (E.relLen ρ + 1)) = ⟨E.relLen ρ, Nat.lt_succ_self _⟩ := Fin.ext (by dsimp only; omega)
            have hv1 : (E.relNode ρ ⟨E.relLen ρ, Nat.lt_succ_self _⟩).1 = h := congrArg Prod.fst hρ
            have hv2 : (E.relNode ρ ⟨E.relLen ρ, Nat.lt_succ_self _⟩).2.1 = false := congrArg (fun x => x.2.1) hρ
            have hv3 : (E.relNode ρ ⟨E.relLen ρ, Nat.lt_succ_self _⟩).2.2 = q := congrArg (fun x => x.2.2) hρ
            let u := E.relNode ρ ⟨E.relLen ρ - 1, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩
            have hExt' : (c', s') = (E.col u.1, p9_relSlot hDc j u.2.1 u.2.2) := by
              rw [hcsEq, hExt]
              have hc := hsp.2.2.2.2.2.2.1; have hp := hsp.2.2.2.2.2.2.2.1; have hi := hsp.2.2.2.2.2.2.2.2.1
              rw [hv1, hv3] at hc hp hi; rw [hc, hp, hi]
            have hcEq : c' = E.col u.1 := congrArg Prod.fst hExt'
            have hs'Eq : s' = p9_relSlot hDc j u.2.1 u.2.2 := congrArg Prod.snd hExt'
            subst hcEq hs'Eq
            have hadj : E.adj h u.1 = true := by
              have ha := hst.1; rw [hLEq, hv1] at ha; exact E.hadj_sym _ _ ▸ ha
            have hoccU : E.occ u.1 (p9_relSlot hDc j u.2.1 u.2.2) = true := hst.2.1
            have hbwU : E.nbrBW u.1 (p9_relSlot hDc j u.2.1 u.2.2) (E.col h, E.hubRelSlot j q) = E.w_min := by
              have := hst.2.2.2.1; rw [hLEq, hv1, hv2, hv3] at this; exact this
            have hbwV : E.nbrBW h (E.hubRelSlot j q) (E.col u.1, p9_relSlot hDc j u.2.1 u.2.2) = E.w_min := by
              have := hst.2.2.2.2; rw [hLEq, hv1, hv2, hv3] at this; exact this
            refine ⟨u.1, Or.inr hadj, rfl, hoccU, ?_⟩
            rw [hSlotSelf, hbwU, hbwV]
  · -- Case 3: Pass-through node `(h, j, p)`
    have hpp := E.pass_ends_props h j p hp
    rw [hpp.2.2.2.1] at hpos
    rcases E.hPassCov h p hp with ⟨ρ, t, ht0, htL, hnt⟩
    have hsp := E.hRelPassSpec ρ t ht0 htL
    have hnt1 : (E.relNode ρ t).1 = h := congrArg Prod.fst hnt
    have hnt2 : (E.relNode ρ t).2.1 = true := congrArg (fun x => x.2.1) hnt
    have hnt3 : (E.relNode ρ t).2.2 = p := congrArg (fun x => x.2.2) hnt
    by_cases hc0 : (c', s') = ((E.passEnd h p 0).1,
        p9_relSlot hDc j (E.passEnd h p 0).2.1 (E.passEnd h p 0).2.2)
    · have hst := E.relStep_sym ρ j ⟨t.1 - 1, by omega⟩
      have htEq : (⟨t.1 - 1 + 1, Nat.succ_lt_succ (by omega : t.1 - 1 < E.relLen ρ)⟩ :
          Fin (E.relLen ρ + 1)) = t := Fin.ext (by dsimp only; omega)
      let np := E.relNode ρ ⟨t.1 - 1, Nat.lt_succ_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) htL)⟩
      have he0 : E.passEnd h p 0 = (E.col np.1, np.2.1, np.2.2) := by
        have := hsp.2.1; rw [hnt1, hnt3] at this; exact this
      rw [he0] at hc0
      have hcEq : c' = E.col np.1 := congrArg Prod.fst hc0
      have hs'Eq : s' = p9_relSlot hDc j np.2.1 np.2.2 := congrArg Prod.snd hc0
      subst hcEq hs'Eq
      have hadj : E.adj h np.1 = true := by
        have ha := hst.1; rw [htEq, hnt1] at ha; exact E.hadj_sym _ _ ▸ ha
      have hbwP : E.nbrBW np.1 (p9_relSlot hDc j np.2.1 np.2.2) (E.col h, E.passSlot j p) = E.w_min := by
        have := hst.2.2.2.1; rw [htEq, hnt1, hnt2, hnt3] at this; exact this
      have hbwH : E.nbrBW h (E.passSlot j p) (E.col np.1, p9_relSlot hDc j np.2.1 np.2.2) = E.w_min := by
        have := hst.2.2.2.2; rw [htEq, hnt1, hnt2, hnt3] at this; exact this
      exact ⟨np.1, Or.inr hadj, rfl, hst.2.1, by rw [hbwP, hbwH]⟩
    · have hc1 : (c', s') = ((E.passEnd h p 1).1,
          p9_relSlot hDc j (E.passEnd h p 1).2.1 (E.passEnd h p 1).2.2) := by
        by_contra hne1; rw [if_neg hc0, if_neg hne1] at hpos; omega
      have hst := E.relStep_sym ρ j ⟨t.1, htL⟩
      have htEq : (⟨t.1, Nat.lt_succ_of_lt htL⟩ : Fin (E.relLen ρ + 1)) = t := Fin.ext rfl
      let nn := E.relNode ρ ⟨t.1 + 1, Nat.succ_lt_succ htL⟩
      have he1 : E.passEnd h p 1 = (E.col nn.1, nn.2.1, nn.2.2) := by
        have := hsp.2.2; rw [hnt1, hnt3] at this; exact this
      rw [he1] at hc1
      have hcEq : c' = E.col nn.1 := congrArg Prod.fst hc1
      have hs'Eq : s' = p9_relSlot hDc j nn.2.1 nn.2.2 := congrArg Prod.snd hc1
      subst hcEq hs'Eq
      have hadj : E.adj h nn.1 = true := by
        have ha := hst.1; rw [htEq, hnt1] at ha; exact ha
      have hbwN : E.nbrBW nn.1 (p9_relSlot hDc j nn.2.1 nn.2.2) (E.col h, E.passSlot j p) = E.w_min := by
        have := hst.2.2.2.2; rw [htEq, hnt1, hnt2, hnt3] at this; exact this
      have hbwH : E.nbrBW h (E.passSlot j p) (E.col nn.1, p9_relSlot hDc j nn.2.1 nn.2.2) = E.w_min := by
        have := hst.2.2.2.1; rw [htEq, hnt1, hnt2, hnt3] at this; exact this
      exact ⟨nn.1, Or.inr hadj, rfl, hst.2.2.1, by rw [hbwN, hbwH]⟩

private lemma nbrBW_pos_ge_wmin (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (h : Fin E.numHost) (s : Fin D_c) (cs : Fin E.numCols × Fin D_c)
    (hocc : E.occ h s = true) (hpos : 0 < E.nbrBW h s cs) : E.w_min ≤ E.nbrBW h s cs := by
  rcases E.occ_cases h s hocc with ⟨a, rfl, ha⟩ | ⟨hh, j, u, rfl⟩ | ⟨j, p, rfl, hp⟩
  · dsimp only [nbrBW] at hpos ⊢; rw [E.cellSlot_at_anc h a ha] at hpos ⊢; dsimp only at hpos ⊢
    split_ifs at hpos ⊢
    · exact le_max_right _ _
    · omega
  · rcases E.treeNbrBW_pos_cases h hh j u cs hpos with ⟨_, _, _, hge⟩ | ⟨_, _, _, heq⟩
    · exact hge
    · rw [heq]; exact le_max_right _ _
  · have hpp := E.pass_ends_props h j p hp
    rw [hpp.2.2.2.1] at hpos ⊢
    by_cases h0 : cs = ((E.passEnd h p 0).1, p9_relSlot hDc j (E.passEnd h p 0).2.1 (E.passEnd h p 0).2.2) <;>
    by_cases h1 : cs = ((E.passEnd h p 1).1, p9_relSlot hDc j (E.passEnd h p 1).2.1 (E.passEnd h p 1).2.2) <;>
    simp only [h0, h1, ↓reduceIte] at hpos ⊢ <;> omega

private lemma extBit_inj (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (h₁ : Fin E.numHost) (s₁ : Fin D_c) (p₁ : Fin (E.extCnt h₁ s₁))
    (h₂ : Fin E.numHost) (s₂ : Fin D_c) (p₂ : Fin (E.extCnt h₂ s₂))
    (_ho₁ : E.occ h₁ s₁ = true) (_ho₂ : E.occ h₂ s₂ = true)
    (heq : E.extBit h₁ s₁ p₁ = E.extBit h₂ s₂ p₂) : h₁ = h₂ ∧ s₁ = s₂ ∧ p₁.1 = p₂.1 := by
  dsimp only [extBit] at heq
  have hex₁ := E.extCnt_pos_imp h₁ s₁ (lt_of_le_of_lt (Nat.zero_le _) p₁.2)
  have hex₂ := E.extCnt_pos_imp h₂ s₂ (lt_of_le_of_lt (Nat.zero_le _) p₂.2)
  have hRes := E.hExtInj h₁ ⟨s₁.1, hex₁.choose⟩ ⟨p₁.1, hex₁.choose_spec.2 ▸ p₁.2⟩
    h₂ ⟨s₂.1, hex₂.choose⟩ ⟨p₂.1, hex₂.choose_spec.2 ▸ p₂.2⟩
    hex₁.choose_spec.1 hex₂.choose_spec.1 heq
  exact ⟨hRes.1, Fin.ext (congrArg (fun x : Fin K_anc => x.1) hRes.2.1), hRes.2.2⟩

private lemma nbrBW_self_zero (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (h : Fin E.numHost) (s : Fin D_c) (hocc : E.occ h s = true) :
    E.nbrBW h s (E.col h, s) = 0 := by
  rcases E.occ_cases h s hocc with ⟨a, rfl, ha⟩ | ⟨hh, j, u, rfl⟩ | ⟨j, p, rfl, hp⟩
  · dsimp only [nbrBW]; rw [E.cellSlot_at_anc h a ha]; dsimp only
    exact (p9_anc_nbrBW_props E.w_min hKanc hDc (E.col h) (E.ancChunkW h) a).1
  · dsimp only [nbrBW]; rw [E.cellSlot_at_tree]; simp
  · dsimp only [nbrBW]; rw [E.cellSlot_at_pass h j p hp]; simp

private structure P9Net (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc) where
  outNumVerts : ℕ
  outNumIntEdges : ℕ
  outNumBundles : ℕ
  outDeg : Fin outNumVerts → ℕ
  outWire : ∀ v : Fin outNumVerts, Fin (outDeg v) → Fin outNumIntEdges ⊕ Fin E.nExt
  outInt : ∀ e : Fin outNumIntEdges,
    (Finset.univ.filter fun vp : Σ v : Fin outNumVerts, Fin (outDeg v) =>
      outWire vp.1 vp.2 = Sum.inl e).card ≤ 2
  outExt : ∀ b : Fin E.nExt,
    (Finset.univ.filter fun vp : Σ v : Fin outNumVerts, Fin (outDeg v) =>
      outWire vp.1 vp.2 = Sum.inr b).card ≤ 1
  outSlot : Fin outNumVerts → Fin E.numHost × Fin D_c
  outFrozen : Fin outNumVerts → Bool
  outBundle : Fin outNumIntEdges → Fin outNumBundles
  edgeEquiv :
    Fin outNumIntEdges ≃
      Σ p : Fin outNumVerts × Fin outNumVerts,
        Fin (if p.1.1 < p.2.1 ∧
                ((outSlot p.1).1 = (outSlot p.2).1 ∨ E.adj (outSlot p.1).1 (outSlot p.2).1 = true)
             then E.nbrBW (outSlot p.1).1 (outSlot p.1).2 (E.col (outSlot p.2).1, (outSlot p.2).2)
             else 0)
  hSlotInj : Function.Injective outSlot
  hNone : ∀ h s, E.occ h s = false → ∀ v : Fin outNumVerts, outSlot v ≠ (h, s)
  hSome : ∀ h s, E.occ h s = true →
    ∃ v : Fin outNumVerts,
      outSlot v = (h, s) ∧
      outFrozen v = E.isFrz h s ∧
      outDeg v = E.extCnt h s + ∑ cs : Fin E.numCols × Fin D_c, E.nbrBW h s cs ∧
      (∀ p : Fin (outDeg v), p.1 < E.extCnt h s ↔ ∃ b, outWire v p = Sum.inr b) ∧
      (∀ (p : Fin (outDeg v)) (hp : p.1 < E.extCnt h s),
        outWire v p = Sum.inr (E.extBit h s ⟨p.1, hp⟩))
  hPair : ∀ (h : Fin E.numHost) (s : Fin D_c) (v : Fin outNumVerts)
      (c' : Fin E.numCols) (s' : Fin D_c) (h' : Fin E.numHost) (v' : Fin outNumVerts),
    outSlot v = (h, s) → (h' = h ∨ E.adj h h' = true) → E.col h' = c' →
    outSlot v' = (h', s') → v' ≠ v →
    (Finset.univ.filter (fun e : Fin outNumIntEdges =>
      (∃ p, outWire v p = Sum.inl e) ∧ (∃ q, outWire v' q = Sum.inl e))).card =
      E.nbrBW h s (c', s') ∧
    ∀ j : ℕ, j < E.nbrBW h s (c', s') →
      ∃ (e : Fin outNumIntEdges) (pv : Fin (outDeg v)) (pv' : Fin (outDeg v')),
        pv.1 = E.extCnt h s +
          (∑ cs' ∈ Finset.univ.filter (fun cs' : Fin E.numCols × Fin D_c =>
            cs'.1.1 * D_c + cs'.2.1 < c'.1 * D_c + s'.1), E.nbrBW h s cs') + j ∧
        pv'.1 = E.extCnt h' s' +
          (∑ cs' ∈ Finset.univ.filter (fun cs' : Fin E.numCols × Fin D_c =>
            cs'.1.1 * D_c + cs'.2.1 < (E.col h).1 * D_c + s.1), E.nbrBW h' s' cs') + j ∧
        outWire v pv = Sum.inl e ∧ outWire v' pv' = Sum.inl e ∧
        (v.1 < v'.1 → (edgeEquiv e).1 = (v, v') ∧ (edgeEquiv e).2.1 = j) ∧
        (v'.1 < v.1 → (edgeEquiv e).1 = (v', v) ∧ (edgeEquiv e).2.1 = j)
  hAdjEdge : ∀ v₁ p₁ v₂ p₂ e,
    outWire v₁ p₁ = Sum.inl e → outWire v₂ p₂ = Sum.inl e →
    (outSlot v₁).1 = (outSlot v₂).1 ∨ E.adj (outSlot v₁).1 (outSlot v₂).1 = true
  hNoSelfEdge : ∀ v₁ p₁ v₂ p₂ e,
    outWire v₁ p₁ = Sum.inl e → outWire v₂ p₂ = Sum.inl e →
    (⟨v₁, p₁⟩ : Σ v, Fin (outDeg v)) ≠ ⟨v₂, p₂⟩ → v₁ ≠ v₂
  hBunDeg : ∀ v : Fin outNumVerts,
    (Finset.univ.filter fun b : Fin outNumBundles =>
      ∃ p e, outWire v p = Sum.inl e ∧ outBundle e = b).card =
    (Finset.univ.filter fun cs : Fin E.numCols × Fin D_c =>
      0 < E.nbrBW (outSlot v).1 (outSlot v).2 cs).card
  hBunSpec : ∀ b : Fin outNumBundles,
    ∃ u v : Fin outNumVerts, u ≠ v ∧
      (∀ e : Fin outNumIntEdges, outBundle e = b →
        ∀ w p, outWire w p = Sum.inl e → w = u ∨ w = v) ∧
      (Finset.univ.filter fun e => outBundle e = b).card =
        E.nbrBW (outSlot u).1 (outSlot u).2 (E.col (outSlot v).1, (outSlot v).2) ∧
      0 < E.nbrBW (outSlot u).1 (outSlot u).2 (E.col (outSlot v).1, (outSlot v).2)

private noncomputable def buildNet (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc) :
    P9Net E :=
  Classical.choice (by
    rcases local_conc_step4.2.1 E.numHost E.numCols D_c E.nExt E.dc_pos E.adj E.hadj_sym E.hadj_irref
        E.col E.hcol2 E.occ E.isFrz E.extCnt E.extBit E.nbrBW E.extBit_inj E.nbrBW_self_zero E.nbrBW_sym with
      ⟨nv, ne, nb, od, ow, oi, oe, os, of, ob, ee, h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨⟨nv, ne, nb, od, ow, oi, oe, os, of, ob, ee, h1, h2, h3, h4, h5, h6, h7, h8⟩⟩)

private lemma leafW_sum_eq (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (h : Fin E.numHost) (j : Fin M_ch) :
    (∑ idx : Fin (E.actLeaf h).card, E.leafW h j idx) =
      (∑ a ∈ Finset.univ.filter (fun a : Fin K_anc => E.ancPres h a = true), E.ancChunkW h a j) +
      (∑ r ∈ Finset.univ.filter (fun r : Fin K_seam => E.seamPres h r = true), E.seamChunkW h r j) +
      (∑ q ∈ Finset.univ.filter (fun q : Fin K_rel => E.hubRelPres h q = true), E.hubRelW h q j) := by
  let f : Fin (K_anc + K_seam + K_rel) → ℕ := fun i =>
    if h1 : i.1 < K_anc then E.ancChunkW h ⟨i.1, h1⟩ j
    else if h2 : i.1 < K_anc + K_seam then
      E.seamChunkW h ⟨i.1 - K_anc, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) h2⟩ j
    else E.hubRelW h ⟨i.1 - (K_anc + K_seam), Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h2) i.2⟩ j
  have h1 : (∑ idx : Fin (E.actLeaf h).card, E.leafW h j idx) = ∑ i ∈ E.actLeaf h, f i := by
    rw [← Finset.sum_attach (E.actLeaf h) f]
    exact Fintype.sum_equiv ((E.actLeaf h).orderIsoOfFin rfl).toEquiv _ _ (fun _ => rfl)
  rw [h1]
  let S1 := (Finset.univ.filter fun a : Fin K_anc => E.ancPres h a = true).image
    (fun a : Fin K_anc => (⟨a.1, by have := a.2; omega⟩ : Fin (K_anc + K_seam + K_rel)))
  let S2 := (Finset.univ.filter fun r : Fin K_seam => E.seamPres h r = true).image
    (fun r : Fin K_seam => (⟨K_anc + r.1, by have := r.2; omega⟩ : Fin (K_anc + K_seam + K_rel)))
  let S3 := (Finset.univ.filter fun q : Fin K_rel => E.hubRelPres h q = true).image
    (fun q : Fin K_rel => (⟨K_anc + K_seam + q.1, by have := q.2; omega⟩ : Fin (K_anc + K_seam + K_rel)))
  have hPart : E.actLeaf h = S1 ∪ S2 ∪ S3 := by
    ext i
    simp only [Finset.mem_union, S1, S2, S3, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, p9_cellActLeafSet]
    by_cases h1 : i.1 < K_anc
    · rw [dif_pos h1]
      constructor
      · intro ha; exact Or.inl (Or.inl ⟨⟨i.1, h1⟩, ha, Fin.ext rfl⟩)
      · rintro ((⟨a, ha, heq⟩ | ⟨r, _, heq⟩) | ⟨q, _, heq⟩)
        · have hv := congrArg Fin.val heq; dsimp only at hv
          have haEq : (⟨i.1, h1⟩ : Fin K_anc) = a := Fin.ext hv.symm
          rw [haEq]; exact ha
        · have hv := congrArg Fin.val heq; dsimp only at hv; omega
        · have hv := congrArg Fin.val heq; dsimp only at hv; omega
    · rw [dif_neg h1]
      by_cases h2 : i.1 < K_anc + K_seam
      · rw [dif_pos h2]
        constructor
        · intro hr
          exact Or.inl (Or.inr ⟨⟨i.1 - K_anc, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) h2⟩,
            hr, Fin.ext (by dsimp only; omega)⟩)
        · rintro ((⟨a, _, heq⟩ | ⟨r, hr, heq⟩) | ⟨q, _, heq⟩)
          · have hv := congrArg Fin.val heq; dsimp only at hv; have := a.2; omega
          · have hv := congrArg Fin.val heq; dsimp only at hv
            have hrEq : (⟨i.1 - K_anc, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) h2⟩ : Fin K_seam) = r :=
              Fin.ext (by dsimp only; omega)
            rw [hrEq]; exact hr
          · have hv := congrArg Fin.val heq; dsimp only at hv; omega
      · rw [dif_neg h2]
        constructor
        · intro hq
          exact Or.inr ⟨⟨i.1 - (K_anc + K_seam), Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h2) i.2⟩,
            hq, Fin.ext (by dsimp only; omega)⟩
        · rintro ((⟨a, _, heq⟩ | ⟨r, _, heq⟩) | ⟨q, hq, heq⟩)
          · have hv := congrArg Fin.val heq; dsimp only at hv; have := a.2; omega
          · have hv := congrArg Fin.val heq; dsimp only at hv; have := r.2; omega
          · have hv := congrArg Fin.val heq; dsimp only at hv
            have hqEq : (⟨i.1 - (K_anc + K_seam), Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h2) i.2⟩ : Fin K_rel) = q :=
              Fin.ext (by dsimp only; omega)
            rw [hqEq]; exact hq
  have hD12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro i h1 h2
    rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨r, _, heq⟩
    have := congrArg Fin.val heq; dsimp only at this; have := a.2; omega
  have hD123 : Disjoint (S1 ∪ S2) S3 := by
    rw [Finset.disjoint_left]; intro i h12 h3
    rcases Finset.mem_image.mp h3 with ⟨q, _, rfl⟩
    rcases Finset.mem_union.mp h12 with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨a, _, heq⟩
      have := congrArg Fin.val heq; dsimp only at this; have := a.2; omega
    · rcases Finset.mem_image.mp h2 with ⟨r, _, heq⟩
      have := congrArg Fin.val heq; dsimp only at this; have := r.2; omega
  rw [hPart, Finset.sum_union hD123, Finset.sum_union hD12]
  congr 1; congr 1
  · dsimp only [S1]
    rw [Finset.sum_image (f := f) (g := fun a : Fin K_anc => (⟨a.1, by have := a.2; omega⟩ : Fin (K_anc + K_seam + K_rel)))
      (fun a₁ _ a₂ _ heq => Fin.ext (congrArg (fun x : Fin (K_anc + K_seam + K_rel) => x.1) heq))]
    exact Finset.sum_congr rfl fun a _ => by dsimp only [f]; rw [dif_pos a.2]
  · dsimp only [S2]
    rw [Finset.sum_image (f := f) (g := fun r : Fin K_seam => (⟨K_anc + r.1, by have := r.2; omega⟩ : Fin (K_anc + K_seam + K_rel)))
      (fun r₁ _ r₂ _ heq => Fin.ext (by have := congrArg (fun x : Fin (K_anc + K_seam + K_rel) => x.1) heq; dsimp only at this; omega))]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [f]; rw [dif_neg (by omega), dif_pos (by have := r.2; omega)]
    congr 1; apply Fin.ext; dsimp only; omega
  · dsimp only [S3]
    rw [Finset.sum_image (f := f) (g := fun q : Fin K_rel => (⟨K_anc + K_seam + q.1, by have := q.2; omega⟩ : Fin (K_anc + K_seam + K_rel)))
      (fun q₁ _ q₂ _ heq => Fin.ext (by have := congrArg (fun x : Fin (K_anc + K_seam + K_rel) => x.1) heq; dsimp only at this; omega))]
    refine Finset.sum_congr rfl fun q _ => ?_
    dsimp only [f]; rw [dif_neg (by omega), dif_neg (by omega)]
    congr 1; apply Fin.ext; dsimp only; omega

private lemma part4_bounds (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (N : P9Net E) (numVerts : ℕ) (refMap : Fin E.numHost → Fin C_D → Option (Fin numVerts)) :
    let outRefs : Fin N.outNumVerts → List (Fin numVerts) := fun v =>
      match E.cellSlot (N.outSlot v).1 (N.outSlot v).2 with
      | none => []
      | some x => x.2.2.1.filterMap (refMap (N.outSlot v).1)
    let outAux : Fin N.outNumVerts → List Bool := fun v =>
      match E.cellSlot (N.outSlot v).1 (N.outSlot v).2 with
      | none => []
      | some x => x.2.2.2.1
    let frozenSet := Finset.univ.filter (fun v : Fin N.outNumVerts => N.outFrozen v = true)
    let activeSet := Finset.univ.filter (fun v : Fin N.outNumVerts => N.outFrozen v = false)
    (∀ h s, match E.cellSlot h s with
      | none => ∀ v : Fin N.outNumVerts, N.outSlot v ≠ (h, s)
      | some (isFrz, dOut, refIdxs, auxB, extCnt, nbrBW) =>
        ∃ v : Fin N.outNumVerts,
          N.outSlot v = (h, s) ∧ N.outFrozen v = isFrz ∧ N.outDeg v = dOut ∧
          outRefs v = refIdxs.filterMap (refMap h) ∧ outAux v = auxB ∧
          dOut = extCnt + ∑ cs : Fin E.numCols × Fin D_c, nbrBW cs ∧
          nbrBW (E.col h, s) = 0 ∧
          (∀ p : Fin (N.outDeg v), p.1 < extCnt ↔ ∃ b, N.outWire v p = Sum.inr b) ∧
          (isFrz = true →
            ∀ (a : Fin K_anc), s.1 = a.1 →
              ∀ (p : Fin (N.outDeg v)) (hp : p.1 < E.ancExtCnt h a),
                N.outWire v p = Sum.inr (E.ancExtBit h a ⟨p.1, hp⟩)) ∧
          (∀ (c' : Fin E.numCols) (s' : Fin D_c) (h' : Fin E.numHost) (v' : Fin N.outNumVerts),
            (h' = h ∨ E.adj h h' = true) → E.col h' = c' → N.outSlot v' = (h', s') → v' ≠ v →
            (Finset.univ.filter (fun e : Fin N.outNumIntEdges =>
              (∃ p, N.outWire v p = Sum.inl e) ∧ (∃ q, N.outWire v' q = Sum.inl e))).card = nbrBW (c', s') ∧
            ∀ j : ℕ, j < nbrBW (c', s') →
              ∃ (e : Fin N.outNumIntEdges) (pv : Fin (N.outDeg v)) (pv' : Fin (N.outDeg v')),
                pv.1 = extCnt + (∑ cs' ∈ Finset.univ.filter (fun cs' : Fin E.numCols × Fin D_c =>
                  cs'.1.1 * D_c + cs'.2.1 < c'.1 * D_c + s'.1), nbrBW cs') + j ∧
                (match E.cellSlot h' s' with
                  | none => False
                  | some (_, _, _, _, extCnt', nbrBW') =>
                    nbrBW' (E.col h, s) = nbrBW (c', s') ∧
                    pv'.1 = extCnt' + (∑ cs' ∈ Finset.univ.filter (fun cs' : Fin E.numCols × Fin D_c =>
                      cs'.1.1 * D_c + cs'.2.1 < (E.col h).1 * D_c + s.1), nbrBW' cs') + j) ∧
                N.outWire v pv = Sum.inl e ∧ N.outWire v' pv' = Sum.inl e)) ∧
    (frozenSet.card = ∑ h : Fin E.numHost, (Finset.univ.filter fun a : Fin K_anc => E.ancPres h a = true).card) ∧
    (∀ v ∈ frozenSet, ∃ (h : Fin E.numHost) (a : Fin K_anc),
      N.outSlot v = (h, E.ancSlot a) ∧ E.ancPres h a = true ∧
      N.outDeg v = E.ancExtCnt h a + ∑ j : Fin M_ch, max (E.ancChunkW h a j) E.w_min) ∧
    (∀ v p b, N.outWire v p = Sum.inr b → N.outFrozen v = true) ∧
    (∀ v₁ p₁ v₂ p₂ e, N.outWire v₁ p₁ = Sum.inl e → N.outWire v₂ p₂ = Sum.inl e →
      (⟨v₁, p₁⟩ : Σ v, Fin (N.outDeg v)) ≠ ⟨v₂, p₂⟩ → ¬ (N.outFrozen v₁ = true ∧ N.outFrozen v₂ = true)) ∧
    (∀ v ∈ activeSet, outRefs v = []) ∧
    (∀ v ∈ activeSet,
      (Finset.univ.filter fun b : Fin N.outNumBundles =>
        ∃ p e, N.outWire v p = Sum.inl e ∧ N.outBundle e = b).card ≤ 3) ∧
    (∀ b : Fin N.outNumBundles,
      (∃ u v : Fin N.outNumVerts, u ≠ v ∧
        ∀ e : Fin N.outNumIntEdges, N.outBundle e = b →
          ∀ w p, N.outWire w p = Sum.inl e → w = u ∨ w = v) ∧
      E.w_min ≤ (Finset.univ.filter fun e => N.outBundle e = b).card) ∧
    (∀ v ∈ activeSet,
      N.outDeg v ≤ 2 * E.w_min ∨
      ∃ (h : Fin E.numHost) (j : Fin M_ch),
        E.hubPres h = true ∧
        N.outDeg v ≤ 2 *
          ((∑ a ∈ Finset.univ.filter (fun a => E.ancPres h a = true), E.ancChunkW h a j) +
           (∑ r ∈ Finset.univ.filter (fun r => E.seamPres h r = true), E.seamChunkW h r j) +
           (∑ q ∈ Finset.univ.filter (fun q => E.hubRelPres h q = true), E.hubRelW h q j)) +
          3 * E.w_min) ∧
    ((∑ v ∈ activeSet, N.outDeg v) ≤
      (2 * Nat.log 2 (K_anc + K_seam + K_rel) + 3) *
        ((∑ h : Fin E.numHost, ∑ a ∈ Finset.univ.filter (fun a => E.ancPres h a = true), ∑ j : Fin M_ch, E.ancChunkW h a j) +
         (∑ h : Fin E.numHost, ∑ r ∈ Finset.univ.filter (fun r => E.seamPres h r = true), ∑ j : Fin M_ch, E.seamChunkW h r j) +
         (∑ h : Fin E.numHost, ∑ q ∈ Finset.univ.filter (fun q => E.hubRelPres h q = true), ∑ j : Fin M_ch, E.hubRelW h q j)) +
      (Finset.univ.filter fun h : Fin E.numHost => E.hubPres h = true).card * M_ch * 6 * (K_anc + K_seam + K_rel) * E.w_min +
      (∑ ρ : Fin E.nRelays, (E.relLen ρ - 1)) * M_ch * (2 * E.w_min)) := by
  intro outRefs outAux frozenSet activeSet
  have hVertOcc : ∀ v : Fin N.outNumVerts, E.occ (N.outSlot v).1 (N.outSlot v).2 = true := by
    intro v; by_contra hno
    have hf : E.occ (N.outSlot v).1 (N.outSlot v).2 = false := by cases h : E.occ _ _ <;> simp_all
    exact N.hNone (N.outSlot v).1 (N.outSlot v).2 hf v rfl
  have hVertSpec : ∀ v : Fin N.outNumVerts,
      N.outFrozen v = E.isFrz (N.outSlot v).1 (N.outSlot v).2 ∧
      N.outDeg v = E.extCnt (N.outSlot v).1 (N.outSlot v).2 +
        ∑ cs : Fin E.numCols × Fin D_c, E.nbrBW (N.outSlot v).1 (N.outSlot v).2 cs ∧
      (∀ p : Fin (N.outDeg v), p.1 < E.extCnt (N.outSlot v).1 (N.outSlot v).2 ↔
        ∃ b, N.outWire v p = Sum.inr b) := by
    intro v
    rcases N.hSome (N.outSlot v).1 (N.outSlot v).2 (hVertOcc v) with ⟨v', hs', hfrz, hdeg, hext, _⟩
    have hvEq : v' = v := N.hSlotInj hs'
    subst hvEq; exact ⟨hfrz, hdeg, hext⟩
  have hLocInv : ∀ h s, match E.cellSlot h s with
      | none => True
      | some (isFrz, dOut, _, _, ec, nb) =>
        dOut = ec + ∑ cs : Fin E.numCols × Fin D_c, nb cs ∧ nb (E.col h, s) = 0 ∧
        (isFrz = true → ∃ a : Fin K_anc, s.1 = a.1 ∧ E.ancPres h a = true ∧ ec = E.ancExtCnt h a ∧
          dOut = E.ancExtCnt h a + ∑ j : Fin M_ch, max (E.ancChunkW h a j) E.w_min) ∧
        (isFrz = false → ec = 0) := by
    intro h s
    have hinv := p9_part1_local_invariants D_c M_ch K_anc K_seam K_rel C_D hKanc hDc
      E.numCols E.w_min E.hnc E.hwm (E.col h) (E.hubPres h)
      (E.ancPres h) (E.ancExtCnt h) (E.ancRefs h) (E.ancAux h) (E.ancChunkW h)
      (E.seamPres h) (E.seamNbrCol h) (E.seamNbrIdx h) (E.seamChunkW h)
      (E.hubRelPres h) (E.hubRelNbrCol h) (E.hubRelNbrIsPass h) (E.hubRelNbrIdx h)
      (E.hubRelW h) (E.hubAux h) (E.passPres h) (E.passEnd h)
      (max (Finset.univ.sup fun p : Fin K_anc × Fin M_ch => E.ancChunkW h p.1 p.2)
           (Finset.univ.sup fun p : Fin K_seam × Fin M_ch => E.seamChunkW h p.1 p.2))
      (Finset.univ.sup fun j : Fin M_ch => (E.hubAux h j).length)
      (fun a j _ => le_trans (Finset.le_sup (f := fun p : Fin K_anc × Fin M_ch => E.ancChunkW h p.1 p.2)
        (Finset.mem_univ (a, j))) (le_max_left _ _))
      (fun r j _ => le_trans (Finset.le_sup (f := fun p : Fin K_seam × Fin M_ch => E.seamChunkW h p.1 p.2)
        (Finset.mem_univ (r, j))) (le_max_right _ _))
      (fun q j hq => by
        rcases E.hHubRelCov h q hq with ⟨ρ, hρ | hρ⟩
        · have hsp := E.hRelEndSpec ρ
          have h1 : (E.relNode ρ ⟨0, Nat.succ_pos _⟩).1 = h := congrArg Prod.fst hρ
          have h2 : (E.relNode ρ ⟨0, Nat.succ_pos _⟩).2.2 = q := congrArg (fun x => x.2.2) hρ
          have hw := hsp.2.2.2.2.1 j; rw [h1, h2] at hw; rw [hw]; exact E.hRelW ρ j
        · have hsp := E.hRelEndSpec ρ
          have h1 : (E.relNode ρ ⟨E.relLen ρ, Nat.lt_succ_self _⟩).1 = h := congrArg Prod.fst hρ
          have h2 : (E.relNode ρ ⟨E.relLen ρ, Nat.lt_succ_self _⟩).2.2 = q := congrArg (fun x => x.2.2) hρ
          have hw := hsp.2.2.2.2.2.2.2.2.2 j; rw [h1, h2] at hw; rw [hw]; exact E.hRelW ρ j)
      (fun j => Finset.le_sup (f := fun j : Fin M_ch => (E.hubAux h j).length) (Finset.mem_univ j))
      s
    cases hcs : E.cellSlot h s with
    | none => trivial
    | some val =>
      rcases val with ⟨isFrz, dOut, refIdxs, auxB, ec, nb⟩
      dsimp only [cellSlot] at hcs
      rw [hcs] at hinv; dsimp only at hinv ⊢
      refine ⟨hinv.1, hinv.2.1, fun hf => ?_, fun hf => (hinv.2.2.2 hf).2.1⟩
      rcases hinv.2.2.1 hf with ⟨a, h1, h2, _, _, h5, h6⟩
      exact ⟨a, h1, h2, h5, h6⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Exact slot-by-slot match
    intro h s
    have hli := hLocInv h s
    cases hcs : E.cellSlot h s with
    | none =>
      exact N.hNone h s (by dsimp only [occ]; rw [hcs]; rfl)
    | some val =>
      rcases val with ⟨isFrz, dOut, refIdxs, auxB, ec, nb⟩
      rw [hcs] at hli; dsimp only at hli ⊢
      have hocc : E.occ h s = true := by dsimp only [occ]; rw [hcs]; rfl
      rcases N.hSome h s hocc with ⟨v, hslot, hfrz, hdeg, hextIff, hextVal⟩
      have hFrzEq : E.isFrz h s = isFrz := by dsimp only [P9Env.isFrz]; rw [hcs]
      have hEcEq : E.extCnt h s = ec := by dsimp only [P9Env.extCnt]; rw [hcs]
      have hNbEq : E.nbrBW h s = nb := by dsimp only [P9Env.nbrBW]; rw [hcs]
      refine ⟨v, hslot, hfrz.trans hFrzEq, ?_, ?_, ?_, hli.1, hli.2.1, ?_, ?_, ?_⟩
      · rw [hdeg, hEcEq, hNbEq, ← hli.1]
      · dsimp only [outRefs]; rw [hslot, hcs]
      · dsimp only [outAux]; rw [hslot, hcs]
      · rw [← hEcEq]; exact hextIff
      · intro hF a hsa p hp
        rcases hli.2.2.1 hF with ⟨a', hsa', hap', hecA, _⟩
        have haEq : a = a' := Fin.ext (hsa.symm.trans hsa')
        subst haEq
        have hp' : p.1 < E.extCnt h s := by rw [hEcEq, hecA]; exact hp
        rw [hextVal p hp']
        dsimp only [extBit]
        have hex := E.extCnt_pos_imp h s (lt_of_le_of_lt (Nat.zero_le _) hp')
        have ha2 : (⟨s.1, hex.choose⟩ : Fin K_anc) = a := Fin.ext hsa
        have hGen : ∀ (a'' : Fin K_anc) (hA : a'' = a) (hp'' : p.1 < E.ancExtCnt h a''),
            E.ancExtBit h a'' ⟨p.1, hp''⟩ = E.ancExtBit h a ⟨p.1, hp⟩ := by
          rintro a'' rfl hp''; rfl
        exact congrArg Sum.inr (hGen ⟨s.1, hex.choose⟩ ha2 _)
      · intro c' s' h' v' hadj hcol hslot' hne
        have hP := N.hPair h s v c' s' h' v' hslot hadj hcol hslot' hne
        rw [hNbEq, hEcEq] at hP
        refine ⟨hP.1, fun j hj => ?_⟩
        rcases hP.2 j hj with ⟨e, pv, pv', hpv, hpv', hwv, hwv', _, _⟩
        refine ⟨e, pv, pv', hpv, ?_, hwv, hwv'⟩
        have hpos : 0 < E.nbrBW h s (c', s') := by rw [hNbEq]; omega
        rcases E.nbrBW_sym h s c' s' hocc hpos with ⟨h'', hadj'', hcol'', hocc'', hsym''⟩
        have hhEq : h'' = h' := E.unique_nbr hadj'' hadj (hcol''.trans hcol.symm)
        subst hhEq
        cases hcs' : E.cellSlot h'' s' with
        | none => dsimp only [occ] at hocc''; rw [hcs'] at hocc''; simp at hocc''
        | some val' =>
          rcases val' with ⟨_, _, _, _, ec', nb'⟩
          dsimp only at hsym'' hpv' ⊢
          have hEc' : E.extCnt h'' s' = ec' := by dsimp only [P9Env.extCnt]; rw [hcs']
          have hNb' : E.nbrBW h'' s' = nb' := by dsimp only [P9Env.nbrBW]; rw [hcs']
          rw [hNb', hNbEq] at hsym''
          rw [hEc', hNb'] at hpv'
          exact ⟨hsym'', hpv'⟩
  · -- (2) `frozenSet.card`
    have hSumCard : (∑ h : Fin E.numHost, (Finset.univ.filter fun a : Fin K_anc => E.ancPres h a = true).card) =
        (Finset.univ.filter fun p : Fin E.numHost × Fin K_anc => E.ancPres p.1 p.2 = true).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.card_filter]
    rw [hSumCard]
    refine Finset.card_bij (fun v hv =>
        ((N.outSlot v).1, ⟨(N.outSlot v).2.1, by
          have hfrz := (hVertSpec v).1
          have hvT : N.outFrozen v = true := (Finset.mem_filter.mp hv).2
          rcases E.occ_cases (N.outSlot v).1 (N.outSlot v).2 (hVertOcc v) with
            ⟨a, hsa, _⟩ | ⟨hh, j, u, hst⟩ | ⟨j, p, hsp, hp⟩
          · rw [hsa]; exact a.2
          · dsimp only [P9Env.isFrz] at hfrz; rw [hst, E.cellSlot_at_tree, hvT] at hfrz; simp at hfrz
          · dsimp only [P9Env.isFrz] at hfrz; rw [hsp, E.cellSlot_at_pass _ j p hp, hvT] at hfrz; simp at hfrz⟩))
      ?_ ?_ ?_
    · intro v hv
      simp only [frozenSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      have hfrz := (hVertSpec v).1
      rcases E.occ_cases (N.outSlot v).1 (N.outSlot v).2 (hVertOcc v) with
        ⟨a, hsa, ha⟩ | ⟨hh, j, u, hst⟩ | ⟨j, p, hsp, hp⟩
      · have hlt : (N.outSlot v).2.1 < K_anc := by rw [hsa]; exact a.2
        have haEq : (⟨(N.outSlot v).2.1, hlt⟩ : Fin K_anc) = a :=
          Fin.ext (congrArg (fun x : Fin D_c => x.1) hsa)
        have hGoalEq : (⟨(N.outSlot v).2.1, _⟩ : Fin K_anc) = a := haEq
        rw [hGoalEq]; exact ha
      · dsimp only [P9Env.isFrz] at hfrz; rw [hst, E.cellSlot_at_tree, hv] at hfrz; simp at hfrz
      · dsimp only [P9Env.isFrz] at hfrz; rw [hsp, E.cellSlot_at_pass _ j p hp, hv] at hfrz; simp at hfrz
    · intro v₁ _ v₂ _ heq
      apply N.hSlotInj
      exact Prod.ext (congrArg (fun x : Fin E.numHost × Fin K_anc => x.1) heq)
        (Fin.ext (congrArg (fun x : Fin E.numHost × Fin K_anc => x.2.1) heq))
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hocc : E.occ p.1 (E.ancSlot p.2) = true := by
        dsimp only [occ]; rw [E.cellSlot_at_anc p.1 p.2 hp]; rfl
      rcases N.hSome p.1 (E.ancSlot p.2) hocc with ⟨v, hslot, hfrz, _, _, _⟩
      have hFrzT : N.outFrozen v = true := by
        rw [hfrz]; dsimp only [P9Env.isFrz]; rw [E.cellSlot_at_anc p.1 p.2 hp]
      refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFrzT⟩, ?_⟩
      exact Prod.ext (congrArg (fun x : Fin E.numHost × Fin D_c => x.1) hslot)
        (Fin.ext (congrArg (fun x : Fin E.numHost × Fin D_c => x.2.1) hslot))
  · -- (3) Frozen vertex spec
    intro v hv
    simp only [frozenSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    have hsp := hVertSpec v
    rcases E.occ_cases (N.outSlot v).1 (N.outSlot v).2 (hVertOcc v) with
      ⟨a, hsa, ha⟩ | ⟨hh, j, u, hst⟩ | ⟨j, p, hsp', hp⟩
    · refine ⟨(N.outSlot v).1, a, Prod.ext rfl hsa, ha, ?_⟩
      rw [hsp.2.1, hsa]
      dsimp only [P9Env.extCnt, P9Env.nbrBW]; rw [E.cellSlot_at_anc _ a ha]; dsimp only
      rw [(p9_anc_nbrBW_props E.w_min hKanc hDc (E.col (N.outSlot v).1) (E.ancChunkW (N.outSlot v).1) a).2.1]
    · have hf := hsp.1; dsimp only [P9Env.isFrz] at hf; rw [hst, E.cellSlot_at_tree, hv] at hf; simp at hf
    · have hf := hsp.1; dsimp only [P9Env.isFrz] at hf; rw [hsp', E.cellSlot_at_pass _ j p hp, hv] at hf; simp at hf
  · -- (4) External bits only on frozen vertices
    intro v p b hwb
    have hsp := hVertSpec v
    have hpos : 0 < E.extCnt (N.outSlot v).1 (N.outSlot v).2 :=
      lt_of_le_of_lt (Nat.zero_le _) ((hsp.2.2 p).mpr ⟨b, hwb⟩)
    rcases E.extCnt_pos_imp _ _ hpos with ⟨ha, hap, _⟩
    rw [hsp.1]; dsimp only [P9Env.isFrz]
    have hsEq : (N.outSlot v).2 = E.ancSlot ⟨(N.outSlot v).2.1, ha⟩ := Fin.ext rfl
    rw [hsEq, E.cellSlot_at_anc (N.outSlot v).1 ⟨(N.outSlot v).2.1, ha⟩ hap]
  · -- (5) No frozen–frozen wires
    intro v₁ p₁ v₂ p₂ e hw₁ hw₂ hne ⟨hf₁, hf₂⟩
    have hvne : v₁ ≠ v₂ := N.hNoSelfEdge v₁ p₁ v₂ p₂ e hw₁ hw₂ hne
    have hadj := N.hAdjEdge v₁ p₁ v₂ p₂ e hw₁ hw₂
    have hP := N.hPair (N.outSlot v₁).1 (N.outSlot v₁).2 v₁ (E.col (N.outSlot v₂).1) (N.outSlot v₂).2
      (N.outSlot v₂).1 v₂ rfl (hadj.imp Eq.symm id) rfl rfl hvne.symm
    have hpos : 0 < E.nbrBW (N.outSlot v₁).1 (N.outSlot v₁).2 (E.col (N.outSlot v₂).1, (N.outSlot v₂).2) := by
      rw [← hP.1]
      exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p₁, hw₁⟩, ⟨p₂, hw₂⟩⟩⟩
    have hslot1 : ∃ a₁ : Fin K_anc, (N.outSlot v₁).2 = E.ancSlot a₁ ∧ E.ancPres (N.outSlot v₁).1 a₁ = true := by
      rcases E.occ_cases _ _ (hVertOcc v₁) with h | ⟨hh, j, u, hst⟩ | ⟨j, p, hsp', hp⟩
      · exact h
      · have hfrz := (hVertSpec v₁).1; dsimp only [P9Env.isFrz] at hfrz
        rw [hst, E.cellSlot_at_tree, hf₁] at hfrz; simp at hfrz
      · have hfrz := (hVertSpec v₁).1; dsimp only [P9Env.isFrz] at hfrz
        rw [hsp', E.cellSlot_at_pass _ j p hp, hf₁] at hfrz; simp at hfrz
    have hslot2 : (N.outSlot v₂).2.1 < K_anc := by
      rcases E.occ_cases _ _ (hVertOcc v₂) with ⟨a₂, hsa₂, _⟩ | ⟨hh, j, u, hst⟩ | ⟨j, p, hsp', hp⟩
      · rw [hsa₂]; exact a₂.2
      · have hfrz := (hVertSpec v₂).1; dsimp only [P9Env.isFrz] at hfrz
        rw [hst, E.cellSlot_at_tree, hf₂] at hfrz; simp at hfrz
      · have hfrz := (hVertSpec v₂).1; dsimp only [P9Env.isFrz] at hfrz
        rw [hsp', E.cellSlot_at_pass _ j p hp, hf₂] at hfrz; simp at hfrz
    rcases hslot1 with ⟨a₁, hsa₁, ha₁⟩
    rw [hsa₁] at hpos
    dsimp only [P9Env.nbrBW] at hpos; rw [E.cellSlot_at_anc _ a₁ ha₁] at hpos; dsimp only at hpos
    split_ifs at hpos with hcond
    · rcases hcond.2 with ⟨j, hj⟩
      dsimp only [p9_chunkBase] at hj; omega
    · omega
  · -- (6) Active `outRefs = []`
    intro v hv
    simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rcases E.occ_cases _ _ (hVertOcc v) with ⟨a, hsa, ha⟩ | ⟨hh, j, u, hst⟩ | ⟨j, p, hsp', hp⟩
    · have hfrz := (hVertSpec v).1; dsimp only [P9Env.isFrz] at hfrz
      rw [hsa, E.cellSlot_at_anc _ a ha, hv] at hfrz; simp at hfrz
    · dsimp only [outRefs]; rw [hst, E.cellSlot_at_tree]; rfl
    · dsimp only [outRefs]; rw [hsp', E.cellSlot_at_pass _ j p hp]; rfl
  · -- (7) Active bundle degree `≤ 3`
    intro v hv
    simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rw [N.hBunDeg v]
    rcases E.occ_cases _ _ (hVertOcc v) with ⟨a, hsa, ha⟩ | ⟨hh, j, u, hst⟩ | ⟨j, p, hsp', hp⟩
    · have hfrz := (hVertSpec v).1; dsimp only [P9Env.isFrz] at hfrz
      rw [hsa, E.cellSlot_at_anc _ a ha, hv] at hfrz; simp at hfrz
    · rw [hst]; exact E.treeNbrBW_support_card_le _ hh j u
    · rw [hsp']; rw [(E.pass_ends_props _ j p hp).2.2.2.2.2]; omega
  · -- (8) Bundle endpoints and width `≥ w_min`
    intro b
    rcases N.hBunSpec b with ⟨u, v, hne, hends, hcard, hpos⟩
    refine ⟨⟨u, v, hne, hends⟩, ?_⟩
    rw [hcard]
    exact E.nbrBW_pos_ge_wmin _ _ _ (hVertOcc u) hpos
  · -- (9) Active max degree
    intro v hv
    simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    have hsp := hVertSpec v
    rcases E.occ_cases _ _ (hVertOcc v) with ⟨a, hsa, ha⟩ | ⟨hh, j, u, hst⟩ | ⟨j, p, hsp', hp⟩
    · have hfrz := hsp.1; dsimp only [P9Env.isFrz] at hfrz
      rw [hsa, E.cellSlot_at_anc _ a ha, hv] at hfrz; simp at hfrz
    · right
      refine ⟨(N.outSlot v).1, j, hh, ?_⟩
      rw [hsp.2.1, hst]
      have hec0 : E.extCnt (N.outSlot v).1 (E.treeSlot (N.outSlot v).1 hh j u) = 0 := by
        dsimp only [P9Env.extCnt]; rw [E.cellSlot_at_tree]
      rw [hec0, zero_add, E.treeNbrBW_sum_eq _ hh j u, ← E.leafW_sum_eq (N.outSlot v).1 j]
      exact (p9_tree (E.actLeaf _).card (E.actLeaf_card_pos _ hh) (E.leafW _ j) E.w_min E.hwm).hNodeAr u
    · left
      rw [hsp.2.1, hsp']
      have hec0 : E.extCnt (N.outSlot v).1 (E.passSlot j p) = 0 := by
        dsimp only [P9Env.extCnt]; rw [E.cellSlot_at_pass _ j p hp]
      rw [hec0, zero_add, (E.pass_ends_props _ j p hp).2.2.2.2.1]
  · -- (10) Global active arity sum
    let treeSet := activeSet.filter fun v =>
      ∃ (hh : E.hubPres (N.outSlot v).1 = true) (j : Fin M_ch)
        (u : Fin (E.nNodes (N.outSlot v).1 hh j)),
        (N.outSlot v).2 = E.treeSlot (N.outSlot v).1 hh j u
    let passSet := activeSet.filter fun v =>
      ∃ (j : Fin M_ch) (p : Fin K_rel),
        (N.outSlot v).2 = E.passSlot j p ∧ E.passPres (N.outSlot v).1 p = true
    have hDisj : Disjoint treeSet passSet := by
      rw [Finset.disjoint_left]; intro v h1 h2
      rcases (Finset.mem_filter.mp h1).2 with ⟨hh, j₁, u, ht⟩
      rcases (Finset.mem_filter.mp h2).2 with ⟨j₂, p, hp, _⟩
      have hv := congrArg Fin.val (ht.symm.trans hp)
      simp only [passSlot, p9_relSlot, ↓reduceIte, p9_chunkBase] at hv
      have hu := (E.slotOf _ hh j₁ u).2
      have hPos : 0 < E.blk := E.blk_pos
      have hSub1 : (K_anc + j₁.1 * E.blk + (E.slotOf _ hh j₁ u).1) - K_anc =
          j₁.1 * E.blk + (E.slotOf _ hh j₁ u).1 := by dsimp only [blk]; omega
      have hSub2 : (K_anc + j₂.1 * E.blk + 2 * (K_anc + K_seam + K_rel) + p.1) - K_anc =
          j₂.1 * E.blk + (2 * (K_anc + K_seam + K_rel) + p.1) := by dsimp only [blk]; omega
      have hjEq : j₁.1 = j₂.1 := by
        have hEqSub : j₁.1 * E.blk + (E.slotOf _ hh j₁ u).1 =
            j₂.1 * E.blk + (2 * (K_anc + K_seam + K_rel) + p.1) := by dsimp only [blk]; omega
        have h1d := congrArg (· / E.blk) hEqSub
        have hlt1 : (E.slotOf _ hh j₁ u).1 < E.blk := by dsimp only [blk]; omega
        have hlt2 : 2 * (K_anc + K_seam + K_rel) + p.1 < E.blk := by have := p.2; dsimp only [blk]; omega
        rw [Nat.add_comm (j₁.1 * _), Nat.add_mul_div_right _ _ hPos, Nat.div_eq_of_lt hlt1, zero_add,
            Nat.add_comm (j₂.1 * _), Nat.add_mul_div_right _ _ hPos, Nat.div_eq_of_lt hlt2, zero_add] at h1d
        exact h1d
      rw [hjEq] at hv; omega
    have hCov : activeSet = treeSet ∪ passSet := by
      ext v
      simp only [Finset.mem_union, treeSet, passSet, Finset.mem_filter]
      constructor
      · intro hv
        have hvA := (Finset.mem_filter.mp hv).2
        rcases E.occ_cases _ _ (hVertOcc v) with ⟨a, hsa, ha⟩ | ⟨hh, j, u, hst⟩ | ⟨j, p, hsp', hp⟩
        · have hfrz := (hVertSpec v).1; dsimp only [P9Env.isFrz] at hfrz
          rw [hsa, E.cellSlot_at_anc _ a ha, hvA] at hfrz; simp at hfrz
        · exact Or.inl ⟨hv, hh, j, u, hst⟩
        · exact Or.inr ⟨hv, j, p, hsp', hp⟩
      · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    rw [hCov, Finset.sum_union hDisj]
    -- Bound `∑ v ∈ treeSet, outDeg v`
    have hTreeSum : (∑ v ∈ treeSet, N.outDeg v) ≤
        (2 * Nat.log 2 (K_anc + K_seam + K_rel) + 3) *
          ((∑ h : Fin E.numHost, ∑ a ∈ Finset.univ.filter (fun a => E.ancPres h a = true), ∑ j : Fin M_ch, E.ancChunkW h a j) +
           (∑ h : Fin E.numHost, ∑ r ∈ Finset.univ.filter (fun r => E.seamPres h r = true), ∑ j : Fin M_ch, E.seamChunkW h r j) +
           (∑ h : Fin E.numHost, ∑ q ∈ Finset.univ.filter (fun q => E.hubRelPres h q = true), ∑ j : Fin M_ch, E.hubRelW h q j)) +
        (Finset.univ.filter fun h : Fin E.numHost => E.hubPres h = true).card * M_ch * 6 * (K_anc + K_seam + K_rel) * E.w_min := by
      let TreeIdx := Σ (h : {h : Fin E.numHost // E.hubPres h = true}) (j : Fin M_ch), Fin (E.nNodes h.1 h.2 j)
      have hBij : (∑ v ∈ treeSet, N.outDeg v) =
          ∑ idx : TreeIdx,
            ((∑ e ∈ Finset.univ.filter (fun e : Fin (E.nInt idx.1.1 idx.1.2 idx.2.1) =>
                (E.edgeEnd idx.1.1 idx.1.2 idx.2.1 e).1 = idx.2.2 ∨
                (E.edgeEnd idx.1.1 idx.1.2 idx.2.1 e).2 = idx.2.2),
                E.edgeW idx.1.1 idx.1.2 idx.2.1 e) +
             (∑ i ∈ Finset.univ.filter (fun i : Fin (E.actLeaf idx.1.1).card =>
                E.leafIdx idx.1.1 idx.1.2 idx.2.1 i = idx.2.2),
                max (E.leafW idx.1.1 idx.2.1 i) E.w_min)) := by
        symm
        refine Finset.sum_bij (fun (idx : TreeIdx) _ =>
            Classical.choose (N.hSome idx.1.1 (E.treeSlot idx.1.1 idx.1.2 idx.2.1 idx.2.2)
              (by dsimp only [occ]; rw [E.cellSlot_at_tree]; rfl))) ?_ ?_ ?_ ?_
        · intro idx _
          have hEx := N.hSome idx.1.1 (E.treeSlot idx.1.1 idx.1.2 idx.2.1 idx.2.2)
            (by dsimp only [occ]; rw [E.cellSlot_at_tree]; rfl)
          let v := Classical.choose hEx
          have hsp := Classical.choose_spec hEx
          have hfrz : N.outFrozen v = false := by
            rw [hsp.2.1]; dsimp only [P9Env.isFrz]; rw [E.cellSlot_at_tree]
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfrz⟩, ?_⟩
          have h1 : (N.outSlot v).1 = idx.1.1 := congrArg Prod.fst hsp.1
          have h2 : (N.outSlot v).2 = E.treeSlot idx.1.1 idx.1.2 idx.2.1 idx.2.2 :=
            congrArg Prod.snd hsp.1
          have hGen : ∀ (h' : Fin E.numHost) (hh' : h' = idx.1.1) (s' : Fin D_c),
              s' = E.treeSlot idx.1.1 idx.1.2 idx.2.1 idx.2.2 →
              ∃ (hh : E.hubPres h' = true) (j : Fin M_ch) (u : Fin (E.nNodes h' hh j)),
                s' = E.treeSlot h' hh j u := by
            rintro h' rfl s' rfl; exact ⟨idx.1.2, idx.2.1, idx.2.2, rfl⟩
          exact hGen (N.outSlot v).1 h1 (N.outSlot v).2 h2
        · intro idx₁ _ idx₂ _ heq
          have hsp₁ := (Classical.choose_spec (N.hSome idx₁.1.1 (E.treeSlot idx₁.1.1 idx₁.1.2 idx₁.2.1 idx₁.2.2)
            (by dsimp only [occ]; rw [E.cellSlot_at_tree]; rfl))).1
          have hsp₂ := (Classical.choose_spec (N.hSome idx₂.1.1 (E.treeSlot idx₂.1.1 idx₂.1.2 idx₂.2.1 idx₂.2.2)
            (by dsimp only [occ]; rw [E.cellSlot_at_tree]; rfl))).1
          rw [heq] at hsp₁
          have hSlotEq : (idx₁.1.1, E.treeSlot idx₁.1.1 idx₁.1.2 idx₁.2.1 idx₁.2.2) =
              (idx₂.1.1, E.treeSlot idx₂.1.1 idx₂.1.2 idx₂.2.1 idx₂.2.2) := hsp₁.symm.trans hsp₂
          rcases idx₁ with ⟨⟨h₁, hh₁⟩, j₁, u₁⟩
          rcases idx₂ with ⟨⟨h₂, hh₂⟩, j₂, u₂⟩
          have hhEq : h₁ = h₂ := congrArg Prod.fst hSlotEq
          subst hhEq
          have hsEq : E.treeSlot h₁ hh₁ j₁ u₁ = E.treeSlot h₁ hh₂ j₂ u₂ := congrArg Prod.snd hSlotEq
          have hVal := congrArg Fin.val hsEq
          dsimp only [treeSlot, p9_chunkBase] at hVal
          have hjEq : j₁ = j₂ := by
            apply Fin.ext
            have hPos : 0 < E.blk := E.blk_pos
            have h1lt : (E.slotOf h₁ hh₁ j₁ u₁).1 < E.blk := by have := (E.slotOf h₁ hh₁ j₁ u₁).2; dsimp only [blk]; omega
            have h2lt : (E.slotOf h₁ hh₂ j₂ u₂).1 < E.blk := by have := (E.slotOf h₁ hh₂ j₂ u₂).2; dsimp only [blk]; omega
            have hSub : j₁.1 * E.blk + (E.slotOf h₁ hh₁ j₁ u₁).1 = j₂.1 * E.blk + (E.slotOf h₁ hh₂ j₂ u₂).1 := by
              dsimp only [blk]; omega
            have hDiv := congrArg (· / E.blk) hSub
            rw [Nat.add_comm (j₁.1 * _), Nat.add_mul_div_right _ _ hPos, Nat.div_eq_of_lt h1lt, zero_add,
                Nat.add_comm (j₂.1 * _), Nat.add_mul_div_right _ _ hPos, Nat.div_eq_of_lt h2lt, zero_add] at hDiv
            exact hDiv
          subst hjEq
          have huEq : u₁ = u₂ := E.treeSlot_injective h₁ hh₁ j₁ hsEq
          subst huEq; rfl
        · intro v hv
          rcases (Finset.mem_filter.mp hv).2 with ⟨hh, j, u, hst⟩
          refine ⟨⟨⟨(N.outSlot v).1, hh⟩, j, u⟩, Finset.mem_univ _, ?_⟩
          have hsp := (Classical.choose_spec (N.hSome (N.outSlot v).1 (E.treeSlot (N.outSlot v).1 hh j u)
            (by dsimp only [occ]; rw [E.cellSlot_at_tree]; rfl))).1
          exact N.hSlotInj (hsp.trans (Prod.ext rfl hst.symm))
        · intro idx _
          have hsp := Classical.choose_spec (N.hSome idx.1.1 (E.treeSlot idx.1.1 idx.1.2 idx.2.1 idx.2.2)
            (by dsimp only [occ]; rw [E.cellSlot_at_tree]; rfl))
          rw [hsp.2.2.1]
          have hec0 : E.extCnt idx.1.1 (E.treeSlot idx.1.1 idx.1.2 idx.2.1 idx.2.2) = 0 := by
            dsimp only [P9Env.extCnt]; rw [E.cellSlot_at_tree]
          rw [hec0, zero_add, E.treeNbrBW_sum_eq idx.1.1 idx.1.2 idx.2.1 idx.2.2]
      rw [hBij]
      simp only [TreeIdx, Fintype.sum_sigma]
      have hStep1 :
          (∑ h : {h : Fin E.numHost // E.hubPres h = true}, ∑ j : Fin M_ch,
            ∑ u : Fin (E.nNodes h.1 h.2 j),
              ((∑ e ∈ Finset.univ.filter (fun e : Fin (E.nInt h.1 h.2 j) =>
                  (E.edgeEnd h.1 h.2 j e).1 = u ∨ (E.edgeEnd h.1 h.2 j e).2 = u), E.edgeW h.1 h.2 j e) +
               (∑ i ∈ Finset.univ.filter (fun i : Fin (E.actLeaf h.1).card => E.leafIdx h.1 h.2 j i = u),
                  max (E.leafW h.1 j i) E.w_min))) ≤
          ∑ h : {h : Fin E.numHost // E.hubPres h = true}, ∑ j : Fin M_ch,
            ((2 * Nat.log 2 (K_anc + K_seam + K_rel) + 3) * (∑ i : Fin (E.actLeaf h.1).card, E.leafW h.1 j i) +
              6 * (K_anc + K_seam + K_rel) * E.w_min) := by
        refine Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun j _ => ?_
        have hTot := (p9_tree (E.actLeaf h.1).card (E.actLeaf_card_pos h.1 h.2) (E.leafW h.1 j) E.w_min E.hwm).hTotAr
        have hCardLe : (E.actLeaf h.1).card ≤ K_anc + K_seam + K_rel :=
          (Finset.card_le_univ _).trans (by simp)
        have hLogLe : Nat.log 2 (E.actLeaf h.1).card ≤ Nat.log 2 (K_anc + K_seam + K_rel) :=
          Nat.log_mono_right hCardLe
        exact le_trans hTot (Nat.add_le_add
          (Nat.mul_le_mul_right _ (by omega))
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 hCardLe)))
      refine le_trans hStep1 ?_
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, ← Finset.mul_sum]
      apply Nat.add_le_add
      · apply Nat.mul_le_mul_left
        have hSubHost : (∑ h : {h : Fin E.numHost // E.hubPres h = true},
            ∑ j : Fin M_ch, ∑ i : Fin (E.actLeaf h.1).card, E.leafW h.1 j i) ≤
            ∑ h : Fin E.numHost, ∑ j : Fin M_ch, ∑ i : Fin (E.actLeaf h).card, E.leafW h j i := by
          have hSubEq : (∑ h : {h : Fin E.numHost // E.hubPres h = true},
              ∑ j : Fin M_ch, ∑ i : Fin (E.actLeaf h.1).card, E.leafW h.1 j i) =
              ∑ h ∈ Finset.univ.filter (fun h : Fin E.numHost => E.hubPres h = true),
                ∑ j : Fin M_ch, ∑ i : Fin (E.actLeaf h).card, E.leafW h j i :=
            (Finset.sum_subtype (Finset.univ.filter fun h : Fin E.numHost => E.hubPres h = true)
              (fun _ => by simp)
              (fun h => ∑ j : Fin M_ch, ∑ i : Fin (E.actLeaf h).card, E.leafW h j i)).symm
          rw [hSubEq]
          exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
        refine le_trans hSubHost ?_
        simp_rw [E.leafW_sum_eq, Finset.sum_add_distrib]
        have hA : (∑ h : Fin E.numHost, ∑ j : Fin M_ch,
            ∑ a ∈ Finset.univ.filter (fun a => E.ancPres h a = true), E.ancChunkW h a j) =
            ∑ h : Fin E.numHost, ∑ a ∈ Finset.univ.filter (fun a => E.ancPres h a = true),
              ∑ j : Fin M_ch, E.ancChunkW h a j :=
          Finset.sum_congr rfl fun h _ => Finset.sum_comm
        have hS : (∑ h : Fin E.numHost, ∑ j : Fin M_ch,
            ∑ r ∈ Finset.univ.filter (fun r => E.seamPres h r = true), E.seamChunkW h r j) =
            ∑ h : Fin E.numHost, ∑ r ∈ Finset.univ.filter (fun r => E.seamPres h r = true),
              ∑ j : Fin M_ch, E.seamChunkW h r j :=
          Finset.sum_congr rfl fun h _ => Finset.sum_comm
        have hR : (∑ h : Fin E.numHost, ∑ j : Fin M_ch,
            ∑ q ∈ Finset.univ.filter (fun q => E.hubRelPres h q = true), E.hubRelW h q j) =
            ∑ h : Fin E.numHost, ∑ q ∈ Finset.univ.filter (fun q => E.hubRelPres h q = true),
              ∑ j : Fin M_ch, E.hubRelW h q j :=
          Finset.sum_congr rfl fun h _ => Finset.sum_comm
        rw [hA, hS, hR]
      · have hCardEq : (Finset.univ : Finset {h : Fin E.numHost // E.hubPres h = true}).card =
            (Finset.univ.filter fun h : Fin E.numHost => E.hubPres h = true).card := by
          rw [Finset.card_univ, Fintype.card_subtype]
        rw [hCardEq]; exact le_of_eq (by ring)
    -- Bound `∑ v ∈ passSet, outDeg v`
    have hPassSum : (∑ v ∈ passSet, N.outDeg v) ≤
        (∑ ρ : Fin E.nRelays, (E.relLen ρ - 1)) * M_ch * (2 * E.w_min) := by
      have hEach : ∀ v ∈ passSet, N.outDeg v = 2 * E.w_min := by
        intro v hv
        rcases (Finset.mem_filter.mp hv).2 with ⟨j, p, hsp', hp⟩
        rw [(hVertSpec v).2.1, hsp']
        have hec0 : E.extCnt (N.outSlot v).1 (E.passSlot j p) = 0 := by
          dsimp only [P9Env.extCnt]; rw [E.cellSlot_at_pass _ j p hp]
        rw [hec0, zero_add, (E.pass_ends_props _ j p hp).2.2.2.2.1]
      rw [Finset.sum_congr rfl hEach, Finset.sum_const, smul_eq_mul]
      apply Nat.mul_le_mul_right
      let PassIdx := (Σ ρ : Fin E.nRelays, Fin (E.relLen ρ - 1)) × Fin M_ch
      have hCard : passSet.card = Fintype.card PassIdx := by
        symm
        rw [← Finset.card_univ]
        refine Finset.card_bij (fun (idx : PassIdx) _ =>
            let ρ := idx.1.1
            let t : Fin (E.relLen ρ + 1) := ⟨idx.1.2.1 + 1, by have := idx.1.2.2; dsimp only [ρ]; omega⟩
            let nt := E.relNode ρ t
            have ht0 : 0 < t.1 := Nat.succ_pos _
            have htL : t.1 < E.relLen ρ := by have := idx.1.2.2; have := E.hRelPos ρ; dsimp only [ρ, t]; omega
            have hp : E.passPres nt.1 nt.2.2 = true := (E.hRelPassSpec ρ t ht0 htL).1
            Classical.choose (N.hSome nt.1 (E.passSlot idx.2 nt.2.2)
              (by dsimp only [occ]; rw [E.cellSlot_at_pass nt.1 idx.2 nt.2.2 hp]; rfl))) ?_ ?_ ?_
        · intro idx _
          let ρ := idx.1.1
          let t : Fin (E.relLen ρ + 1) := ⟨idx.1.2.1 + 1, by have := idx.1.2.2; dsimp only [ρ]; omega⟩
          let nt := E.relNode ρ t
          have ht0 : 0 < t.1 := Nat.succ_pos _
          have htL : t.1 < E.relLen ρ := by have := idx.1.2.2; have := E.hRelPos ρ; dsimp only [ρ, t]; omega
          have hp : E.passPres nt.1 nt.2.2 = true := (E.hRelPassSpec ρ t ht0 htL).1
          have hEx := N.hSome nt.1 (E.passSlot idx.2 nt.2.2)
            (by dsimp only [occ]; rw [E.cellSlot_at_pass nt.1 idx.2 nt.2.2 hp]; rfl)
          let v := Classical.choose hEx
          have hsp := Classical.choose_spec hEx
          have hfrz : N.outFrozen v = false := by
            rw [hsp.2.1]; dsimp only [P9Env.isFrz]; rw [E.cellSlot_at_pass nt.1 idx.2 nt.2.2 hp]
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfrz⟩, ?_⟩
          have h1 : (N.outSlot v).1 = nt.1 := congrArg Prod.fst hsp.1
          have h2 : (N.outSlot v).2 = E.passSlot idx.2 nt.2.2 := congrArg Prod.snd hsp.1
          exact ⟨idx.2, nt.2.2, h2, h1.symm ▸ hp⟩
        · intro idx₁ _ idx₂ _ heq
          rcases idx₁ with ⟨⟨ρ₁, t₁⟩, j₁⟩
          rcases idx₂ with ⟨⟨ρ₂, t₂⟩, j₂⟩
          have ht₁L : t₁.1 + 1 < E.relLen ρ₁ := by have := t₁.2; have := E.hRelPos ρ₁; omega
          have ht₂L : t₂.1 + 1 < E.relLen ρ₂ := by have := t₂.2; have := E.hRelPos ρ₂; omega
          let nt₁ := E.relNode ρ₁ ⟨t₁.1 + 1, Nat.lt_succ_of_lt ht₁L⟩
          let nt₂ := E.relNode ρ₂ ⟨t₂.1 + 1, Nat.lt_succ_of_lt ht₂L⟩
          have hp₁ : E.passPres nt₁.1 nt₁.2.2 = true := (E.hRelPassSpec ρ₁ _ (Nat.succ_pos _) ht₁L).1
          have hp₂ : E.passPres nt₂.1 nt₂.2.2 = true := (E.hRelPassSpec ρ₂ _ (Nat.succ_pos _) ht₂L).1
          have hsp₁ := (Classical.choose_spec (N.hSome nt₁.1 (E.passSlot j₁ nt₁.2.2)
            (by dsimp only [occ]; rw [E.cellSlot_at_pass nt₁.1 j₁ nt₁.2.2 hp₁]; rfl))).1
          have hsp₂ := (Classical.choose_spec (N.hSome nt₂.1 (E.passSlot j₂ nt₂.2.2)
            (by dsimp only [occ]; rw [E.cellSlot_at_pass nt₂.1 j₂ nt₂.2.2 hp₂]; rfl))).1
          rw [heq] at hsp₁
          have hSlotEq : (nt₁.1, E.passSlot j₁ nt₁.2.2) = (nt₂.1, E.passSlot j₂ nt₂.2.2) := hsp₁.symm.trans hsp₂
          have hHostEq : nt₁.1 = nt₂.1 := congrArg (fun x : Fin E.numHost × Fin D_c => x.1) hSlotEq
          have hsEq : E.passSlot j₁ nt₁.2.2 = E.passSlot j₂ nt₂.2.2 := congrArg Prod.snd hSlotEq
          have hjEq : j₁ = j₂ := by
            have hv := congrArg Fin.val hsEq
            simp only [passSlot, p9_relSlot, ↓reduceIte, p9_chunkBase] at hv
            apply Fin.ext
            have hPos : 0 < E.blk := E.blk_pos
            have h1lt : 2 * (K_anc + K_seam + K_rel) + nt₁.2.2.1 < E.blk := by have := nt₁.2.2.2; dsimp only [blk]; omega
            have h2lt : 2 * (K_anc + K_seam + K_rel) + nt₂.2.2.1 < E.blk := by have := nt₂.2.2.2; dsimp only [blk]; omega
            have hSub : j₁.1 * E.blk + (2 * (K_anc + K_seam + K_rel) + nt₁.2.2.1) =
                j₂.1 * E.blk + (2 * (K_anc + K_seam + K_rel) + nt₂.2.2.1) := by dsimp only [blk]; omega
            have hDiv := congrArg (· / E.blk) hSub
            rw [Nat.add_comm (j₁.1 * _), Nat.add_mul_div_right _ _ hPos, Nat.div_eq_of_lt h1lt, zero_add,
                Nat.add_comm (j₂.1 * _), Nat.add_mul_div_right _ _ hPos, Nat.div_eq_of_lt h2lt, zero_add] at hDiv
            exact hDiv
          subst hjEq
          have hpEq : nt₁.2.2 = nt₂.2.2 := (E.relSlot_inj j₁ hsEq).2
          have hb₁ : nt₁.2.1 = true := E.hRelMidTrue ρ₁ _ (Nat.succ_pos _) ht₁L
          have hb₂ : nt₂.2.1 = true := E.hRelMidTrue ρ₂ _ (Nat.succ_pos _) ht₂L
          have hNodeEq : nt₁ = nt₂ := Prod.ext hHostEq (Prod.ext (hb₁.trans hb₂.symm) hpEq)
          have hInj := E.hRelInj ρ₁ _ ρ₂ _ hNodeEq
          have hρEq : ρ₁ = ρ₂ := hInj.1
          subst hρEq
          have htEq : t₁ = t₂ := Fin.ext (by have := hInj.2; dsimp only at this; omega)
          subst htEq; rfl
        · intro v hv
          rcases (Finset.mem_filter.mp hv).2 with ⟨j, p, hsp', hp⟩
          rcases E.hPassCov (N.outSlot v).1 p hp with ⟨ρ, t, ht0, htL, hnt⟩
          let t' : Fin (E.relLen ρ - 1) := ⟨t.1 - 1, by omega⟩
          refine ⟨(⟨ρ, t'⟩, j), Finset.mem_univ _, ?_⟩
          have htEq : (⟨t'.1 + 1, by have := t'.2; omega⟩ : Fin (E.relLen ρ + 1)) = t :=
            Fin.ext (by dsimp only [t']; omega)
          have hnt' : E.relNode ρ ⟨t'.1 + 1, by have := t'.2; omega⟩ = ((N.outSlot v).1, true, p) := by
            rw [htEq]; exact hnt
          have hsp := (Classical.choose_spec (N.hSome (E.relNode ρ ⟨t'.1 + 1, by have := t'.2; omega⟩).1
            (E.passSlot j (E.relNode ρ ⟨t'.1 + 1, by have := t'.2; omega⟩).2.2)
            (by
              have ht0' : 0 < (⟨t'.1 + 1, by have := t'.2; omega⟩ : Fin (E.relLen ρ + 1)).1 := Nat.succ_pos _
              have htL' : (⟨t'.1 + 1, by have := t'.2; omega⟩ : Fin (E.relLen ρ + 1)).1 < E.relLen ρ := by
                dsimp only [t']; omega
              have hp' := (E.hRelPassSpec ρ _ ht0' htL').1
              dsimp only [occ]; rw [E.cellSlot_at_pass _ j _ hp']; rfl))).1
          apply N.hSlotInj
          rw [hsp, hnt']; exact Prod.ext rfl hsp'.symm
      rw [hCard]
      simp only [PassIdx, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin]
      exact le_refl _
    omega

end P9Env

/-! ### Section 5: `evalSym` Roundtrip, 4-Way Edge Bijection, and Contraction Identity -/

private lemma p9_count_ofFn_decide {n : ℕ} (S : Finset (Fin n)) :
    (List.ofFn fun i : Fin n => decide (i ∈ S)).count true = S.card := by
  rw [List.ofFn_eq_map, List.count_eq_length_filter, List.filter_map, List.length_map]
  have hEq : ((List.finRange n).filter ((fun x => x == true) ∘ fun i => decide (i ∈ S))) =
      ((List.finRange n).filter (fun i => decide (i ∈ S))) := by
    congr 1; funext i; simp
  rw [hEq]
  have hnd : ((List.finRange n).filter (fun i => decide (i ∈ S))).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext i
  simp

private lemma p9_sigmaFin_sum_bijective {n : ℕ} (S : Finset (Fin n)) (w : Fin n → ℕ) :
    Function.Bijective (fun x : Σ e : {e : Fin n // e ∈ S}, Fin (w e.1) =>
      (⟨(∑ e' ∈ S.filter (fun e' => e'.1 < x.1.1.1), w e') + x.2.1, by
        have hSub : insert x.1.1 (S.filter fun e' => e'.1 < x.1.1.1) ⊆ S := by
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact x.1.2
          · exact (Finset.mem_filter.mp hy').1
        have hNotMem : x.1.1 ∉ S.filter (fun e' => e'.1 < x.1.1.1) := by simp
        have hSumLe := Finset.sum_le_sum_of_subset hSub (f := w)
        rw [Finset.sum_insert hNotMem] at hSumLe
        have := x.2.2; omega⟩ : Fin (∑ e' ∈ S, w e'))) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · intro x₁ x₂ heq
    have hv := congrArg Fin.val heq
    dsimp only at hv
    have hlt_contra : ∀ (a b : Σ e : {e : Fin n // e ∈ S}, Fin (w e.1)),
        a.1.1.1 < b.1.1.1 →
        (∑ e' ∈ S.filter (fun e' => e'.1 < a.1.1.1), w e') + a.2.1 <
        (∑ e' ∈ S.filter (fun e' => e'.1 < b.1.1.1), w e') + b.2.1 := by
      intro a b hlt
      have hSub : insert a.1.1 (S.filter fun e' => e'.1 < a.1.1.1) ⊆ S.filter (fun e' => e'.1 < b.1.1.1) := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact Finset.mem_filter.mpr ⟨a.1.2, hlt⟩
        · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy').1, lt_trans (Finset.mem_filter.mp hy').2 hlt⟩
      have hNotMem : a.1.1 ∉ S.filter (fun e' => e'.1 < a.1.1.1) := by simp
      have hLe := Finset.sum_le_sum_of_subset hSub (f := w)
      rw [Finset.sum_insert hNotMem] at hLe
      have := a.2.2; omega
    have h1Eq : x₁.1 = x₂.1 := by
      rcases lt_trichotomy x₁.1.1.1 x₂.1.1.1 with h | h | h
      · exact absurd hv (ne_of_lt (hlt_contra x₁ x₂ h))
      · exact Subtype.ext (Fin.ext h)
      · exact absurd hv.symm (ne_of_lt (hlt_contra x₂ x₁ h))
    rcases x₁ with ⟨e₁, p₁⟩; rcases x₂ with ⟨e₂, p₂⟩
    dsimp only at h1Eq hv; subst h1Eq
    have hp : p₁ = p₂ := Fin.ext (by omega)
    subst hp; rfl
  · rw [Fintype.card_sigma, Fintype.card_fin]
    simp only [Fintype.card_fin]
    exact (Finset.sum_attach S w)

namespace P9Env

variable {D_c M_ch K_anc K_seam K_rel C_D : ℕ}
  {hM : 1 ≤ M_ch} {hKanc : 1 ≤ K_anc} {hCD : 1 ≤ C_D}
  {hDc : K_anc + M_ch * (2 * (K_anc + K_seam + K_rel) + K_rel) ≤ D_c}

private lemma evalSym_tree (K : Type) [Field K]
    (ancEvalSym :
      ∀ (d_out : ℕ) (refDegs : List ℕ), List Bool →
        ((i : Fin refDegs.length) → (Fin (refDegs[i]) → Bool) → K) → (Fin d_out → Bool) → K)
    (hubEvalSym :
      List Bool → ∀ (k : ℕ) (w : Fin k → ℕ), (∀ i : Fin k, Fin (w i) → Bool) → K)
    (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (h : Fin E.numHost) (hh : E.hubPres h = true) (j : Fin M_ch)
    (u : Fin (E.nNodes h hh j)) (d_out : ℕ) (refDegs : List ℕ)
    (refTables : (i : Fin refDegs.length) → (Fin (refDegs[i]) → Bool) → K)
    (bits : Fin d_out → Bool) :
    let mask : List Bool := List.ofFn fun i : Fin (K_anc + K_seam + K_rel) => decide (i ∈ E.actLeaf h)
    let wList : List ℕ := List.ofFn (E.leafW h j)
    let extCSList : List (ℕ × ℕ) := List.ofFn fun i => ((E.leafExt h j i).1.1, (E.leafExt h j i).2.1)
    let auxB : List Bool := false :: true ::
      p9_packTreeAux D_c M_ch (K_anc + K_seam + K_rel) C_D E.w_min (E.col h).1 j.1
        mask wList extCSList u.1 (E.hubAux h j)
    p9_evalSym K D_c M_ch K_anc K_seam K_rel C_D hDc ancEvalSym hubEvalSym
        d_out refDegs auxB refTables bits =
      p9_evalTreeNode hDc hubEvalSym (E.hubAux h j) (E.myColCD h) j (E.actLeaf h)
        (E.actLeaf_card_pos h hh) (E.leafW h j) E.w_min E.hwm (E.leafExtCD h j) u d_out bits := by
  intro mask wList extCSList auxB
  have hCount : mask.count true = (E.actLeaf h).card := p9_count_ofFn_decide (E.actLeaf h)
  have hCol : (E.col h).1 < C_D := lt_of_lt_of_le (E.col h).2 E.hnc
  have hEbd : ∀ p ∈ extCSList, p.1 < C_D ∧ p.2 < D_c := by
    intro p hp
    rcases List.mem_ofFn.mp hp with ⟨i, rfl⟩
    exact ⟨lt_of_lt_of_le (E.leafExt h j i).1.2 E.hnc, (E.leafExt h j i).2.2⟩
  have hU : u.1 < 2 * (K_anc + K_seam + K_rel) := by
    have h1 : u.1 < (p9_tree (E.actLeaf h).card (E.actLeaf_card_pos h hh) (E.leafW h j) E.w_min E.hwm).nNodes := u.2
    have h2 := (p9_tree (E.actLeaf h).card (E.actLeaf_card_pos h hh) (E.leafW h j) E.w_min E.hwm).hnNodes
    have h3 : (E.actLeaf h).card ≤ K_anc + K_seam + K_rel := (Finset.card_le_univ _).trans (by simp)
    omega
  dsimp only [p9_evalSym, auxB]
  rw [p9_treeAux_roundtrip D_c M_ch (K_anc + K_seam + K_rel) C_D E.w_min (E.col h).1 j.1
    mask wList extCSList u.1 (E.hubAux h j) hCol j.2 (by simp [mask])
    (by simp [wList, hCount]) (by simp [extCSList, hCount]) hEbd hU]
  dsimp only
  have hCond : 1 ≤ E.w_min ∧ (E.col h).1 < C_D ∧ j.1 < M_ch ∧ mask.length = K_anc + K_seam + K_rel :=
    ⟨E.hwm, hCol, j.2, by simp [mask]⟩
  rw [dif_pos hCond]
  have hS_eq : (Finset.univ.filter fun i : Fin (K_anc + K_seam + K_rel) =>
      mask[i.1]'(hCond.2.2.2.symm ▸ i.2) = true) = E.actLeaf h := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mask, List.getElem_ofFn, decide_eq_true_eq]
  have hGen : ∀ (S' : Finset (Fin (K_anc + K_seam + K_rel))) (hS : S' = E.actLeaf h),
      (if hk : 1 ≤ S'.card then
        let w' : Fin S'.card → ℕ := fun i => wList.getD i.1 0
        let le' : Fin S'.card → Fin C_D × Fin D_c := fun i =>
          let p := extCSList.getD i.1 (0, 0)
          if hp : p.1 < C_D ∧ p.2 < D_c then (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩)
          else (⟨0, by omega⟩, ⟨0, by have := E.dc_pos; omega⟩)
        if hu : u.1 < p9_nNodes S'.card hk w' E.w_min hCond.1 then
          p9_evalTreeNode hDc hubEvalSym (E.hubAux h j) ⟨(E.col h).1, hCond.2.1⟩ ⟨j.1, hCond.2.2.1⟩
            S' hk w' E.w_min hCond.1 le' ⟨u.1, hu⟩ d_out bits
        else 0
      else 0) =
      p9_evalTreeNode hDc hubEvalSym (E.hubAux h j) (E.myColCD h) j (E.actLeaf h)
        (E.actLeaf_card_pos h hh) (E.leafW h j) E.w_min E.hwm (E.leafExtCD h j) u d_out bits := by
    rintro S' rfl
    rw [dif_pos (E.actLeaf_card_pos h hh)]
    have hwEq : (fun i : Fin (E.actLeaf h).card => wList.getD i.1 0) = E.leafW h j := by
      funext i; dsimp only [wList]
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      simp [i.2]
    have hleEq : (fun i : Fin (E.actLeaf h).card =>
        let p := extCSList.getD i.1 (0, 0)
        if hp : p.1 < C_D ∧ p.2 < D_c then (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩)
        else (⟨0, by omega⟩, ⟨0, by have := E.dc_pos; omega⟩)) = E.leafExtCD h j := by
      funext i; dsimp only [extCSList]
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      simp only [i.2, ↓reduceDIte, Option.getD_some]
      rw [dif_pos ⟨lt_of_lt_of_le (E.leafExt h j i).1.2 E.hnc, (E.leafExt h j i).2.2⟩]
    have hGen2 : ∀ (w' : Fin (E.actLeaf h).card → ℕ) (hw : w' = E.leafW h j)
        (le' : Fin (E.actLeaf h).card → Fin C_D × Fin D_c) (hle : le' = E.leafExtCD h j),
        (if hu : u.1 < p9_nNodes (E.actLeaf h).card (E.actLeaf_card_pos h hh) w' E.w_min hCond.1 then
          p9_evalTreeNode hDc hubEvalSym (E.hubAux h j) ⟨(E.col h).1, hCond.2.1⟩ ⟨j.1, hCond.2.2.1⟩
            (E.actLeaf h) (E.actLeaf_card_pos h hh) w' E.w_min hCond.1 le' ⟨u.1, hu⟩ d_out bits
        else 0) =
        p9_evalTreeNode hDc hubEvalSym (E.hubAux h j) (E.myColCD h) j (E.actLeaf h)
          (E.actLeaf_card_pos h hh) (E.leafW h j) E.w_min E.hwm (E.leafExtCD h j) u d_out bits := by
      rintro w' rfl le' rfl
      rw [dif_pos u.2]
    exact hGen2 _ hwEq _ hleEq
  exact hGen _ hS_eq

private lemma treePref_CD_eq (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (h : Fin E.numHost) (hh : E.hubPres h = true) (j : Fin M_ch)
    (u : Fin (E.nNodes h hh j)) (cs : Fin E.numCols × Fin D_c) :
    (∑ cs' ∈ Finset.univ.filter (fun cs' : Fin C_D × Fin D_c =>
        cs'.1.1 * D_c + cs'.2.1 < cs.1.1 * D_c + cs.2.1),
      p9_treeNbrBW_CD hDc (E.myColCD h) j (E.actLeaf h) (E.actLeaf_card_pos h hh)
        (E.leafW h j) E.w_min E.hwm (E.leafExtCD h j) u cs') =
    (∑ cs' ∈ Finset.univ.filter (fun cs' : Fin E.numCols × Fin D_c =>
        cs'.1.1 * D_c + cs'.2.1 < cs.1.1 * D_c + cs.2.1),
      E.nbrBW h (E.treeSlot h hh j u) cs') := by
  let S_num := Finset.univ.filter (fun cs' : Fin E.numCols × Fin D_c =>
    cs'.1.1 * D_c + cs'.2.1 < cs.1.1 * D_c + cs.2.1)
  let S_CD := Finset.univ.filter (fun cs' : Fin C_D × Fin D_c =>
    cs'.1.1 * D_c + cs'.2.1 < cs.1.1 * D_c + cs.2.1)
  let emb : Fin E.numCols × Fin D_c → Fin C_D × Fin D_c := fun p =>
    (⟨p.1.1, lt_of_lt_of_le p.1.2 E.hnc⟩, p.2)
  have hSub : S_num.image emb ⊆ S_CD := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    simp only [S_num, S_CD, Finset.mem_filter, Finset.mem_univ, true_and, emb] at hp ⊢; exact hp
  rw [← Finset.sum_subset hSub]
  · rw [Finset.sum_image (fun a _ b _ heq => p9_eq_of_CD_eq E.hnc heq)]
    exact Finset.sum_congr rfl fun p _ => (E.nbrBW_at_tree_eq h hh j u p).symm
  · intro x hx hnot
    by_cases hlt : x.1.1 < E.numCols
    · exfalso; apply hnot
      refine Finset.mem_image.mpr ⟨(⟨x.1.1, hlt⟩, x.2), ?_, Prod.ext (Fin.ext rfl) rfl⟩
      simp only [S_num, S_CD, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx
    · exact E.treeNbrBW_CD_zero_ge h hh j u x (Nat.le_of_not_lt hlt)

/-! Canonical vertex and edge lookup helpers on `(E, N)` -/

private noncomputable def vAnc (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (N : P9Net E) (h : Fin E.numHost) (a : Fin K_anc) (ha : E.ancPres h a = true) : Fin N.outNumVerts :=
  Classical.choose (N.hSome h (E.ancSlot a) (by dsimp only [occ]; rw [E.cellSlot_at_anc h a ha]; rfl))

private lemma vAnc_slot (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (N : P9Net E) (h : Fin E.numHost) (a : Fin K_anc) (ha : E.ancPres h a = true) :
    N.outSlot (E.vAnc N h a ha) = (h, E.ancSlot a) :=
  (Classical.choose_spec (N.hSome h (E.ancSlot a) (by dsimp only [occ]; rw [E.cellSlot_at_anc h a ha]; rfl))).1

private noncomputable def vTree (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (N : P9Net E) (h : Fin E.numHost) (hh : E.hubPres h = true) (j : Fin M_ch)
    (u : Fin (E.nNodes h hh j)) : Fin N.outNumVerts :=
  Classical.choose (N.hSome h (E.treeSlot h hh j u) (by dsimp only [occ]; rw [E.cellSlot_at_tree]; rfl))

private lemma vTree_slot (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (N : P9Net E) (h : Fin E.numHost) (hh : E.hubPres h = true) (j : Fin M_ch)
    (u : Fin (E.nNodes h hh j)) :
    N.outSlot (E.vTree N h hh j u) = (h, E.treeSlot h hh j u) :=
  (Classical.choose_spec (N.hSome h (E.treeSlot h hh j u) (by dsimp only [occ]; rw [E.cellSlot_at_tree]; rfl))).1

private noncomputable def vPass (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (N : P9Net E) (h : Fin E.numHost) (j : Fin M_ch) (p : Fin K_rel)
    (hp : E.passPres h p = true) : Fin N.outNumVerts :=
  Classical.choose (N.hSome h (E.passSlot j p) (by dsimp only [occ]; rw [E.cellSlot_at_pass h j p hp]; rfl))

private lemma vPass_slot (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (N : P9Net E) (h : Fin E.numHost) (j : Fin M_ch) (p : Fin K_rel)
    (hp : E.passPres h p = true) :
    N.outSlot (E.vPass N h j p hp) = (h, E.passSlot j p) :=
  (Classical.choose_spec (N.hSome h (E.passSlot j p) (by dsimp only [occ]; rw [E.cellSlot_at_pass h j p hp]; rfl))).1

private lemma relNode_occ (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (ρ : Fin E.nRelays) (j : Fin M_ch) (t : Fin (E.relLen ρ + 1)) :
    let nt := E.relNode ρ t
    E.occ nt.1 (p9_relSlot hDc j nt.2.1 nt.2.2) = true := by
  by_cases htL : t.1 < E.relLen ρ
  · exact (E.relStep_sym ρ j ⟨t.1, htL⟩).2.1
  · have hEq : t = ⟨E.relLen ρ, Nat.lt_succ_self _⟩ := Fin.ext (by dsimp only; have := t.2; omega)
    subst hEq
    have hpos := E.hRelPos ρ
    have hst := (E.relStep_sym ρ j ⟨E.relLen ρ - 1, by omega⟩).2.2.1
    have hLEq : (⟨E.relLen ρ - 1 + 1, Nat.succ_lt_succ (by omega : E.relLen ρ - 1 < E.relLen ρ)⟩ :
        Fin (E.relLen ρ + 1)) = ⟨E.relLen ρ, Nat.lt_succ_self _⟩ := Fin.ext (by dsimp only; omega)
    rw [hLEq] at hst; exact hst

private noncomputable def vRelNode (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (N : P9Net E) (ρ : Fin E.nRelays) (j : Fin M_ch) (t : Fin (E.relLen ρ + 1)) : Fin N.outNumVerts :=
  let nt := E.relNode ρ t
  Classical.choose (N.hSome nt.1 (p9_relSlot hDc j nt.2.1 nt.2.2) (E.relNode_occ ρ j t))

private lemma vRelNode_slot (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (N : P9Net E) (ρ : Fin E.nRelays) (j : Fin M_ch) (t : Fin (E.relLen ρ + 1)) :
    let nt := E.relNode ρ t
    N.outSlot (E.vRelNode N ρ j t) = (nt.1, p9_relSlot hDc j nt.2.1 nt.2.2) :=
  (Classical.choose_spec (N.hSome _ _ (E.relNode_occ ρ j t))).1

/-- Canonical global edge connecting `v₁ ≠ v₂` at bundle offset `off`. -/
private noncomputable def edgeOf (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (N : P9Net E) (v₁ v₂ : Fin N.outNumVerts) (hne : v₁ ≠ v₂)
    (hadj : (N.outSlot v₂).1 = (N.outSlot v₁).1 ∨ E.adj (N.outSlot v₁).1 (N.outSlot v₂).1 = true)
    (off : ℕ)
    (hoff : off < E.nbrBW (N.outSlot v₁).1 (N.outSlot v₁).2 (E.col (N.outSlot v₂).1, (N.outSlot v₂).2)) :
    Fin N.outNumIntEdges :=
  Classical.choose ((N.hPair (N.outSlot v₁).1 (N.outSlot v₁).2 v₁ (E.col (N.outSlot v₂).1)
    (N.outSlot v₂).2 (N.outSlot v₂).1 v₂ rfl hadj rfl rfl hne.symm).2 off hoff)

private lemma edgeOf_spec (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (N : P9Net E) (v₁ v₂ : Fin N.outNumVerts) (hne : v₁ ≠ v₂)
    (hadj : (N.outSlot v₂).1 = (N.outSlot v₁).1 ∨ E.adj (N.outSlot v₁).1 (N.outSlot v₂).1 = true)
    (off : ℕ)
    (hoff : off < E.nbrBW (N.outSlot v₁).1 (N.outSlot v₁).2 (E.col (N.outSlot v₂).1, (N.outSlot v₂).2)) :
    let e := E.edgeOf N v₁ v₂ hne hadj off hoff
    (∃ (pv₁ : Fin (N.outDeg v₁)) (pv₂ : Fin (N.outDeg v₂)),
      pv₁.1 = E.extCnt (N.outSlot v₁).1 (N.outSlot v₁).2 +
        (∑ cs' ∈ Finset.univ.filter (fun cs' : Fin E.numCols × Fin D_c =>
          cs'.1.1 * D_c + cs'.2.1 < (E.col (N.outSlot v₂).1).1 * D_c + (N.outSlot v₂).2.1),
          E.nbrBW (N.outSlot v₁).1 (N.outSlot v₁).2 cs') + off ∧
      pv₂.1 = E.extCnt (N.outSlot v₂).1 (N.outSlot v₂).2 +
        (∑ cs' ∈ Finset.univ.filter (fun cs' : Fin E.numCols × Fin D_c =>
          cs'.1.1 * D_c + cs'.2.1 < (E.col (N.outSlot v₁).1).1 * D_c + (N.outSlot v₁).2.1),
          E.nbrBW (N.outSlot v₂).1 (N.outSlot v₂).2 cs') + off ∧
      N.outWire v₁ pv₁ = Sum.inl e ∧ N.outWire v₂ pv₂ = Sum.inl e) ∧
    (v₁.1 < v₂.1 → (N.edgeEquiv e).1 = (v₁, v₂) ∧ (N.edgeEquiv e).2.1 = off) ∧
    (v₂.1 < v₁.1 → (N.edgeEquiv e).1 = (v₂, v₁) ∧ (N.edgeEquiv e).2.1 = off) := by
  have hsp := Classical.choose_spec ((N.hPair (N.outSlot v₁).1 (N.outSlot v₁).2 v₁
    (E.col (N.outSlot v₂).1) (N.outSlot v₂).2 (N.outSlot v₂).1 v₂ rfl hadj rfl rfl hne.symm).2 off hoff)
  rcases hsp with ⟨pv₁, pv₂, h1, h2, h3, h4, h5, h6⟩
  exact ⟨⟨pv₁, pv₂, h1, h2, h3, h4⟩, h5, h6⟩

private lemma edgeOf_eq_iff (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (N : P9Net E) {v₁ v₂ w₁ w₂ : Fin N.outNumVerts}
    {hne1 : v₁ ≠ v₂} {hne2 : w₁ ≠ w₂}
    {ha1 : (N.outSlot v₂).1 = (N.outSlot v₁).1 ∨ E.adj (N.outSlot v₁).1 (N.outSlot v₂).1 = true}
    {ha2 : (N.outSlot w₂).1 = (N.outSlot w₁).1 ∨ E.adj (N.outSlot w₁).1 (N.outSlot w₂).1 = true}
    {off1 off2 : ℕ}
    {ho1 : off1 < E.nbrBW (N.outSlot v₁).1 (N.outSlot v₁).2 (E.col (N.outSlot v₂).1, (N.outSlot v₂).2)}
    {ho2 : off2 < E.nbrBW (N.outSlot w₁).1 (N.outSlot w₁).2 (E.col (N.outSlot w₂).1, (N.outSlot w₂).2)} :
    E.edgeOf N v₁ v₂ hne1 ha1 off1 ho1 = E.edgeOf N w₁ w₂ hne2 ha2 off2 ho2 ↔
      ((v₁ = w₁ ∧ v₂ = w₂) ∨ (v₁ = w₂ ∧ v₂ = w₁)) ∧ off1 = off2 := by
  have hs1 := E.edgeOf_spec N v₁ v₂ hne1 ha1 off1 ho1
  have hs2 := E.edgeOf_spec N w₁ w₂ hne2 ha2 off2 ho2
  have h1ne : v₁.1 < v₂.1 ∨ v₂.1 < v₁.1 := Nat.lt_or_gt_of_ne (fun h => hne1 (Fin.ext h))
  have h2ne : w₁.1 < w₂.1 ∨ w₂.1 < w₁.1 := Nat.lt_or_gt_of_ne (fun h => hne2 (Fin.ext h))
  constructor
  · intro heq
    have hEqE := congrArg N.edgeEquiv heq
    have h1st := congrArg Sigma.fst hEqE
    have h2nd : (N.edgeEquiv (E.edgeOf N v₁ v₂ hne1 ha1 off1 ho1)).2.1 =
        (N.edgeEquiv (E.edgeOf N w₁ w₂ hne2 ha2 off2 ho2)).2.1 := by rw [heq]
    rcases h1ne with hv | hv <;> rcases h2ne with hw | hw
    · rw [(hs1.2.1 hv).1, (hs2.2.1 hw).1] at h1st
      rw [(hs1.2.1 hv).2, (hs2.2.1 hw).2] at h2nd
      exact ⟨Or.inl (Prod.mk.inj h1st), h2nd⟩
    · rw [(hs1.2.1 hv).1, (hs2.2.2 hw).1] at h1st
      rw [(hs1.2.1 hv).2, (hs2.2.2 hw).2] at h2nd
      exact ⟨Or.inr (Prod.mk.inj h1st), h2nd⟩
    · rw [(hs1.2.2 hv).1, (hs2.2.1 hw).1] at h1st
      rw [(hs1.2.2 hv).2, (hs2.2.1 hw).2] at h2nd
      have hp := Prod.mk.inj h1st
      exact ⟨Or.inr ⟨hp.2, hp.1⟩, h2nd⟩
    · rw [(hs1.2.2 hv).1, (hs2.2.2 hw).1] at h1st
      rw [(hs1.2.2 hv).2, (hs2.2.2 hw).2] at h2nd
      have hp := Prod.mk.inj h1st
      exact ⟨Or.inl ⟨hp.2, hp.1⟩, h2nd⟩
  · rintro ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), rfl⟩
    · apply N.edgeEquiv.injective
      have hExt : ∀ {α : Type} {f : α → ℕ} {x y : Σ a : α, Fin (f a)},
          x.1 = y.1 → x.2.1 = y.2.1 → x = y := by
        rintro α f ⟨a, i⟩ ⟨b, j⟩ h1 h2; dsimp only at h1 h2; subst h1
        exact congrArg (Sigma.mk a) (Fin.ext h2)
      rcases h1ne with hv | hv
      · exact hExt ((hs1.2.1 hv).1.trans (hs2.2.1 hv).1.symm) ((hs1.2.1 hv).2.trans (hs2.2.1 hv).2.symm)
      · exact hExt ((hs1.2.2 hv).1.trans (hs2.2.2 hv).1.symm) ((hs1.2.2 hv).2.trans (hs2.2.2 hv).2.symm)
    · apply N.edgeEquiv.injective
      have hExt : ∀ {α : Type} {f : α → ℕ} {x y : Σ a : α, Fin (f a)},
          x.1 = y.1 → x.2.1 = y.2.1 → x = y := by
        rintro α f ⟨a, i⟩ ⟨b, j⟩ h1 h2; dsimp only at h1 h2; subst h1
        exact congrArg (Sigma.mk a) (Fin.ext h2)
      rcases h1ne with hv | hv
      · exact hExt ((hs1.2.1 hv).1.trans (hs2.2.2 hv).1.symm) ((hs1.2.1 hv).2.trans (hs2.2.2 hv).2.symm)
      · exact hExt ((hs1.2.2 hv).1.trans (hs2.2.1 hv).1.symm) ((hs1.2.2 hv).2.trans (hs2.2.1 hv).2.symm)

/-! 4-Way Edge Bijection `(AncEdge ⊕ SeamEdge ⊕ RelStepEdge ⊕ TreeEdge) ≃ Fin N.outNumIntEdges` -/

private abbrev AncEdge (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc) :=
  Σ p : (Fin E.numHost × Fin K_anc) × Fin M_ch,
    Fin (if E.ancPres p.1.1 p.1.2 = true then max (E.ancChunkW p.1.1 p.1.2 p.2) E.w_min else 0)

private abbrev SeamEdge (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc) :=
  Σ p : Fin E.nSeams × Fin M_ch, Fin (max (E.seamW p.1 p.2) E.w_min)

private abbrev RelStepEdge (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc) :=
  Σ _p : (Σ ρ : Fin E.nRelays, Fin (E.relLen ρ)) × Fin M_ch, Fin E.w_min

private abbrev TreeEdge (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc) :=
  Σ p : (Σ (h : {h : Fin E.numHost // E.hubPres h = true}) (j : Fin M_ch), Fin (E.nInt h.1 h.2 j)),
    Fin (E.edgeW p.1.1 p.1.2 p.2.1 p.2.2)

private lemma ancEdge_pres {E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc}
    (x : E.AncEdge) : E.ancPres x.1.1.1 x.1.1.2 = true := by
  by_contra hno
  have h0 : x.2.1 < 0 := lt_of_lt_of_eq x.2.2 (if_neg hno)
  exact Nat.not_lt_zero _ h0

private noncomputable def edgeAnc (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (N : P9Net E) (x : E.AncEdge) : Fin N.outNumIntEdges :=
  let h := x.1.1.1
  let a := x.1.1.2
  let j := x.1.2
  have ha : E.ancPres h a = true := ancEdge_pres x
  have hh : E.hubPres h = true := E.hAncHub h a ha
  let idx := E.leafIdxOf h ⟨a.1, by have := a.2; omega⟩ (E.mem_actLeaf_anc h a ha)
  let v₁ := E.vAnc N h a ha
  let v₂ := E.vTree N h hh j (E.leafIdx h hh j idx)
  have hne : v₁ ≠ v₂ := by
    intro heq
    have hs := congrArg (fun v => (N.outSlot v).2.1) heq
    rw [E.vAnc_slot, E.vTree_slot] at hs
    dsimp only [ancSlot, treeSlot, p9_chunkBase] at hs
    have := a.2; omega
  have hadj : (N.outSlot v₂).1 = (N.outSlot v₁).1 ∨ E.adj (N.outSlot v₁).1 (N.outSlot v₂).1 = true := by
    rw [E.vAnc_slot, E.vTree_slot]; exact Or.inl rfl
  have hbw : E.nbrBW (N.outSlot v₁).1 (N.outSlot v₁).2 (E.col (N.outSlot v₂).1, (N.outSlot v₂).2) =
      max (E.ancChunkW h a j) E.w_min := by
    rw [E.vAnc_slot, E.vTree_slot]; dsimp only [P9Env.nbrBW]
    rw [E.cellSlot_at_anc h a ha]; dsimp only
    have hSlotEq : (E.treeSlot h hh j (E.leafIdx h hh j idx)).1 =
        p9_chunkBase K_anc (K_anc + K_seam + K_rel) K_rel j + a.1 := E.treeSlot_leafIdxOf h hh j _ _
    have hcond : E.col h = E.col h ∧ ∃ j' : Fin M_ch,
        (E.treeSlot h hh j (E.leafIdx h hh j idx)).1 =
          p9_chunkBase K_anc (K_anc + K_seam + K_rel) K_rel j' + a.1 := ⟨rfl, ⟨j, hSlotEq⟩⟩
    rw [dif_pos hcond]
    have hjEq : Classical.choose hcond.2 = j := by
      have hsp := Classical.choose_spec hcond.2
      have hcb : p9_chunkBase K_anc (K_anc + K_seam + K_rel) K_rel (Classical.choose hcond.2) =
          p9_chunkBase K_anc (K_anc + K_seam + K_rel) K_rel j := by omega
      exact p9_chunkBase_injective E.blk_pos hcb
    rw [hjEq]
  have hoff : x.2.1 < E.nbrBW (N.outSlot v₁).1 (N.outSlot v₁).2 (E.col (N.outSlot v₂).1, (N.outSlot v₂).2) :=
    lt_of_lt_of_eq x.2.2 ((if_pos ha).trans hbw.symm)
  E.edgeOf N v₁ v₂ hne hadj x.2.1 hoff

private noncomputable def edgeSeam (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (N : P9Net E) (x : E.SeamEdge) : Fin N.outNumIntEdges :=
  let e := x.1.1
  let j := x.1.2
  let p₁ := (E.seamEnd e).1
  let p₂ := (E.seamEnd e).2
  have hsp := E.hSeamSpec e
  have hh₁ : E.hubPres p₁.1 = true := E.hSeamHub p₁.1 p₁.2 hsp.2.1
  have hh₂ : E.hubPres p₂.1 = true := E.hSeamHub p₂.1 p₂.2 hsp.2.2.1
  let idx₁ := E.leafIdxOf p₁.1 ⟨K_anc + p₁.2.1, by have := p₁.2.2; omega⟩ (E.mem_actLeaf_seam p₁.1 p₁.2 hsp.2.1)
  let idx₂ := E.leafIdxOf p₂.1 ⟨K_anc + p₂.2.1, by have := p₂.2.2; omega⟩ (E.mem_actLeaf_seam p₂.1 p₂.2 hsp.2.2.1)
  let v₁ := E.vTree N p₁.1 hh₁ j (E.leafIdx p₁.1 hh₁ j idx₁)
  let v₂ := E.vTree N p₂.1 hh₂ j (E.leafIdx p₂.1 hh₂ j idx₂)
  have hne : v₁ ≠ v₂ := by
    intro heq
    have hHost : p₁.1 = p₂.1 := by
      have := congrArg (fun v => (N.outSlot v).1) heq
      rw [E.vTree_slot, E.vTree_slot] at this; exact this
    have ha := hsp.1; rw [hHost, E.hadj_irref] at ha; exact absurd ha (by decide)
  have hadj : (N.outSlot v₂).1 = (N.outSlot v₁).1 ∨ E.adj (N.outSlot v₁).1 (N.outSlot v₂).1 = true := by
    rw [E.vTree_slot, E.vTree_slot]; exact Or.inr hsp.1
  have hbw : E.nbrBW (N.outSlot v₁).1 (N.outSlot v₁).2 (E.col (N.outSlot v₂).1, (N.outSlot v₂).2) =
      max (E.seamW e j) E.w_min := by
    rw [E.vTree_slot, E.vTree_slot]
    have hSlot₂ : E.treeSlot p₂.1 hh₂ j (E.leafIdx p₂.1 hh₂ j idx₂) = E.seamSlot j p₂.2 := by
      apply Fin.ext; rw [E.treeSlot_leafIdxOf]; dsimp only [seamSlot]; omega
    have hExt₁ : E.leafExt p₁.1 j idx₁ = (E.col p₂.1, E.seamSlot j p₂.2) := by
      rw [E.leafExt_seam p₁.1 j p₁.2 hsp.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1]
    have hW₁ : E.leafW p₁.1 j idx₁ = E.seamW e j := by
      rw [E.leafW_seam p₁.1 j p₁.2 hsp.2.1]; exact (hsp.2.2.2.2.2.2.2 j).1
    rw [hSlot₂, ← hExt₁, E.treeNbrBW_at_leaf, hW₁]
  E.edgeOf N v₁ v₂ hne hadj x.2.1 (lt_of_lt_of_eq x.2.2 hbw.symm)

private noncomputable def edgeRelStep (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (N : P9Net E) (x : E.RelStepEdge) : Fin N.outNumIntEdges :=
  let ρ := x.1.1.1
  let t := x.1.1.2
  let j := x.1.2
  let v₁ := E.vRelNode N ρ j ⟨t.1, Nat.lt_succ_of_lt t.2⟩
  let v₂ := E.vRelNode N ρ j ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩
  have hst := E.relStep_sym ρ j t
  have hne : v₁ ≠ v₂ := by
    intro heq
    have hHost : (E.relNode ρ ⟨t.1, Nat.lt_succ_of_lt t.2⟩).1 =
        (E.relNode ρ ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩).1 := by
      have := congrArg (fun v => (N.outSlot v).1) heq
      rw [E.vRelNode_slot, E.vRelNode_slot] at this; exact this
    have ha := hst.1; rw [hHost, E.hadj_irref] at ha; exact absurd ha (by decide)
  have hadj : (N.outSlot v₂).1 = (N.outSlot v₁).1 ∨ E.adj (N.outSlot v₁).1 (N.outSlot v₂).1 = true := by
    rw [E.vRelNode_slot, E.vRelNode_slot]; exact Or.inr hst.1
  have hbw : E.nbrBW (N.outSlot v₁).1 (N.outSlot v₁).2 (E.col (N.outSlot v₂).1, (N.outSlot v₂).2) = E.w_min := by
    rw [E.vRelNode_slot, E.vRelNode_slot]; exact hst.2.2.2.1
  E.edgeOf N v₁ v₂ hne hadj x.2.1 (lt_of_lt_of_eq x.2.2 hbw.symm)

private noncomputable def treeSubOff (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (h : Fin E.numHost) (hh : E.hubPres h = true) (j : Fin M_ch)
    (e_t : Fin (E.nInt h hh j)) : ℕ :=
  let u := (E.edgeEnd h hh j e_t).1
  let v := (E.edgeEnd h hh j e_t).2
  ∑ e' ∈ Finset.univ.filter (fun e' : Fin (E.nInt h hh j) =>
      e'.1 < e_t.1 ∧ (((E.edgeEnd h hh j e').1 = u ∧ (E.edgeEnd h hh j e').2 = v) ∨
                      ((E.edgeEnd h hh j e').2 = u ∧ (E.edgeEnd h hh j e').1 = v))),
    E.edgeW h hh j e'

private noncomputable def edgeTree (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (N : P9Net E) (x : E.TreeEdge) : Fin N.outNumIntEdges :=
  let h := x.1.1.1
  let hh := x.1.1.2
  let j := x.1.2.1
  let e_t := x.1.2.2
  let u := (E.edgeEnd h hh j e_t).1
  let v := (E.edgeEnd h hh j e_t).2
  let v₁ := E.vTree N h hh j u
  let v₂ := E.vTree N h hh j v
  have hNoLoop := (p9_tree (E.actLeaf h).card (E.actLeaf_card_pos h hh) (E.leafW h j) E.w_min E.hwm).hNoLoop e_t
  have hne : v₁ ≠ v₂ := by
    intro heq
    have hs := congrArg (fun w => (N.outSlot w).2) heq
    rw [E.vTree_slot, E.vTree_slot] at hs
    exact hNoLoop (E.treeSlot_injective h hh j hs)
  have hadj : (N.outSlot v₂).1 = (N.outSlot v₁).1 ∨ E.adj (N.outSlot v₁).1 (N.outSlot v₂).1 = true := by
    rw [E.vTree_slot, E.vTree_slot]; exact Or.inl rfl
  have hoff : E.treeSubOff h hh j e_t + x.2.1 <
      E.nbrBW (N.outSlot v₁).1 (N.outSlot v₁).2 (E.col (N.outSlot v₂).1, (N.outSlot v₂).2) := by
    rw [E.vTree_slot, E.vTree_slot, E.treeNbrBW_at_node h hh j u v]
    let S := Finset.univ.filter (fun e' : Fin (E.nInt h hh j) =>
      ((E.edgeEnd h hh j e').1 = u ∧ (E.edgeEnd h hh j e').2 = v) ∨
      ((E.edgeEnd h hh j e').2 = u ∧ (E.edgeEnd h hh j e').1 = v))
    have heMem : e_t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨rfl, rfl⟩⟩
    have hSub : insert e_t (S.filter fun e' => e'.1 < e_t.1) ⊆ S := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact heMem
      · exact (Finset.mem_filter.mp hy').1
    have hFiltEq : Finset.univ.filter (fun e' : Fin (E.nInt h hh j) =>
        e'.1 < e_t.1 ∧ (((E.edgeEnd h hh j e').1 = u ∧ (E.edgeEnd h hh j e').2 = v) ∨
                        ((E.edgeEnd h hh j e').2 = u ∧ (E.edgeEnd h hh j e').1 = v))) =
        S.filter (fun e' => e'.1 < e_t.1) := by
      ext y; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have hNot : e_t ∉ S.filter (fun e' => e'.1 < e_t.1) := by simp
    have hLe := Finset.sum_le_sum_of_subset hSub (f := E.edgeW h hh j)
    rw [Finset.sum_insert hNot] at hLe
    dsimp only [treeSubOff]; rw [hFiltEq]
    have hx2 : x.2.1 < E.edgeW h hh j e_t := x.2.2
    exact Nat.lt_of_lt_of_le (Nat.add_comm _ _ ▸ Nat.add_lt_add_right hx2 _) hLe
  E.edgeOf N v₁ v₂ hne hadj (E.treeSubOff h hh j e_t + x.2.1) hoff

private lemma edgeTree_wires (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (N : P9Net E) (x : E.TreeEdge) :
    ∃ (pv₁ : Fin (N.outDeg (E.vTree N x.1.1.1 x.1.1.2 x.1.2.1 (E.edgeEnd x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2).1)))
      (pv₂ : Fin (N.outDeg (E.vTree N x.1.1.1 x.1.1.2 x.1.2.1 (E.edgeEnd x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2).2))),
      N.outWire _ pv₁ = Sum.inl (E.edgeTree N x) ∧ N.outWire _ pv₂ = Sum.inl (E.edgeTree N x) := by
  dsimp only [edgeTree]
  rcases (E.edgeOf_spec N _ _ _ _ _ _).1 with ⟨pv₁, pv₂, _, _, hw₁, hw₂⟩
  exact ⟨pv₁, pv₂, hw₁, hw₂⟩

private noncomputable def edgeAll (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (N : P9Net E) : E.AncEdge ⊕ E.SeamEdge ⊕ E.RelStepEdge ⊕ E.TreeEdge → Fin N.outNumIntEdges
  | Sum.inl x => E.edgeAnc N x
  | Sum.inr (Sum.inl x) => E.edgeSeam N x
  | Sum.inr (Sum.inr (Sum.inl x)) => E.edgeRelStep N x
  | Sum.inr (Sum.inr (Sum.inr x)) => E.edgeTree N x

private lemma slot_chunk_eq (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    {j₁ j₂ : Fin M_ch} {o₁ o₂ : ℕ} (h1 : o₁ < E.blk) (h2 : o₂ < E.blk)
    (heq : p9_chunkBase K_anc (K_anc + K_seam + K_rel) K_rel j₁ + o₁ =
           p9_chunkBase K_anc (K_anc + K_seam + K_rel) K_rel j₂ + o₂) :
    j₁ = j₂ ∧ o₁ = o₂ := by
  have hSub : j₁.1 * E.blk + o₁ = j₂.1 * E.blk + o₂ := by
    dsimp only [p9_chunkBase, blk] at heq ⊢; omega
  have hDiv := congrArg (· / E.blk) hSub
  rw [Nat.add_comm (j₁.1 * _), Nat.add_mul_div_right _ _ E.blk_pos, Nat.div_eq_of_lt h1, zero_add,
      Nat.add_comm (j₂.1 * _), Nat.add_mul_div_right _ _ E.blk_pos, Nat.div_eq_of_lt h2, zero_add] at hDiv
  have hj : j₁ = j₂ := Fin.ext hDiv
  subst hj; exact ⟨rfl, by omega⟩

private lemma seamSlot_ne_relSlot (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (j₁ : Fin M_ch) (r : Fin K_seam) (j₂ : Fin M_ch) (b : Bool) (q : Fin K_rel) :
    E.seamSlot j₁ r ≠ p9_relSlot hDc j₂ b q := by
  intro heq
  have hv := congrArg Fin.val heq
  cases b <;> simp only [p9_relSlot, ↓reduceIte, Bool.false_eq_true] at hv
  · have h1 : K_anc + r.1 < E.blk := by have := r.2; dsimp only [blk]; omega
    have h2 : (K_anc + K_seam) + q.1 < E.blk := by have := q.2; dsimp only [blk]; omega
    have hSum : p9_chunkBase K_anc (K_anc + K_seam + K_rel) K_rel j₁ + (K_anc + r.1) =
        p9_chunkBase K_anc (K_anc + K_seam + K_rel) K_rel j₂ + ((K_anc + K_seam) + q.1) := by omega
    have hPair := E.slot_chunk_eq h1 h2 hSum
    have := r.2; omega
  · have h1 : K_anc + r.1 < E.blk := by have := r.2; dsimp only [blk]; omega
    have h2 : 2 * (K_anc + K_seam + K_rel) + q.1 < E.blk := by have := q.2; dsimp only [blk]; omega
    have hSum : p9_chunkBase K_anc (K_anc + K_seam + K_rel) K_rel j₁ + (K_anc + r.1) =
        p9_chunkBase K_anc (K_anc + K_seam + K_rel) K_rel j₂ + (2 * (K_anc + K_seam + K_rel) + q.1) := by omega
    have hPair := E.slot_chunk_eq h1 h2 hSum
    have := r.2; omega

private lemma vRelNode_inj (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (N : P9Net E) {ρ₁ ρ₂ : Fin E.nRelays} {j₁ j₂ : Fin M_ch}
    {t₁ : Fin (E.relLen ρ₁ + 1)} {t₂ : Fin (E.relLen ρ₂ + 1)}
    (hv : E.vRelNode N ρ₁ j₁ t₁ = E.vRelNode N ρ₂ j₂ t₂) :
    ρ₁ = ρ₂ ∧ t₁.1 = t₂.1 ∧ j₁ = j₂ := by
  have hs := congrArg N.outSlot hv
  rw [E.vRelNode_slot, E.vRelNode_slot] at hs
  have hHost := congrArg (fun p : Fin E.numHost × Fin D_c => p.1) hs
  have hsVal := congrArg (fun p : Fin E.numHost × Fin D_c => p.2.1) hs
  have hjEq : j₁ = j₂ := by
    let o1 := if (E.relNode ρ₁ t₁).2.1 then 2 * (K_anc + K_seam + K_rel) + (E.relNode ρ₁ t₁).2.2.1
      else (K_anc + K_seam) + (E.relNode ρ₁ t₁).2.2.1
    let o2 := if (E.relNode ρ₂ t₂).2.1 then 2 * (K_anc + K_seam + K_rel) + (E.relNode ρ₂ t₂).2.2.1
      else (K_anc + K_seam) + (E.relNode ρ₂ t₂).2.2.1
    have hlt1 : o1 < E.blk := by
      dsimp only [o1, blk]; cases (E.relNode ρ₁ t₁).2.1 <;>
        (simp only [↓reduceIte, Bool.false_eq_true]; have := (E.relNode ρ₁ t₁).2.2.2; omega)
    have hlt2 : o2 < E.blk := by
      dsimp only [o2, blk]; cases (E.relNode ρ₂ t₂).2.1 <;>
        (simp only [↓reduceIte, Bool.false_eq_true]; have := (E.relNode ρ₂ t₂).2.2.2; omega)
    have hSumEq : p9_chunkBase K_anc (K_anc + K_seam + K_rel) K_rel j₁ + o1 =
        p9_chunkBase K_anc (K_anc + K_seam + K_rel) K_rel j₂ + o2 := by
      dsimp only [o1, o2, p9_relSlot] at hsVal ⊢
      cases hb1 : (E.relNode ρ₁ t₁).2.1 <;> cases hb2 : (E.relNode ρ₂ t₂).2.1 <;>
        (rw [hb1, hb2] at hsVal; simp only [↓reduceIte, Bool.false_eq_true] at hsVal ⊢; omega)
    exact (E.slot_chunk_eq hlt1 hlt2 hSumEq).1
  subst hjEq
  have hRest := E.relSlot_inj j₁ (congrArg (fun p : Fin E.numHost × Fin D_c => p.2) hs)
  have hNodeEq : E.relNode ρ₁ t₁ = E.relNode ρ₂ t₂ := Prod.ext hHost (Prod.ext hRest.1 hRest.2)
  have hInj := E.hRelInj ρ₁ t₁ ρ₂ t₂ hNodeEq
  exact ⟨hInj.1, hInj.2, rfl⟩

private lemma edgeAnc_inj (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (N : P9Net E) : Function.Injective (E.edgeAnc N) := by
  intro x y heq
  dsimp only [edgeAnc] at heq; rw [E.edgeOf_eq_iff] at heq
  rcases heq with ⟨(⟨hv1, hv2⟩ | ⟨hv1, _⟩), hoff⟩
  · have hs1 := congrArg N.outSlot hv1; rw [E.vAnc_slot, E.vAnc_slot] at hs1
    have hh : x.1.1.1 = y.1.1.1 := congrArg (fun p : Fin E.numHost × Fin D_c => p.1) hs1
    have ha : x.1.1.2 = y.1.1.2 := Fin.ext (congrArg (fun p : Fin E.numHost × Fin D_c => p.2.1) hs1)
    have hs2 := congrArg (fun v => (N.outSlot v).2.1) hv2
    rw [E.vTree_slot, E.vTree_slot, E.treeSlot_leafIdxOf, E.treeSlot_leafIdxOf] at hs2
    have hj := (E.slot_chunk_eq (o₁ := x.1.1.2.1) (o₂ := y.1.1.2.1)
      (by have := x.1.1.2.2; dsimp only [blk]; omega)
      (by have := y.1.1.2.2; dsimp only [blk]; omega) hs2).1
    rcases x with ⟨⟨⟨hx, ax⟩, jx⟩, px⟩; rcases y with ⟨⟨⟨hy, ay⟩, jy⟩, py⟩
    dsimp only at hh ha hj hoff; subst hh ha hj
    exact congrArg (Sigma.mk _) (Fin.ext hoff)
  · exfalso
    have h1 := congrArg (fun v => (N.outSlot v).2.1) hv1
    rw [E.vAnc_slot, E.vTree_slot] at h1; dsimp only [ancSlot, treeSlot, p9_chunkBase] at h1
    have := x.1.1.2.2; omega

private lemma edgeSeam_inj (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (N : P9Net E) : Function.Injective (E.edgeSeam N) := by
  intro x y heq
  dsimp only [edgeSeam] at heq; rw [E.edgeOf_eq_iff] at heq
  rcases heq with ⟨(⟨hv1, _⟩ | ⟨hv1, _⟩), hoff⟩
  · have hs1 := congrArg N.outSlot hv1; rw [E.vTree_slot, E.vTree_slot] at hs1
    have hh : (E.seamEnd x.1.1).1.1 = (E.seamEnd y.1.1).1.1 := congrArg (fun p : Fin E.numHost × Fin D_c => p.1) hs1
    have hsVal := congrArg (fun p : Fin E.numHost × Fin D_c => p.2.1) hs1
    rw [E.treeSlot_leafIdxOf, E.treeSlot_leafIdxOf] at hsVal
    have hPair := E.slot_chunk_eq (o₁ := K_anc + (E.seamEnd x.1.1).1.2.1)
      (o₂ := K_anc + (E.seamEnd y.1.1).1.2.1)
      (by have := (E.seamEnd x.1.1).1.2.2; dsimp only [blk]; omega)
      (by have := (E.seamEnd y.1.1).1.2.2; dsimp only [blk]; omega) hsVal
    have hr : (E.seamEnd x.1.1).1.2 = (E.seamEnd y.1.1).1.2 := Fin.ext (by omega)
    have he : x.1.1 = y.1.1 := E.hSeamInj1 _ _ (Prod.ext hh hr)
    rcases x with ⟨⟨ex, jx⟩, px⟩; rcases y with ⟨⟨ey, jy⟩, py⟩
    dsimp only at he hPair hoff; subst he; have hj := hPair.1; subst hj
    exact congrArg (Sigma.mk _) (Fin.ext hoff)
  · exfalso
    have hs1 := congrArg N.outSlot hv1; rw [E.vTree_slot, E.vTree_slot] at hs1
    have hh : (E.seamEnd x.1.1).1.1 = (E.seamEnd y.1.1).2.1 := congrArg (fun p : Fin E.numHost × Fin D_c => p.1) hs1
    have hsVal := congrArg (fun p : Fin E.numHost × Fin D_c => p.2.1) hs1
    rw [E.treeSlot_leafIdxOf, E.treeSlot_leafIdxOf] at hsVal
    have hPair := E.slot_chunk_eq (o₁ := K_anc + (E.seamEnd x.1.1).1.2.1)
      (o₂ := K_anc + (E.seamEnd y.1.1).2.2.1)
      (by have := (E.seamEnd x.1.1).1.2.2; dsimp only [blk]; omega)
      (by have := (E.seamEnd y.1.1).2.2.2; dsimp only [blk]; omega) hsVal
    have hr : (E.seamEnd x.1.1).1.2 = (E.seamEnd y.1.1).2.2 := Fin.ext (by omega)
    exact E.hSeamDisj x.1.1 y.1.1 (Prod.ext hh hr)

private lemma edgeRelStep_inj (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (N : P9Net E) : Function.Injective (E.edgeRelStep N) := by
  intro x y heq
  dsimp only [edgeRelStep] at heq; rw [E.edgeOf_eq_iff] at heq
  rcases heq with ⟨(⟨hv1, _⟩ | ⟨hv1, hv2⟩), hoff⟩
  · obtain ⟨hρ, ht, hj⟩ := E.vRelNode_inj N hv1
    rcases x with ⟨⟨⟨ρx, tx⟩, jx⟩, px⟩; rcases y with ⟨⟨⟨ρy, ty⟩, jy⟩, py⟩
    dsimp only at hρ ht hj hoff; subst hρ hj
    have htx : tx = ty := Fin.ext ht
    subst htx; exact congrArg (Sigma.mk _) (Fin.ext hoff)
  · exfalso
    obtain ⟨_, ht1, _⟩ := E.vRelNode_inj N hv1
    obtain ⟨_, ht2, _⟩ := E.vRelNode_inj N hv2
    dsimp only at ht1 ht2; omega

private lemma edgeTree_inj (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (N : P9Net E) : Function.Injective (E.edgeTree N) := by
  intro x y heq
  dsimp only [edgeTree] at heq; rw [E.edgeOf_eq_iff] at heq
  rcases x with ⟨⟨⟨hx, hhx⟩, jx, ex⟩, px⟩; rcases y with ⟨⟨⟨hy, hhy⟩, jy, ey⟩, py⟩
  dsimp only at heq
  have hExtract : ∀ {u₁ u₂ : Fin _},
      E.vTree N hx hhx jx u₁ = E.vTree N hy hhy jy u₂ → hx = hy ∧ jx = jy := by
    intro u₁ u₂ hv
    have hs := congrArg N.outSlot hv; rw [E.vTree_slot, E.vTree_slot] at hs
    have hh : hx = hy := congrArg (fun p : Fin E.numHost × Fin D_c => p.1) hs
    have hsVal := congrArg (fun p : Fin E.numHost × Fin D_c => p.2.1) hs
    dsimp only [treeSlot] at hsVal
    have hj := (E.slot_chunk_eq (by have := (E.slotOf hx hhx jx u₁).2; dsimp only [blk]; omega)
      (by have := (E.slotOf hy hhy jy u₂).2; dsimp only [blk]; omega) hsVal).1
    exact ⟨hh, hj⟩
  have hhj : hx = hy ∧ jx = jy := by
    rcases heq.1 with ⟨hv1, _⟩ | ⟨hv1, _⟩ <;> exact hExtract hv1
  rcases hhj with ⟨rfl, rfl⟩
  have hPairUV :
      ((E.edgeEnd hx hhx jx ex).1 = (E.edgeEnd hx hhx jx ey).1 ∧
       (E.edgeEnd hx hhx jx ex).2 = (E.edgeEnd hx hhx jx ey).2) ∨
      ((E.edgeEnd hx hhx jx ex).1 = (E.edgeEnd hx hhx jx ey).2 ∧
       (E.edgeEnd hx hhx jx ex).2 = (E.edgeEnd hx hhx jx ey).1) := by
    rcases heq.1 with ⟨hv1, hv2⟩ | ⟨hv1, hv2⟩
    · left; constructor
      · have hs := congrArg (fun v => (N.outSlot v).2) hv1; rw [E.vTree_slot, E.vTree_slot] at hs
        exact E.treeSlot_injective hx hhx jx hs
      · have hs := congrArg (fun v => (N.outSlot v).2) hv2; rw [E.vTree_slot, E.vTree_slot] at hs
        exact E.treeSlot_injective hx hhx jx hs
    · right; constructor
      · have hs := congrArg (fun v => (N.outSlot v).2) hv1; rw [E.vTree_slot, E.vTree_slot] at hs
        exact E.treeSlot_injective hx hhx jx hs
      · have hs := congrArg (fun v => (N.outSlot v).2) hv2; rw [E.vTree_slot, E.vTree_slot] at hs
        exact E.treeSlot_injective hx hhx jx hs
  let u := (E.edgeEnd hx hhx jx ex).1
  let v := (E.edgeEnd hx hhx jx ex).2
  let S := Finset.univ.filter (fun e' : Fin (E.nInt hx hhx jx) =>
    ((E.edgeEnd hx hhx jx e').1 = u ∧ (E.edgeEnd hx hhx jx e').2 = v) ∨
    ((E.edgeEnd hx hhx jx e').2 = u ∧ (E.edgeEnd hx hhx jx e').1 = v))
  have hexS : ex ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨rfl, rfl⟩⟩
  have heyS : ey ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    by rcases hPairUV with ⟨h1, h2⟩ | ⟨h1, h2⟩
       · exact Or.inl ⟨h1.symm, h2.symm⟩
       · exact Or.inr ⟨h1.symm, h2.symm⟩⟩
  have hOffEq : (∑ e' ∈ S.filter (fun e' => e'.1 < ex.1), E.edgeW hx hhx jx e') + px.1 =
      (∑ e' ∈ S.filter (fun e' => e'.1 < ey.1), E.edgeW hx hhx jx e') + py.1 := by
    have h1 : E.treeSubOff hx hhx jx ex = ∑ e' ∈ S.filter (fun e' => e'.1 < ex.1), E.edgeW hx hhx jx e' := by
      dsimp only [treeSubOff]; refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext e'; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact and_comm
    have h2 : E.treeSubOff hx hhx jx ey = ∑ e' ∈ S.filter (fun e' => e'.1 < ey.1), E.edgeW hx hhx jx e' := by
      dsimp only [treeSubOff]; refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext e'; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hPairUV with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [← ha, ← hb]; exact and_comm
      · rw [← ha, ← hb]
        exact ⟨fun ⟨hl, ho⟩ => ⟨ho.elim (fun ⟨p, q⟩ => Or.inr ⟨q, p⟩) (fun ⟨p, q⟩ => Or.inl ⟨q, p⟩), hl⟩,
               fun ⟨ho, hl⟩ => ⟨hl, ho.elim (fun ⟨p, q⟩ => Or.inr ⟨q, p⟩) (fun ⟨p, q⟩ => Or.inl ⟨q, p⟩)⟩⟩
    rw [← h1, ← h2]; exact heq.2
  have hBij := (p9_sigmaFin_sum_bijective S (E.edgeW hx hhx jx)).1
  have hSigEq := hBij (a₁ := ⟨⟨ex, hexS⟩, px⟩) (a₂ := ⟨⟨ey, heyS⟩, py⟩) (Fin.ext hOffEq)
  have heEq : ex = ey := congrArg (fun z => z.1.1) hSigEq
  subst heEq
  have hpEq : px = py := Fin.ext (by omega)
  subst hpEq; rfl

private lemma edgeAll_injective (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (N : P9Net E) : Function.Injective (E.edgeAll N) := by
  have hAncLt : ∀ (x : E.AncEdge), (N.outSlot (E.vAnc N x.1.1.1 x.1.1.2 (ancEdge_pres x))).2.1 < K_anc := by
    intro x; rw [E.vAnc_slot]; exact x.1.1.2.2
  have hTreeGe : ∀ h hh j u, K_anc ≤ (N.outSlot (E.vTree N h hh j u)).2.1 := by
    intro h hh j u; rw [E.vTree_slot]; dsimp only [treeSlot, p9_chunkBase]; omega
  have hRelGe : ∀ ρ j t, K_anc ≤ (N.outSlot (E.vRelNode N ρ j t)).2.1 := by
    intro ρ j t; rw [E.vRelNode_slot]; dsimp only [p9_relSlot]
    split_ifs <;> (dsimp only [p9_chunkBase]; omega)
  have hAncNe : ∀ (x : E.AncEdge) (y : E.SeamEdge ⊕ E.RelStepEdge ⊕ E.TreeEdge),
      E.edgeAll N (Sum.inl x) ≠ E.edgeAll N (Sum.inr y) := by
    intro x y heq
    rcases y with y | (y | y)
    · dsimp only [edgeAll, edgeAnc, edgeSeam] at heq; rw [E.edgeOf_eq_iff] at heq
      rcases heq.1 with ⟨hv, _⟩ | ⟨hv, _⟩ <;>
      · have h1 := hAncLt x; rw [hv, E.vTree_slot] at h1; dsimp only [treeSlot, p9_chunkBase] at h1; omega
    · dsimp only [edgeAll, edgeAnc, edgeRelStep] at heq; rw [E.edgeOf_eq_iff] at heq
      rcases heq.1 with ⟨hv, _⟩ | ⟨hv, _⟩ <;>
      · have h1 := hAncLt x; rw [hv, E.vRelNode_slot] at h1
        dsimp only [p9_relSlot] at h1; split_ifs at h1 <;> (dsimp only [p9_chunkBase] at h1; omega)
    · dsimp only [edgeAll, edgeAnc, edgeTree] at heq; rw [E.edgeOf_eq_iff] at heq
      rcases heq.1 with ⟨hv, _⟩ | ⟨hv, _⟩ <;>
      · have h1 := hAncLt x; rw [hv, E.vTree_slot] at h1; dsimp only [treeSlot, p9_chunkBase] at h1; omega
  have hSeamNeRel : ∀ (x : E.SeamEdge) (y : E.RelStepEdge),
      E.edgeSeam N x ≠ E.edgeRelStep N y := by
    intro x y heq
    dsimp only [edgeSeam, edgeRelStep] at heq; rw [E.edgeOf_eq_iff] at heq
    rcases heq.1 with ⟨hv, _⟩ | ⟨hv, _⟩ <;>
    · have hs := congrArg (fun v => (N.outSlot v).2) hv
      rw [E.vTree_slot, E.vRelNode_slot] at hs
      have hss : E.seamSlot x.1.2 (E.seamEnd x.1.1).1.2 =
          E.treeSlot (E.seamEnd x.1.1).1.1 (E.hSeamHub _ _ (E.hSeamSpec x.1.1).2.1) x.1.2
            (E.leafIdx _ _ x.1.2 (E.leafIdxOf _ _ (E.mem_actLeaf_seam _ _ (E.hSeamSpec x.1.1).2.1))) := by
        apply Fin.ext; rw [E.treeSlot_leafIdxOf]; dsimp only [seamSlot]; omega
      exact E.seamSlot_ne_relSlot _ _ _ _ _ (hss.trans hs)
  have hSeamNeTree : ∀ (x : E.SeamEdge) (y : E.TreeEdge), E.edgeSeam N x ≠ E.edgeTree N y := by
    intro x y heq
    dsimp only [edgeSeam, edgeTree] at heq; rw [E.edgeOf_eq_iff] at heq
    rcases heq.1 with ⟨hv1, hv2⟩ | ⟨hv1, hv2⟩ <;>
    · have h1 := congrArg (fun v => (N.outSlot v).1) hv1
      have h2 := congrArg (fun v => (N.outSlot v).1) hv2
      rw [E.vTree_slot, E.vTree_slot] at h1 h2
      have ha := (E.hSeamSpec x.1.1).1
      rw [h1, ← h2, E.hadj_irref] at ha; exact absurd ha (by decide)
  have hRelNeTree : ∀ (x : E.RelStepEdge) (y : E.TreeEdge), E.edgeRelStep N x ≠ E.edgeTree N y := by
    intro x y heq
    dsimp only [edgeRelStep, edgeTree] at heq; rw [E.edgeOf_eq_iff] at heq
    rcases heq.1 with ⟨hv1, hv2⟩ | ⟨hv1, hv2⟩ <;>
    · have h1 := congrArg (fun v => (N.outSlot v).1) hv1
      have h2 := congrArg (fun v => (N.outSlot v).1) hv2
      rw [E.vRelNode_slot, E.vTree_slot] at h1 h2
      have ha := E.hRelAdj x.1.1.1 x.1.1.2
      rw [h1, ← h2, E.hadj_irref] at ha; exact absurd ha (by decide)
  intro a b heq
  rcases a with x | (x | (x | x)) <;> rcases b with y | (y | (y | y))
  · exact congrArg Sum.inl (E.edgeAnc_inj N heq)
  · exact absurd heq (hAncNe x (Sum.inl y))
  · exact absurd heq (hAncNe x (Sum.inr (Sum.inl y)))
  · exact absurd heq (hAncNe x (Sum.inr (Sum.inr y)))
  · exact absurd heq.symm (hAncNe y (Sum.inl x))
  · exact congrArg (Sum.inr ∘ Sum.inl) (E.edgeSeam_inj N heq)
  · exact absurd heq (hSeamNeRel x y)
  · exact absurd heq (hSeamNeTree x y)
  · exact absurd heq.symm (hAncNe y (Sum.inr (Sum.inl x)))
  · exact absurd heq.symm (hSeamNeRel y x)
  · exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inl) (E.edgeRelStep_inj N heq)
  · exact absurd heq (hRelNeTree x y)
  · exact absurd heq.symm (hAncNe y (Sum.inr (Sum.inr x)))
  · exact absurd heq.symm (hSeamNeTree y x)
  · exact absurd heq.symm (hRelNeTree y x)
  · exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr) (E.edgeTree_inj N heq)

private lemma edgeAll_surjective (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (N : P9Net E) : Function.Surjective (E.edgeAll N) := by
  intro e
  let p := (N.edgeEquiv e).1
  let v₁ := p.1; let v₂ := p.2
  have hlt : v₁.1 < v₂.1 ∧
      ((N.outSlot v₁).1 = (N.outSlot v₂).1 ∨ E.adj (N.outSlot v₁).1 (N.outSlot v₂).1 = true) := by
    by_contra hno
    have := lt_of_lt_of_eq (N.edgeEquiv e).2.2 (if_neg hno)
    exact Nat.not_lt_zero _ this
  have hne : v₁ ≠ v₂ := fun heq => Nat.lt_irrefl _ (heq ▸ hlt.1)
  have hadj : (N.outSlot v₂).1 = (N.outSlot v₁).1 ∨ E.adj (N.outSlot v₁).1 (N.outSlot v₂).1 = true :=
    hlt.2.imp Eq.symm id
  have hoff : (N.edgeEquiv e).2.1 <
      E.nbrBW (N.outSlot v₁).1 (N.outSlot v₁).2 (E.col (N.outSlot v₂).1, (N.outSlot v₂).2) :=
    lt_of_lt_of_eq (N.edgeEquiv e).2.2 (if_pos hlt)
  have hEdgeEq : E.edgeOf N v₁ v₂ hne hadj (N.edgeEquiv e).2.1 hoff = e := by
    apply N.edgeEquiv.injective
    have hsp := (E.edgeOf_spec N v₁ v₂ hne hadj (N.edgeEquiv e).2.1 hoff).2.1 hlt.1
    have hExt : ∀ {α : Type} {f : α → ℕ} {x y : Σ a : α, Fin (f a)},
        x.1 = y.1 → x.2.1 = y.2.1 → x = y := by
      rintro α f ⟨a, i⟩ ⟨b, j⟩ h1 h2; dsimp only at h1 h2; subst h1
      exact congrArg (Sigma.mk a) (Fin.ext h2)
    exact hExt hsp.1 hsp.2
  have hOcc1 : E.occ (N.outSlot v₁).1 (N.outSlot v₁).2 = true := by
    by_contra hno
    have hf : E.occ (N.outSlot v₁).1 (N.outSlot v₁).2 = false := by cases h : E.occ _ _ <;> simp_all
    exact N.hNone _ _ hf v₁ rfl
  have hpos : 0 < E.nbrBW (N.outSlot v₁).1 (N.outSlot v₁).2 (E.col (N.outSlot v₂).1, (N.outSlot v₂).2) :=
    lt_of_le_of_lt (Nat.zero_le _) hoff
  set h₁ := (N.outSlot v₁).1; set s₁ := (N.outSlot v₁).2
  set h₂ := (N.outSlot v₂).1; set s₂ := (N.outSlot v₂).2
  rcases E.occ_cases h₁ s₁ hOcc1 with ⟨a, hs1, ha⟩ | ⟨hh, j, u, hs1⟩ | ⟨j, q, hs1, hq⟩
  · -- `v₁` is anchor `(h₁, a)` → `AncEdge`
    have hbw1 := hpos; rw [hs1] at hbw1
    dsimp only [P9Env.nbrBW] at hbw1; rw [E.cellSlot_at_anc h₁ a ha] at hbw1; dsimp only at hbw1
    split_ifs at hbw1 with hcond
    · let j := Classical.choose hcond.2
      have hs2Val : s₂.1 = p9_chunkBase K_anc (K_anc + K_seam + K_rel) K_rel j + a.1 :=
        Classical.choose_spec hcond.2
      have hh12 : h₂ = h₁ := E.unique_nbr hadj (Or.inl rfl) hcond.1
      have hbwEq : E.nbrBW h₁ s₁ (E.col h₂, s₂) = max (E.ancChunkW h₁ a j) E.w_min := by
        rw [hs1]; dsimp only [P9Env.nbrBW]; rw [E.cellSlot_at_anc h₁ a ha]; dsimp only
        rw [dif_pos hcond]
      let x : E.AncEdge := ⟨((h₁, a), j), ⟨(N.edgeEquiv e).2.1, by rw [if_pos ha, ← hbwEq]; exact hoff⟩⟩
      refine ⟨Sum.inl x, ?_⟩
      rw [← hEdgeEq]; dsimp only [edgeAll, edgeAnc]; rw [E.edgeOf_eq_iff]
      refine ⟨Or.inl ⟨?_, ?_⟩, rfl⟩
      · apply N.hSlotInj; rw [E.vAnc_slot]; exact Prod.ext rfl hs1.symm
      · apply N.hSlotInj; rw [E.vTree_slot]; refine Prod.ext hh12.symm (Fin.ext ?_)
        rw [E.treeSlot_leafIdxOf]; exact hs2Val.symm
    · omega
  · -- `v₁` is tree node `(h₁, j, u)`
    rw [hs1] at hpos
    rcases E.treeNbrBW_pos_cases h₁ hh j u (E.col h₂, s₂) hpos with
      ⟨v, hvne, hcsEq, _⟩ | ⟨idx, huEq, hcsEq, hbwLeaf⟩
    · -- Internal tree edge → `TreeEdge`
      have hh12 : h₂ = h₁ := E.unique_nbr hadj (Or.inl rfl) (congrArg Prod.fst hcsEq)
      have hs2 : s₂ = E.treeSlot h₁ hh j v := congrArg Prod.snd hcsEq
      have hbwNode : E.nbrBW h₁ s₁ (E.col h₂, s₂) =
          ∑ e' ∈ Finset.univ.filter (fun e' : Fin (E.nInt h₁ hh j) =>
            ((E.edgeEnd h₁ hh j e').1 = u ∧ (E.edgeEnd h₁ hh j e').2 = v) ∨
            ((E.edgeEnd h₁ hh j e').2 = u ∧ (E.edgeEnd h₁ hh j e').1 = v)), E.edgeW h₁ hh j e' := by
        rw [hs1, hh12, hs2, E.treeNbrBW_at_node h₁ hh j u v]
      let S := Finset.univ.filter (fun e' : Fin (E.nInt h₁ hh j) =>
        ((E.edgeEnd h₁ hh j e').1 = u ∧ (E.edgeEnd h₁ hh j e').2 = v) ∨
        ((E.edgeEnd h₁ hh j e').2 = u ∧ (E.edgeEnd h₁ hh j e').1 = v))
      obtain ⟨⟨⟨e_t, he_tS⟩, pt⟩, hpt⟩ :=
        (p9_sigmaFin_sum_bijective S (E.edgeW h₁ hh j)).2 ⟨(N.edgeEquiv e).2.1, lt_of_lt_of_eq hoff hbwNode⟩
      have heMem := (Finset.mem_filter.mp he_tS).2
      let x : E.TreeEdge := ⟨⟨⟨h₁, hh⟩, j, e_t⟩, pt⟩
      refine ⟨Sum.inr (Sum.inr (Sum.inr x)), ?_⟩
      rw [← hEdgeEq]; dsimp only [edgeAll, edgeTree]; rw [E.edgeOf_eq_iff]
      have hOffMatch : E.treeSubOff h₁ hh j e_t + pt.1 = (N.edgeEquiv e).2.1 := by
        have hFiltEq : E.treeSubOff h₁ hh j e_t =
            ∑ e' ∈ S.filter (fun e' => e'.1 < e_t.1), E.edgeW h₁ hh j e' := by
          dsimp only [treeSubOff]; refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext e'; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases heMem with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]; exact and_comm
          · rw [h1, h2]
            exact ⟨fun ⟨hl, ho⟩ => ⟨ho.elim (fun ⟨p, q⟩ => Or.inr ⟨q, p⟩) (fun ⟨p, q⟩ => Or.inl ⟨q, p⟩), hl⟩,
                   fun ⟨ho, hl⟩ => ⟨hl, ho.elim (fun ⟨p, q⟩ => Or.inr ⟨q, p⟩) (fun ⟨p, q⟩ => Or.inl ⟨q, p⟩)⟩⟩
        rw [hFiltEq]; exact congrArg Fin.val hpt
      refine ⟨?_, hOffMatch⟩
      rcases heMem with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; constructor
        · apply N.hSlotInj; rw [E.vTree_slot]
          change (h₁, E.treeSlot h₁ hh j (E.edgeEnd h₁ hh j e_t).1) = N.outSlot v₁
          rw [h1]; exact Prod.ext rfl hs1.symm
        · apply N.hSlotInj; rw [E.vTree_slot]
          change (h₁, E.treeSlot h₁ hh j (E.edgeEnd h₁ hh j e_t).2) = N.outSlot v₂
          rw [h2]; exact Prod.ext hh12.symm hs2.symm
      · right; constructor
        · apply N.hSlotInj; rw [E.vTree_slot]
          change (h₁, E.treeSlot h₁ hh j (E.edgeEnd h₁ hh j e_t).1) = N.outSlot v₂
          rw [h2]; exact Prod.ext hh12.symm hs2.symm
        · apply N.hSlotInj; rw [E.vTree_slot]
          change (h₁, E.treeSlot h₁ hh j (E.edgeEnd h₁ hh j e_t).2) = N.outSlot v₁
          rw [h1]; exact Prod.ext rfl hs1.symm
    · -- Active leaf `idx` with `leafIdx idx = u`
      subst huEq
      set i := ((E.actLeaf h₁).orderIsoOfFin rfl idx).1
      have hiMem : i ∈ E.actLeaf h₁ := ((E.actLeaf h₁).orderIsoOfFin rfl idx).2
      have hIdxEq : idx = E.leafIdxOf h₁ i hiMem := by
        dsimp only [leafIdxOf, i]; exact (((E.actLeaf h₁).orderIsoOfFin rfl).symm_apply_apply idx).symm
      have hiSpec := hiMem
      simp only [p9_cellActLeafSet, Finset.mem_filter, Finset.mem_univ, true_and] at hiSpec
      by_cases h1 : i.1 < K_anc
      · -- Anchor leaf → `AncEdge`
        rw [dif_pos h1] at hiSpec
        let a : Fin K_anc := ⟨i.1, h1⟩
        have hExt : E.leafExt h₁ j idx = (E.col h₁, E.ancSlot a) := by
          dsimp only [leafExt, p9_cellLeafExtCS]; rw [dif_pos h1]
        have hW : E.leafW h₁ j idx = E.ancChunkW h₁ a j := by
          dsimp only [leafW, p9_cellLeafW]; rw [dif_pos h1]
        have hh12 : h₂ = h₁ := E.unique_nbr hadj (Or.inl rfl) (congrArg Prod.fst (hcsEq.trans hExt))
        have hs2 : s₂ = E.ancSlot a := congrArg Prod.snd (hcsEq.trans hExt)
        have hbwEq : E.nbrBW h₁ s₁ (E.col h₂, s₂) = max (E.ancChunkW h₁ a j) E.w_min := by
          rw [hs1, hbwLeaf, hW]
        let x : E.AncEdge := ⟨((h₁, a), j), ⟨(N.edgeEquiv e).2.1, by rw [if_pos hiSpec, ← hbwEq]; exact hoff⟩⟩
        refine ⟨Sum.inl x, ?_⟩
        rw [← hEdgeEq]; dsimp only [edgeAll, edgeAnc]; rw [E.edgeOf_eq_iff]
        refine ⟨Or.inr ⟨?_, ?_⟩, rfl⟩
        · apply N.hSlotInj; rw [E.vAnc_slot]; exact Prod.ext hh12.symm hs2.symm
        · apply N.hSlotInj; rw [E.vTree_slot]
          refine Prod.ext rfl (Fin.ext ?_)
          change (E.treeSlot h₁ _ j _).1 = s₁.1
          rw [hs1, E.treeSlot_leafIdxOf, hIdxEq, E.treeSlot_leafIdxOf]
      · rw [dif_neg h1] at hiSpec
        by_cases h2 : i.1 < K_anc + K_seam
        · -- Seam leaf → `SeamEdge`
          rw [dif_pos h2] at hiSpec
          let r : Fin K_seam := ⟨i.1 - K_anc, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) h2⟩
          have hExt : E.leafExt h₁ j idx = (E.seamNbrCol h₁ r, E.seamSlot j (E.seamNbrIdx h₁ r)) := by
            dsimp only [leafExt, p9_cellLeafExtCS]; rw [dif_neg h1, dif_pos h2]
          have hW : E.leafW h₁ j idx = E.seamChunkW h₁ r j := by
            dsimp only [leafW, p9_cellLeafW]; rw [dif_neg h1, dif_pos h2]
          have hs1Seam : s₁ = E.seamSlot j r := by
            rw [hs1]; apply Fin.ext; rw [hIdxEq, E.treeSlot_leafIdxOf]; dsimp only [seamSlot, r]; omega
          rcases E.hSeamCov h₁ r hiSpec with ⟨es, hes | hes⟩
          · have hsp := E.hSeamSpec es; rw [hes] at hsp
            have hh12 : h₂ = (E.seamEnd es).2.1 :=
              E.unique_nbr hadj (Or.inr hsp.1) ((congrArg Prod.fst (hcsEq.trans hExt)).trans hsp.2.2.2.1)
            have hs2 : s₂ = E.seamSlot j (E.seamEnd es).2.2 :=
              (congrArg Prod.snd (hcsEq.trans hExt)).trans (congrArg (E.seamSlot j) hsp.2.2.2.2.1)
            have hbwEq : E.nbrBW h₁ s₁ (E.col h₂, s₂) = max (E.seamW es j) E.w_min := by
              rw [hs1, hbwLeaf, hW, (hsp.2.2.2.2.2.2.2 j).1]
            let x : E.SeamEdge := ⟨(es, j), ⟨(N.edgeEquiv e).2.1, lt_of_lt_of_eq hoff hbwEq⟩⟩
            refine ⟨Sum.inr (Sum.inl x), ?_⟩
            rw [← hEdgeEq]; dsimp only [edgeAll, edgeSeam]; rw [E.edgeOf_eq_iff]
            refine ⟨Or.inl ⟨?_, ?_⟩, rfl⟩
            · apply N.hSlotInj; dsimp only [x]; rw [E.vTree_slot]
              refine Prod.ext (congrArg (fun p : Fin E.numHost × Fin K_seam => p.1) hes) (Fin.ext ?_)
              change (E.treeSlot _ _ j _).1 = s₁.1
              rw [E.treeSlot_leafIdxOf, hs1Seam]; dsimp only [seamSlot]
              have hVal := congrArg (fun p : Fin E.numHost × Fin K_seam => p.2.1) hes
              dsimp only [r] at hVal ⊢; omega
            · apply N.hSlotInj; dsimp only [x]; rw [E.vTree_slot]
              refine Prod.ext hh12.symm (Fin.ext ?_)
              change (E.treeSlot _ _ j _).1 = s₂.1
              rw [E.treeSlot_leafIdxOf, hs2]; dsimp only [seamSlot]; omega
          · have hsp := E.hSeamSpec es; rw [hes] at hsp
            have hh12 : h₂ = (E.seamEnd es).1.1 :=
              E.unique_nbr hadj (Or.inr (E.hadj_sym _ _ ▸ hsp.1))
                ((congrArg Prod.fst (hcsEq.trans hExt)).trans hsp.2.2.2.2.2.1)
            have hs2 : s₂ = E.seamSlot j (E.seamEnd es).1.2 :=
              (congrArg Prod.snd (hcsEq.trans hExt)).trans (congrArg (E.seamSlot j) hsp.2.2.2.2.2.2.1)
            have hbwEq : E.nbrBW h₁ s₁ (E.col h₂, s₂) = max (E.seamW es j) E.w_min := by
              rw [hs1, hbwLeaf, hW, (hsp.2.2.2.2.2.2.2 j).2]
            let x : E.SeamEdge := ⟨(es, j), ⟨(N.edgeEquiv e).2.1, lt_of_lt_of_eq hoff hbwEq⟩⟩
            refine ⟨Sum.inr (Sum.inl x), ?_⟩
            rw [← hEdgeEq]; dsimp only [edgeAll, edgeSeam]; rw [E.edgeOf_eq_iff]
            refine ⟨Or.inr ⟨?_, ?_⟩, rfl⟩
            · apply N.hSlotInj; dsimp only [x]; rw [E.vTree_slot]
              refine Prod.ext hh12.symm (Fin.ext ?_)
              change (E.treeSlot _ _ j _).1 = s₂.1
              rw [E.treeSlot_leafIdxOf, hs2]; dsimp only [seamSlot]; omega
            · apply N.hSlotInj; dsimp only [x]; rw [E.vTree_slot]
              refine Prod.ext (congrArg (fun p : Fin E.numHost × Fin K_seam => p.1) hes) (Fin.ext ?_)
              change (E.treeSlot _ _ j _).1 = s₁.1
              rw [E.treeSlot_leafIdxOf, hs1Seam]; dsimp only [seamSlot]
              have hVal := congrArg (fun p : Fin E.numHost × Fin K_seam => p.2.1) hes
              dsimp only [r] at hVal ⊢; omega
        · -- Hub-relay leaf → `RelStepEdge`
          rw [dif_neg h2] at hiSpec
          let q : Fin K_rel := ⟨i.1 - (K_anc + K_seam), Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h2) i.2⟩
          have hExt : E.leafExt h₁ j idx =
              (E.hubRelNbrCol h₁ q, p9_relSlot hDc j (E.hubRelNbrIsPass h₁ q) (E.hubRelNbrIdx h₁ q)) := by
            dsimp only [leafExt, p9_cellLeafExtCS]; rw [dif_neg h1, dif_neg h2]
          have hs1Rel : s₁ = p9_relSlot hDc j false q := by
            rw [hs1]; apply Fin.ext; rw [hIdxEq, E.treeSlot_leafIdxOf]
            simp only [p9_relSlot, Bool.false_eq_true, ↓reduceIte, q]; omega
          rcases E.hHubRelCov h₁ q hiSpec with ⟨ρ, hρ | hρ⟩
          · have hst := E.relStep_sym ρ j ⟨0, E.hRelPos ρ⟩
            have hsp := E.hRelEndSpec ρ
            have hu1 : (E.relNode ρ ⟨0, Nat.succ_pos _⟩).1 = h₁ := congrArg Prod.fst hρ
            have hu3 : (E.relNode ρ ⟨0, Nat.succ_pos _⟩).2.2 = q := congrArg (fun z => z.2.2) hρ
            have hc := hsp.2.1; have hp := hsp.2.2.1; have hi := hsp.2.2.2.1
            rw [hu1, hu3] at hc hp hi
            have hh12 : h₂ = (E.relNode ρ ⟨1, Nat.lt_succ_of_le (E.hRelPos ρ)⟩).1 :=
              E.unique_nbr hadj (Or.inr (hu1 ▸ hst.1)) ((congrArg Prod.fst (hcsEq.trans hExt)).trans hc)
            have hs2 : s₂ = p9_relSlot hDc j (E.relNode ρ ⟨1, Nat.lt_succ_of_le (E.hRelPos ρ)⟩).2.1
                (E.relNode ρ ⟨1, Nat.lt_succ_of_le (E.hRelPos ρ)⟩).2.2 := by
              have := congrArg Prod.snd (hcsEq.trans hExt); rw [hp, hi] at this; exact this
            have hbwEq : E.nbrBW h₁ s₁ (E.col h₂, s₂) = E.w_min := by
              have := hst.2.2.2.1; rw [hρ] at this; rw [hs1Rel, hh12, hs2]; exact this
            let x : E.RelStepEdge := ⟨(⟨ρ, ⟨0, E.hRelPos ρ⟩⟩, j), ⟨(N.edgeEquiv e).2.1, lt_of_lt_of_eq hoff hbwEq⟩⟩
            refine ⟨Sum.inr (Sum.inr (Sum.inl x)), ?_⟩
            rw [← hEdgeEq]; dsimp only [edgeAll, edgeRelStep]; rw [E.edgeOf_eq_iff]
            refine ⟨Or.inl ⟨?_, ?_⟩, rfl⟩
            · apply N.hSlotInj; rw [E.vRelNode_slot, hρ]; exact Prod.ext rfl hs1Rel.symm
            · apply N.hSlotInj; rw [E.vRelNode_slot]; exact Prod.ext hh12.symm hs2.symm
          · have hposL := E.hRelPos ρ
            have hst := E.relStep_sym ρ j ⟨E.relLen ρ - 1, by omega⟩
            have hsp := E.hRelEndSpec ρ
            have hLEq : (⟨E.relLen ρ - 1 + 1, Nat.succ_lt_succ (by omega : E.relLen ρ - 1 < E.relLen ρ)⟩ :
                Fin (E.relLen ρ + 1)) = ⟨E.relLen ρ, Nat.lt_succ_self _⟩ := Fin.ext (by dsimp only; omega)
            have hv1 : (E.relNode ρ ⟨E.relLen ρ, Nat.lt_succ_self _⟩).1 = h₁ := congrArg Prod.fst hρ
            have hv3 : (E.relNode ρ ⟨E.relLen ρ, Nat.lt_succ_self _⟩).2.2 = q := congrArg (fun z => z.2.2) hρ
            have hc := hsp.2.2.2.2.2.2.1; have hp := hsp.2.2.2.2.2.2.2.1; have hi := hsp.2.2.2.2.2.2.2.2.1
            rw [hv1, hv3] at hc hp hi
            have hadj' : E.adj h₁ (E.relNode ρ ⟨E.relLen ρ - 1, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩).1 = true := by
              have ha := hst.1; rw [hLEq, hv1] at ha; exact E.hadj_sym _ _ ▸ ha
            have hh12 : h₂ = (E.relNode ρ ⟨E.relLen ρ - 1, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩).1 :=
              E.unique_nbr hadj (Or.inr hadj') ((congrArg Prod.fst (hcsEq.trans hExt)).trans hc)
            have hs2 : s₂ = p9_relSlot hDc j
                (E.relNode ρ ⟨E.relLen ρ - 1, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩).2.1
                (E.relNode ρ ⟨E.relLen ρ - 1, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩).2.2 := by
              have := congrArg Prod.snd (hcsEq.trans hExt); rw [hp, hi] at this; exact this
            have hbwEq : E.nbrBW h₁ s₁ (E.col h₂, s₂) = E.w_min := by
              have := hst.2.2.2.2; rw [hLEq, hρ] at this; rw [hs1Rel, hh12, hs2]; exact this
            let x : E.RelStepEdge := ⟨(⟨ρ, ⟨E.relLen ρ - 1, by omega⟩⟩, j), ⟨(N.edgeEquiv e).2.1, lt_of_lt_of_eq hoff hbwEq⟩⟩
            refine ⟨Sum.inr (Sum.inr (Sum.inl x)), ?_⟩
            rw [← hEdgeEq]; dsimp only [edgeAll, edgeRelStep]; rw [E.edgeOf_eq_iff]
            refine ⟨Or.inr ⟨?_, ?_⟩, rfl⟩
            · apply N.hSlotInj; rw [E.vRelNode_slot]; exact Prod.ext hh12.symm hs2.symm
            · apply N.hSlotInj; rw [E.vRelNode_slot, hLEq, hρ]; exact Prod.ext rfl hs1Rel.symm
  · -- `v₁` is pass-through `(h₁, j, q)` → `RelStepEdge`
    have hpp := E.pass_ends_props h₁ j q hq
    rw [hs1, hpp.2.2.2.1] at hpos
    rcases E.hPassCov h₁ q hq with ⟨ρ, t, ht0, htL, hnt⟩
    have hsp := E.hRelPassSpec ρ t ht0 htL
    have hnt1 : (E.relNode ρ t).1 = h₁ := congrArg Prod.fst hnt
    have hnt3 : (E.relNode ρ t).2.2 = q := congrArg (fun z => z.2.2) hnt
    by_cases hc0 : (E.col h₂, s₂) = ((E.passEnd h₁ q 0).1,
        p9_relSlot hDc j (E.passEnd h₁ q 0).2.1 (E.passEnd h₁ q 0).2.2)
    · have hst := E.relStep_sym ρ j ⟨t.1 - 1, by omega⟩
      have htEq : (⟨t.1 - 1 + 1, Nat.succ_lt_succ (by omega : t.1 - 1 < E.relLen ρ)⟩ :
          Fin (E.relLen ρ + 1)) = t := Fin.ext (by dsimp only; omega)
      have he0 := hsp.2.1; rw [hnt1, hnt3] at he0; rw [he0] at hc0
      have hadj' : E.adj h₁ (E.relNode ρ ⟨t.1 - 1, Nat.lt_succ_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) htL)⟩).1 = true := by
        have ha := hst.1; rw [htEq, hnt1] at ha; exact E.hadj_sym _ _ ▸ ha
      have hh12 : h₂ = (E.relNode ρ ⟨t.1 - 1, Nat.lt_succ_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) htL)⟩).1 :=
        E.unique_nbr hadj (Or.inr hadj') (congrArg Prod.fst hc0)
      have hs2 : s₂ = p9_relSlot hDc j
          (E.relNode ρ ⟨t.1 - 1, Nat.lt_succ_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) htL)⟩).2.1
          (E.relNode ρ ⟨t.1 - 1, Nat.lt_succ_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) htL)⟩).2.2 :=
        congrArg Prod.snd hc0
      have hbwEq : E.nbrBW h₁ s₁ (E.col h₂, s₂) = E.w_min := by
        have := hst.2.2.2.2; rw [htEq, hnt] at this; rw [hs1, hh12, hs2]; exact this
      let x : E.RelStepEdge := ⟨(⟨ρ, ⟨t.1 - 1, by omega⟩⟩, j), ⟨(N.edgeEquiv e).2.1, lt_of_lt_of_eq hoff hbwEq⟩⟩
      refine ⟨Sum.inr (Sum.inr (Sum.inl x)), ?_⟩
      rw [← hEdgeEq]; dsimp only [edgeAll, edgeRelStep]; rw [E.edgeOf_eq_iff]
      refine ⟨Or.inr ⟨?_, ?_⟩, rfl⟩
      · apply N.hSlotInj; rw [E.vRelNode_slot]; exact Prod.ext hh12.symm hs2.symm
      · apply N.hSlotInj; rw [E.vRelNode_slot, htEq, hnt]; exact Prod.ext rfl hs1.symm
    · have hc1 : (E.col h₂, s₂) = ((E.passEnd h₁ q 1).1,
          p9_relSlot hDc j (E.passEnd h₁ q 1).2.1 (E.passEnd h₁ q 1).2.2) := by
        by_contra hne1; rw [if_neg hc0, if_neg hne1] at hpos; omega
      have hst := E.relStep_sym ρ j ⟨t.1, htL⟩
      have htEq : (⟨t.1, Nat.lt_succ_of_lt htL⟩ : Fin (E.relLen ρ + 1)) = t := Fin.ext rfl
      have he1 := hsp.2.2; rw [hnt1, hnt3] at he1; rw [he1] at hc1
      have hadj' : E.adj h₁ (E.relNode ρ ⟨t.1 + 1, Nat.succ_lt_succ htL⟩).1 = true := by
        have ha := hst.1; rw [htEq, hnt1] at ha; exact ha
      have hh12 : h₂ = (E.relNode ρ ⟨t.1 + 1, Nat.succ_lt_succ htL⟩).1 :=
        E.unique_nbr hadj (Or.inr hadj') (congrArg Prod.fst hc1)
      have hs2 : s₂ = p9_relSlot hDc j (E.relNode ρ ⟨t.1 + 1, Nat.succ_lt_succ htL⟩).2.1
          (E.relNode ρ ⟨t.1 + 1, Nat.succ_lt_succ htL⟩).2.2 := congrArg Prod.snd hc1
      have hbwEq : E.nbrBW h₁ s₁ (E.col h₂, s₂) = E.w_min := by
        have := hst.2.2.2.1; rw [htEq, hnt] at this; rw [hs1, hh12, hs2]; exact this
      let x : E.RelStepEdge := ⟨(⟨ρ, ⟨t.1, htL⟩⟩, j), ⟨(N.edgeEquiv e).2.1, lt_of_lt_of_eq hoff hbwEq⟩⟩
      refine ⟨Sum.inr (Sum.inr (Sum.inl x)), ?_⟩
      rw [← hEdgeEq]; dsimp only [edgeAll, edgeRelStep]; rw [E.edgeOf_eq_iff]
      refine ⟨Or.inl ⟨?_, ?_⟩, rfl⟩
      · apply N.hSlotInj; rw [E.vRelNode_slot, htEq, hnt]; exact Prod.ext rfl hs1.symm
      · apply N.hSlotInj; rw [E.vRelNode_slot]; exact Prod.ext hh12.symm hs2.symm

private noncomputable def edgeAllEquiv (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (N : P9Net E) : (E.AncEdge ⊕ E.SeamEdge ⊕ E.RelStepEdge ⊕ E.TreeEdge) ≃ Fin N.outNumIntEdges :=
  Equiv.ofBijective (E.edgeAll N) ⟨E.edgeAll_injective N, E.edgeAll_surjective N⟩

/-! Port-reading lemmas under decomposed edge assignment `(αA, αS, αR, αT)` -/

private noncomputable def mkAssign (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (N : P9Net E)
    (αA : E.AncEdge → Bool) (αS : E.SeamEdge → Bool)
    (αR : E.RelStepEdge → Bool) (αT : E.TreeEdge → Bool) : Fin N.outNumIntEdges → Bool :=
  fun e => match (E.edgeAllEquiv N).symm e with
    | Sum.inl z => αA z
    | Sum.inr (Sum.inl z) => αS z
    | Sum.inr (Sum.inr (Sum.inl z)) => αR z
    | Sum.inr (Sum.inr (Sum.inr z)) => αT z

private lemma mkAssign_anc (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (N : P9Net E) (αA αS αR αT) (z : E.AncEdge) :
    E.mkAssign N αA αS αR αT (E.edgeAnc N z) = αA z := by
  dsimp only [mkAssign]
  have h : (E.edgeAllEquiv N).symm (E.edgeAnc N z) = Sum.inl z :=
    (E.edgeAllEquiv N).symm_apply_apply (Sum.inl z)
  rw [h]

private lemma mkAssign_seam (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (N : P9Net E) (αA αS αR αT) (z : E.SeamEdge) :
    E.mkAssign N αA αS αR αT (E.edgeSeam N z) = αS z := by
  dsimp only [mkAssign]
  have h : (E.edgeAllEquiv N).symm (E.edgeSeam N z) = Sum.inr (Sum.inl z) :=
    (E.edgeAllEquiv N).symm_apply_apply (Sum.inr (Sum.inl z))
  rw [h]

private lemma mkAssign_rel (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (N : P9Net E) (αA αS αR αT) (z : E.RelStepEdge) :
    E.mkAssign N αA αS αR αT (E.edgeRelStep N z) = αR z := by
  dsimp only [mkAssign]
  have h : (E.edgeAllEquiv N).symm (E.edgeRelStep N z) = Sum.inr (Sum.inr (Sum.inl z)) :=
    (E.edgeAllEquiv N).symm_apply_apply (Sum.inr (Sum.inr (Sum.inl z)))
  rw [h]

private lemma mkAssign_tree (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (N : P9Net E) (αA αS αR αT) (z : E.TreeEdge) :
    E.mkAssign N αA αS αR αT (E.edgeTree N z) = αT z := by
  dsimp only [mkAssign]
  have h : (E.edgeAllEquiv N).symm (E.edgeTree N z) = Sum.inr (Sum.inr (Sum.inr z)) :=
    (E.edgeAllEquiv N).symm_apply_apply (Sum.inr (Sum.inr (Sum.inr z)))
  rw [h]

/-- External leaf bits seen by gather-tree `(h, j)` under `(αA, αS, αR)`. -/
private noncomputable def extLeafOf (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (αA : E.AncEdge → Bool) (αS : E.SeamEdge → Bool) (αR : E.RelStepEdge → Bool)
    (h : Fin E.numHost) (j : Fin M_ch)
    (idx : Fin (E.actLeaf h).card) (p : Fin (max (E.leafW h j idx) E.w_min)) : Bool :=
  let i : Fin (K_anc + K_seam + K_rel) := ((E.actLeaf h).orderIsoOfFin rfl idx).1
  have hiMem : i ∈ E.actLeaf h := ((E.actLeaf h).orderIsoOfFin rfl idx).2
  if h1 : i.1 < K_anc then
    let a : Fin K_anc := ⟨i.1, h1⟩
    have ha : E.ancPres h a = true := by
      simp only [p9_cellActLeafSet, Finset.mem_filter, Finset.mem_univ, true_and] at hiMem
      rw [dif_pos h1] at hiMem; exact hiMem
    have hW : E.leafW h j idx = E.ancChunkW h a j := by
      dsimp only [leafW, p9_cellLeafW]; rw [dif_pos h1]
    αA ⟨((h, a), j), ⟨p.1, by rw [if_pos ha, ← hW]; exact p.2⟩⟩
  else if h2 : i.1 < K_anc + K_seam then
    let r : Fin K_seam := ⟨i.1 - K_anc, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) h2⟩
    have hr : E.seamPres h r = true := by
      simp only [p9_cellActLeafSet, Finset.mem_filter, Finset.mem_univ, true_and] at hiMem
      rw [dif_neg h1, dif_pos h2] at hiMem; exact hiMem
    let hex := E.hSeamCov h r hr
    let es := Classical.choose hex
    have hW : E.leafW h j idx = E.seamW es j := by
      have hW0 : E.leafW h j idx = E.seamChunkW h r j := by
        dsimp only [leafW, p9_cellLeafW]; rw [dif_neg h1, dif_pos h2]
      rw [hW0]
      have hsp := E.hSeamSpec es
      rcases Classical.choose_spec hex with he1 | he2
      · rw [he1] at hsp; exact (hsp.2.2.2.2.2.2.2 j).1
      · rw [he2] at hsp; exact (hsp.2.2.2.2.2.2.2 j).2
    αS ⟨(es, j), ⟨p.1, hW ▸ p.2⟩⟩
  else
    let q : Fin K_rel := ⟨i.1 - (K_anc + K_seam), Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h2) i.2⟩
    have hq : E.hubRelPres h q = true := by
      simp only [p9_cellActLeafSet, Finset.mem_filter, Finset.mem_univ, true_and] at hiMem
      rw [dif_neg h1, dif_neg h2] at hiMem; exact hiMem
    let hex := E.hHubRelCov h q hq
    let ρ := Classical.choose hex
    have hpWm : p.1 < E.w_min := by
      have hW0 : E.leafW h j idx = E.hubRelW h q j := by
        dsimp only [leafW, p9_cellLeafW]; rw [dif_neg h1, dif_neg h2]
      have hLe : E.hubRelW h q j ≤ E.w_min := by
        have hsp := E.hRelEndSpec ρ
        rcases Classical.choose_spec hex with h0 | hL
        · have h1' : (E.relNode ρ ⟨0, Nat.succ_pos _⟩).1 = h := congrArg Prod.fst h0
          have h2' : (E.relNode ρ ⟨0, Nat.succ_pos _⟩).2.2 = q := congrArg (fun z => z.2.2) h0
          have hw := hsp.2.2.2.2.1 j; rw [h1', h2'] at hw; rw [hw]; exact E.hRelW ρ j
        · have h1' : (E.relNode ρ ⟨E.relLen ρ, Nat.lt_succ_self _⟩).1 = h := congrArg Prod.fst hL
          have h2' : (E.relNode ρ ⟨E.relLen ρ, Nat.lt_succ_self _⟩).2.2 = q := congrArg (fun z => z.2.2) hL
          have hw := hsp.2.2.2.2.2.2.2.2.2 j; rw [h1', h2'] at hw; rw [hw]; exact E.hRelW ρ j
      have hm : max (E.leafW h j idx) E.w_min = E.w_min := by rw [hW0]; exact Nat.max_eq_right hLe
      exact lt_of_lt_of_eq p.2 hm
    if E.relNode ρ ⟨0, Nat.succ_pos _⟩ = (h, false, q) then
      αR ⟨(⟨ρ, ⟨0, E.hRelPos ρ⟩⟩, j), ⟨p.1, hpWm⟩⟩
    else
      αR ⟨(⟨ρ, ⟨E.relLen ρ - 1, by have := E.hRelPos ρ; omega⟩⟩, j), ⟨p.1, hpWm⟩⟩

private lemma portRead_of_eq (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (N : P9Net E) (assign : Fin N.outNumIntEdges → Bool) (x : Fin E.nExt → Bool)
    {v v' : Fin N.outNumVerts} (hv : v' = v) (pv' : Fin (N.outDeg v'))
    {idx : ℕ} (hidx : idx = pv'.1) {e : Fin N.outNumIntEdges} (hw : N.outWire v' pv' = Sum.inl e) :
    ∃ hlt : idx < N.outDeg v,
      (match N.outWire v ⟨idx, hlt⟩ with | Sum.inl e' => assign e' | Sum.inr b => x b) = assign e := by
  subst hv
  refine ⟨hidx.symm ▸ pv'.2, ?_⟩
  have hp : (⟨idx, hidx.symm ▸ pv'.2⟩ : Fin (N.outDeg v')) = pv' := Fin.ext hidx
  rw [hp, hw]

private lemma tree_eval_eq (K : Type) [Field K]
    (ancEvalSym :
      ∀ (d_out : ℕ) (refDegs : List ℕ), List Bool →
        ((i : Fin refDegs.length) → (Fin (refDegs[i]) → Bool) → K) → (Fin d_out → Bool) → K)
    (hubEvalSym :
      List Bool → ∀ (k : ℕ) (w : Fin k → ℕ), (∀ i : Fin k, Fin (w i) → Bool) → K)
    (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc) (N : P9Net E)
    (αA : E.AncEdge → Bool) (αS : E.SeamEdge → Bool)
    (αR : E.RelStepEdge → Bool) (αT : E.TreeEdge → Bool)
    (x : Fin E.nExt → Bool)
    (h : Fin E.numHost) (hh : E.hubPres h = true) (j : Fin M_ch)
    (u : Fin (E.nNodes h hh j))
    (refDegs : List ℕ) (refTables : (i : Fin refDegs.length) → (Fin (refDegs[i]) → Bool) → K) :
    let v := E.vTree N h hh j u
    let outAuxV : List Bool := match E.cellSlot (N.outSlot v).1 (N.outSlot v).2 with
      | none => [] | some z => z.2.2.2.1
    let assign := E.mkAssign N αA αS αR αT
    let portBits : Fin (N.outDeg v) → Bool := fun p =>
      match N.outWire v p with | Sum.inl e => assign e | Sum.inr b => x b
    p9_evalSym K D_c M_ch K_anc K_seam K_rel C_D hDc ancEvalSym hubEvalSym
        (N.outDeg v) refDegs outAuxV refTables portBits =
      p9_nodeTable K (E.actLeaf h).card (E.actLeaf_card_pos h hh) (E.leafW h j) E.w_min E.hwm
        (hubEvalSym (E.hubAux h j) (E.actLeaf h).card (E.leafW h j)) u
        (fun e_t _ p => αT ⟨⟨⟨h, hh⟩, j, e_t⟩, p⟩)
        (fun idx _ p => E.extLeafOf αA αS αR h j idx p) := by
  intro v outAuxV assign portBits
  have hAuxEq : outAuxV = false :: true ::
      p9_packTreeAux D_c M_ch (K_anc + K_seam + K_rel) C_D E.w_min (E.col h).1 j.1
        (List.ofFn fun i : Fin (K_anc + K_seam + K_rel) => decide (i ∈ E.actLeaf h))
        (List.ofFn (E.leafW h j))
        (List.ofFn fun i => ((E.leafExt h j i).1.1, (E.leafExt h j i).2.1))
        u.1 (E.hubAux h j) := by
    dsimp only [outAuxV]; rw [E.vTree_slot, E.cellSlot_at_tree]
  rw [hAuxEq, E.evalSym_tree K ancEvalSym hubEvalSym h hh j u]
  dsimp only [p9_evalTreeNode]
  have hEc0 : E.extCnt (N.outSlot v).1 (N.outSlot v).2 = 0 := by
    rw [E.vTree_slot]; dsimp only [P9Env.extCnt]; rw [E.cellSlot_at_tree]
  congr 1
  · -- `edgeBits` matches `αT`
    funext e_t he_t p
    let w := if (E.edgeEnd h hh j e_t).1 = u then (E.edgeEnd h hh j e_t).2 else (E.edgeEnd h hh j e_t).1
    have hNoLoop := (p9_tree (E.actLeaf h).card (E.actLeaf_card_pos h hh) (E.leafW h j) E.w_min E.hwm).hNoLoop e_t
    have hPref := E.treePref_CD_eq h hh j u (E.col h, E.treeSlot h hh j w)
    have hSubEq : (∑ e' ∈ Finset.univ.filter (fun e' : Fin (E.nInt h hh j) =>
        e'.1 < e_t.1 ∧ (((E.edgeEnd h hh j e').1 = u ∧ (E.edgeEnd h hh j e').2 = w) ∨
                        ((E.edgeEnd h hh j e').2 = u ∧ (E.edgeEnd h hh j e').1 = w))), E.edgeW h hh j e') =
        E.treeSubOff h hh j e_t := by
      dsimp only [treeSubOff]; refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext e'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases he_t with h1 | h2
      · have hw : w = (E.edgeEnd h hh j e_t).2 := by simp [w, h1]
        rw [h1, hw]
      · have hne1 : (E.edgeEnd h hh j e_t).1 ≠ u := fun h1 => hNoLoop (h1.trans h2.symm)
        have hw : w = (E.edgeEnd h hh j e_t).1 := by simp [w, hne1]
        rw [h2, hw]
        exact and_congr_right fun _ =>
          ⟨fun h => h.elim (fun ⟨a, b⟩ => Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ => Or.inl ⟨b, a⟩),
           fun h => h.elim (fun ⟨a, b⟩ => Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ => Or.inl ⟨b, a⟩)⟩
    rcases he_t with h1 | h2
    · have hw : w = (E.edgeEnd h hh j e_t).2 := by simp [w, h1]
      have hsp := (E.edgeOf_spec N v (E.vTree N h hh j w)
        (by intro heq; have hs := congrArg (fun z => (N.outSlot z).2) heq
            rw [E.vTree_slot, E.vTree_slot] at hs
            have := E.treeSlot_injective h hh j hs; rw [hw] at this; exact hNoLoop (h1.trans this))
        (by rw [E.vTree_slot, E.vTree_slot]; exact Or.inl rfl)
        (E.treeSubOff h hh j e_t + p.1)
        (by rw [E.vTree_slot, E.vTree_slot, E.treeNbrBW_at_node h hh j u w]
            -- matches `edgeTree` proof
            have hT := E.edgeTree N ⟨⟨⟨h, hh⟩, j, e_t⟩, p⟩
            have hSub := Finset.sum_le_sum_of_subset
              (show insert e_t (Finset.univ.filter (fun e' : Fin (E.nInt h hh j) =>
                e'.1 < e_t.1 ∧ (((E.edgeEnd h hh j e').1 = u ∧ (E.edgeEnd h hh j e').2 = w) ∨
                                ((E.edgeEnd h hh j e').2 = u ∧ (E.edgeEnd h hh j e').1 = w)))) ⊆
                Finset.univ.filter (fun e' : Fin (E.nInt h hh j) =>
                  ((E.edgeEnd h hh j e').1 = u ∧ (E.edgeEnd h hh j e').2 = w) ∨
                  ((E.edgeEnd h hh j e').2 = u ∧ (E.edgeEnd h hh j e').1 = w)) by
                intro y hy; rcases Finset.mem_insert.mp hy with rfl | hy'
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨h1, hw.symm⟩⟩
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy').2.2⟩)
              (f := E.edgeW h hh j)
            rw [Finset.sum_insert (by simp)] at hSub
            rw [← hSubEq]; exact Nat.lt_of_lt_of_le (Nat.add_comm _ _ ▸ Nat.add_lt_add_right p.2 _) hSub)).1
      rcases hsp with ⟨pv, _, hpv, _, hwire, _⟩
      have hIdxEq : (∑ cs' ∈ Finset.univ.filter (fun cs' : Fin C_D × Fin D_c =>
            cs'.1.1 * D_c + cs'.2.1 < (E.myColCD h).1 * D_c + (E.treeSlot h hh j w).1),
          p9_treeNbrBW_CD hDc (E.myColCD h) j (E.actLeaf h) (E.actLeaf_card_pos h hh)
            (E.leafW h j) E.w_min E.hwm (E.leafExtCD h j) u cs') +
          (∑ e' ∈ Finset.univ.filter (fun e' : Fin (E.nInt h hh j) =>
            e'.1 < e_t.1 ∧ (((E.edgeEnd h hh j e').1 = u ∧ (E.edgeEnd h hh j e').2 = w) ∨
                            ((E.edgeEnd h hh j e').2 = u ∧ (E.edgeEnd h hh j e').1 = w))), E.edgeW h hh j e') +
          p.1 = pv.1 := by
        rw [hPref, hSubEq, hpv, hEc0, zero_add, E.vTree_slot, E.vTree_slot, add_assoc]
      rw [dif_pos (hIdxEq.symm ▸ pv.2)]
      have hpEq : (⟨_, hIdxEq.symm ▸ pv.2⟩ : Fin (N.outDeg v)) = pv := Fin.ext hIdxEq
      dsimp only [portBits]; rw [hpEq, hwire]
      have hEdgeMatch : ∀ hne hadj hoff,
          E.edgeOf N v (E.vTree N h hh j w) hne hadj (E.treeSubOff h hh j e_t + p.1) hoff =
          E.edgeTree N ⟨⟨⟨h, hh⟩, j, e_t⟩, p⟩ := by
        intro _ _ _; dsimp only [edgeTree]; rw [E.edgeOf_eq_iff]
        exact ⟨Or.inl ⟨by rw [h1], by rw [hw]⟩, rfl⟩
      rw [hEdgeMatch]; exact E.mkAssign_tree N αA αS αR αT ⟨⟨⟨h, hh⟩, j, e_t⟩, p⟩
    · have hne1 : (E.edgeEnd h hh j e_t).1 ≠ u := fun h1 => hNoLoop (h1.trans h2.symm)
      have hw : w = (E.edgeEnd h hh j e_t).1 := by simp [w, hne1]
      have hsp := (E.edgeOf_spec N v (E.vTree N h hh j w)
        (by intro heq; have hs := congrArg (fun z => (N.outSlot z).2) heq
            rw [E.vTree_slot, E.vTree_slot] at hs
            have := E.treeSlot_injective h hh j hs; rw [hw] at this; exact hNoLoop (this.symm.trans h2.symm))
        (by rw [E.vTree_slot, E.vTree_slot]; exact Or.inl rfl)
        (E.treeSubOff h hh j e_t + p.1)
        (by rw [E.vTree_slot, E.vTree_slot, E.treeNbrBW_at_node h hh j u w]
            have hSub := Finset.sum_le_sum_of_subset
              (show insert e_t (Finset.univ.filter (fun e' : Fin (E.nInt h hh j) =>
                e'.1 < e_t.1 ∧ (((E.edgeEnd h hh j e').1 = u ∧ (E.edgeEnd h hh j e').2 = w) ∨
                                ((E.edgeEnd h hh j e').2 = u ∧ (E.edgeEnd h hh j e').1 = w)))) ⊆
                Finset.univ.filter (fun e' : Fin (E.nInt h hh j) =>
                  ((E.edgeEnd h hh j e').1 = u ∧ (E.edgeEnd h hh j e').2 = w) ∨
                  ((E.edgeEnd h hh j e').2 = u ∧ (E.edgeEnd h hh j e').1 = w)) by
                intro y hy; rcases Finset.mem_insert.mp hy with rfl | hy'
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨h2, hw.symm⟩⟩
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy').2.2⟩)
              (f := E.edgeW h hh j)
            rw [Finset.sum_insert (by simp)] at hSub
            rw [← hSubEq]; exact Nat.lt_of_lt_of_le (Nat.add_comm _ _ ▸ Nat.add_lt_add_right p.2 _) hSub)).1
      rcases hsp with ⟨pv, _, hpv, _, hwire, _⟩
      have hIdxEq : (∑ cs' ∈ Finset.univ.filter (fun cs' : Fin C_D × Fin D_c =>
            cs'.1.1 * D_c + cs'.2.1 < (E.myColCD h).1 * D_c + (E.treeSlot h hh j w).1),
          p9_treeNbrBW_CD hDc (E.myColCD h) j (E.actLeaf h) (E.actLeaf_card_pos h hh)
            (E.leafW h j) E.w_min E.hwm (E.leafExtCD h j) u cs') +
          (∑ e' ∈ Finset.univ.filter (fun e' : Fin (E.nInt h hh j) =>
            e'.1 < e_t.1 ∧ (((E.edgeEnd h hh j e').1 = u ∧ (E.edgeEnd h hh j e').2 = w) ∨
                            ((E.edgeEnd h hh j e').2 = u ∧ (E.edgeEnd h hh j e').1 = w))), E.edgeW h hh j e') +
          p.1 = pv.1 := by
        rw [hPref, hSubEq, hpv, hEc0, zero_add, E.vTree_slot, E.vTree_slot, add_assoc]
      rw [dif_pos (hIdxEq.symm ▸ pv.2)]
      have hpEq : (⟨_, hIdxEq.symm ▸ pv.2⟩ : Fin (N.outDeg v)) = pv := Fin.ext hIdxEq
      dsimp only [portBits]; rw [hpEq, hwire]
      have hEdgeMatch : ∀ hne hadj hoff,
          E.edgeOf N v (E.vTree N h hh j w) hne hadj (E.treeSubOff h hh j e_t + p.1) hoff =
          E.edgeTree N ⟨⟨⟨h, hh⟩, j, e_t⟩, p⟩ := by
        intro _ _ _; dsimp only [edgeTree]; rw [E.edgeOf_eq_iff]
        exact ⟨Or.inr ⟨by rw [h2], by rw [hw]⟩, rfl⟩
      rw [hEdgeMatch]; exact E.mkAssign_tree N αA αS αR αT ⟨⟨⟨h, hh⟩, j, e_t⟩, p⟩
  · -- `leafBits` matches `extLeafOf`
    funext idx hidx p
    subst hidx
    have hPref := E.treePref_CD_eq h hh j (E.leafIdx h hh j idx) (E.leafExt h j idx)
    set i := ((E.actLeaf h).orderIsoOfFin rfl idx).1
    have hiMem : i ∈ E.actLeaf h := ((E.actLeaf h).orderIsoOfFin rfl idx).2
    have hIdxEq : idx = E.leafIdxOf h i hiMem := by
      dsimp only [leafIdxOf, i]; exact (((E.actLeaf h).orderIsoOfFin rfl).symm_apply_apply idx).symm
    have hiSpec := hiMem
    simp only [p9_cellActLeafSet, Finset.mem_filter, Finset.mem_univ, true_and] at hiSpec
    dsimp only [extLeafOf]
    by_cases h1 : i.1 < K_anc
    · rw [dif_pos h1] at hiSpec ⊢
      let a : Fin K_anc := ⟨i.1, h1⟩
      have hExt : E.leafExt h j idx = (E.col h, E.ancSlot a) := by
        dsimp only [leafExt, p9_cellLeafExtCS]; rw [dif_pos h1]
      have hW : E.leafW h j idx = E.ancChunkW h a j := by
        dsimp only [leafW, p9_cellLeafW]; rw [dif_pos h1]
      let z : E.AncEdge := ⟨((h, a), j), ⟨p.1, by rw [if_pos hiSpec, ← hW]; exact p.2⟩⟩
      have hsp := (E.edgeOf_spec N (E.vAnc N h a hiSpec) v
        (by intro heq; have hs := congrArg (fun z => (N.outSlot z).2.1) heq
            rw [E.vAnc_slot, E.vTree_slot] at hs; dsimp only [ancSlot, treeSlot, p9_chunkBase] at hs
            have := a.2; omega)
        (by rw [E.vAnc_slot, E.vTree_slot]; exact Or.inl rfl) p.1
        (by rw [E.vAnc_slot, E.vTree_slot]
            have hL := E.treeNbrBW_at_leaf h hh j idx; rw [hExt, hW] at hL
            have hsym := E.nbrBW_sym h (E.treeSlot h hh j (E.leafIdx h hh j idx)) (E.col h) (E.ancSlot a)
              (by dsimp only [occ]; rw [E.cellSlot_at_tree]; rfl) (by rw [hL]; have := E.hwm; omega)
            rcases hsym with ⟨h', hadj', hcol', _, hEqBW⟩
            have hh' : h' = h := E.unique_nbr hadj' (Or.inl rfl) hcol'
            rw [hh', hL] at hEqBW; rw [hEqBW, ← hW]; exact p.2)).1
      rcases hsp with ⟨_, pv, _, hpv, _, hwire⟩
      have hIdxEq' : (∑ cs' ∈ Finset.univ.filter (fun cs' : Fin C_D × Fin D_c =>
            cs'.1.1 * D_c + cs'.2.1 < (E.leafExtCD h j idx).1.1 * D_c + (E.leafExtCD h j idx).2.1),
          p9_treeNbrBW_CD hDc (E.myColCD h) j (E.actLeaf h) (E.actLeaf_card_pos h hh)
            (E.leafW h j) E.w_min E.hwm (E.leafExtCD h j) (E.leafIdx h hh j idx) cs') + p.1 = pv.1 := by
        rw [hPref, hpv, hEc0, zero_add, E.vAnc_slot, E.vTree_slot, hExt]
      rw [dif_pos (hIdxEq'.symm ▸ pv.2)]
      have hpEq : (⟨_, hIdxEq'.symm ▸ pv.2⟩ : Fin (N.outDeg v)) = pv := Fin.ext hIdxEq'
      dsimp only [portBits]; rw [hpEq, hwire]
      have hEdgeMatch : ∀ hne hadj hoff,
          E.edgeOf N (E.vAnc N h a hiSpec) v hne hadj p.1 hoff = E.edgeAnc N z := by
        intro _ _ _; dsimp only [edgeAnc, z]; rw [E.edgeOf_eq_iff]
        refine ⟨Or.inl ⟨rfl, ?_⟩, rfl⟩
        apply N.hSlotInj; rw [E.vTree_slot, E.vTree_slot]
        refine Prod.ext rfl (Fin.ext ?_)
        have hSlotL : (E.treeSlot h hh j (E.leafIdx h hh j idx)).1 =
            p9_chunkBase K_anc (K_anc + K_seam + K_rel) K_rel j + i.1 := by
          calc (E.treeSlot h hh j (E.leafIdx h hh j idx)).1
              = (E.treeSlot h hh j (E.leafIdx h hh j (E.leafIdxOf h i hiMem))).1 :=
                  congrArg (fun idx' => (E.treeSlot h hh j (E.leafIdx h hh j idx')).1) hIdxEq
            _ = p9_chunkBase K_anc (K_anc + K_seam + K_rel) K_rel j + i.1 := E.treeSlot_leafIdxOf h hh j i hiMem
        rw [hSlotL, E.treeSlot_leafIdxOf]
      rw [hEdgeMatch]; exact E.mkAssign_anc N αA αS αR αT z
    · rw [dif_neg h1] at hiSpec ⊢
      by_cases h2 : i.1 < K_anc + K_seam
      · rw [dif_pos h2] at hiSpec ⊢
        let r : Fin K_seam := ⟨i.1 - K_anc, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) h2⟩
        let es := Classical.choose (E.hSeamCov h r hiSpec)
        have hes := Classical.choose_spec (E.hSeamCov h r hiSpec)
        have hspS := E.hSeamSpec es
        have hExt : E.leafExt h j idx = (E.seamNbrCol h r, E.seamSlot j (E.seamNbrIdx h r)) := by
          dsimp only [leafExt, p9_cellLeafExtCS]; rw [dif_neg h1, dif_pos h2]
        have hW0 : E.leafW h j idx = E.seamChunkW h r j := by
          dsimp only [leafW, p9_cellLeafW]; rw [dif_neg h1, dif_pos h2]
        have hW : E.leafW h j idx = E.seamW es j := by
          rw [hW0]; rcases hes with he1 | he2
          · rw [he1] at hspS; exact (hspS.2.2.2.2.2.2.2 j).1
          · rw [he2] at hspS; exact (hspS.2.2.2.2.2.2.2 j).2
        let z : E.SeamEdge := ⟨(es, j), ⟨p.1, hW ▸ p.2⟩⟩
        have hSlotSelf : E.treeSlot h hh j (E.leafIdx h hh j idx) = E.seamSlot j r := by
          apply Fin.ext; rw [hIdxEq, E.treeSlot_leafIdxOf]; dsimp only [seamSlot, r]; omega
        -- Use `edgeOf_spec` on `edgeSeam N z`!
        let p₁ := (E.seamEnd es).1; let p₂ := (E.seamEnd es).2
        have hh₁ : E.hubPres p₁.1 = true := E.hSeamHub p₁.1 p₁.2 hspS.2.1
        have hh₂ : E.hubPres p₂.1 = true := E.hSeamHub p₂.1 p₂.2 hspS.2.2.1
        let v₁ := E.vTree N p₁.1 hh₁ j (E.leafIdx p₁.1 hh₁ j (E.leafIdxOf p₁.1 _ (E.mem_actLeaf_seam p₁.1 p₁.2 hspS.2.1)))
        let v₂ := E.vTree N p₂.1 hh₂ j (E.leafIdx p₂.1 hh₂ j (E.leafIdxOf p₂.1 _ (E.mem_actLeaf_seam p₂.1 p₂.2 hspS.2.2.1)))
        have hS1 : E.treeSlot p₁.1 hh₁ j (E.leafIdx p₁.1 hh₁ j (E.leafIdxOf p₁.1 _ (E.mem_actLeaf_seam p₁.1 p₁.2 hspS.2.1))) = E.seamSlot j p₁.2 := by
          apply Fin.ext; rw [E.treeSlot_leafIdxOf]; dsimp only [seamSlot]; omega
        have hS2 : E.treeSlot p₂.1 hh₂ j (E.leafIdx p₂.1 hh₂ j (E.leafIdxOf p₂.1 _ (E.mem_actLeaf_seam p₂.1 p₂.2 hspS.2.2.1))) = E.seamSlot j p₂.2 := by
          apply Fin.ext; rw [E.treeSlot_leafIdxOf]; dsimp only [seamSlot]; omega
        have hESpec := (E.edgeOf_spec N v₁ v₂
          (by intro heq; have hh := congrArg (fun w => (N.outSlot w).1) heq
              rw [E.vTree_slot, E.vTree_slot] at hh
              have ha := hspS.1; rw [hh, E.hadj_irref] at ha; exact absurd ha (by decide))
          (by rw [E.vTree_slot, E.vTree_slot]; exact Or.inr hspS.1) p.1
          (by rw [E.vTree_slot, E.vTree_slot, hS2]
              have hE1 : E.leafExt p₁.1 j (E.leafIdxOf p₁.1 _ (E.mem_actLeaf_seam p₁.1 p₁.2 hspS.2.1)) =
                  (E.col p₂.1, E.seamSlot j p₂.2) := by
                rw [E.leafExt_seam p₁.1 j p₁.2 hspS.2.1, hspS.2.2.2.1, hspS.2.2.2.2.1]
              have hW1 : E.leafW p₁.1 j (E.leafIdxOf p₁.1 _ (E.mem_actLeaf_seam p₁.1 p₁.2 hspS.2.1)) = E.seamW es j := by
                rw [E.leafW_seam p₁.1 j p₁.2 hspS.2.1]; exact (hspS.2.2.2.2.2.2.2 j).1
              rw [← hE1, E.treeNbrBW_at_leaf, hW1, ← hW]; exact p.2)).1
        rcases hESpec with ⟨pv₁, pv₂, hpv₁, hpv₂, hwire₁, hwire₂⟩
        rcases hes with he1 | he2
        · have hvEq : v = v₁ := by
            apply N.hSlotInj; rw [E.vTree_slot, E.vTree_slot, hSlotSelf, hS1]
            exact Prod.ext (congrArg (fun p : Fin E.numHost × Fin K_seam => p.1) he1.symm)
              (congrArg (fun p : Fin E.numHost × Fin K_seam => E.seamSlot j p.2) he1.symm)
          have hExtEq : E.leafExt h j idx = (E.col (N.outSlot v₂).1, (N.outSlot v₂).2) := by
            rw [hExt, E.vTree_slot, hS2]
            have hc := hspS.2.2.2.1; have hr' := hspS.2.2.2.2.1
            rw [he1] at hc hr'; rw [hc, hr']
          have hIdxEq' : (∑ cs' ∈ Finset.univ.filter (fun cs' : Fin C_D × Fin D_c =>
                cs'.1.1 * D_c + cs'.2.1 < (E.leafExtCD h j idx).1.1 * D_c + (E.leafExtCD h j idx).2.1),
              p9_treeNbrBW_CD hDc (E.myColCD h) j (E.actLeaf h) (E.actLeaf_card_pos h hh)
                (E.leafW h j) E.w_min E.hwm (E.leafExtCD h j) (E.leafIdx h hh j idx) cs') + p.1 = pv₁.1 := by
            rw [hPref, hpv₁, ← hvEq, hEc0, zero_add, hExtEq, E.vTree_slot, E.vTree_slot]
          obtain ⟨hlt, hread⟩ := E.portRead_of_eq N assign x hvEq.symm pv₁ hIdxEq' hwire₁
          rw [dif_pos hlt]; dsimp only [portBits]; rw [hread]
          have hEdgeMatch : ∀ hne hadj hoff, E.edgeOf N v₁ v₂ hne hadj p.1 hoff = E.edgeSeam N z :=
            fun _ _ _ => rfl
          rw [hEdgeMatch]
          exact E.mkAssign_seam N αA αS αR αT z
        · have hvEq : v = v₂ := by
            apply N.hSlotInj; rw [E.vTree_slot, E.vTree_slot, hSlotSelf, hS2]
            exact Prod.ext (congrArg (fun p : Fin E.numHost × Fin K_seam => p.1) he2.symm)
              (congrArg (fun p : Fin E.numHost × Fin K_seam => E.seamSlot j p.2) he2.symm)
          have hExtEq : E.leafExt h j idx = (E.col (N.outSlot v₁).1, (N.outSlot v₁).2) := by
            rw [hExt, E.vTree_slot, hS1]
            have hc := hspS.2.2.2.2.2.1; have hr' := hspS.2.2.2.2.2.2.1
            rw [he2] at hc hr'; rw [hc, hr']
          have hIdxEq' : (∑ cs' ∈ Finset.univ.filter (fun cs' : Fin C_D × Fin D_c =>
                cs'.1.1 * D_c + cs'.2.1 < (E.leafExtCD h j idx).1.1 * D_c + (E.leafExtCD h j idx).2.1),
              p9_treeNbrBW_CD hDc (E.myColCD h) j (E.actLeaf h) (E.actLeaf_card_pos h hh)
                (E.leafW h j) E.w_min E.hwm (E.leafExtCD h j) (E.leafIdx h hh j idx) cs') + p.1 = pv₂.1 := by
            rw [hPref, hpv₂, ← hvEq, hEc0, zero_add, hExtEq, E.vTree_slot, E.vTree_slot]
          obtain ⟨hlt, hread⟩ := E.portRead_of_eq N assign x hvEq.symm pv₂ hIdxEq' hwire₂
          rw [dif_pos hlt]; dsimp only [portBits]; rw [hread]
          have hEdgeMatch : ∀ hne hadj hoff, E.edgeOf N v₁ v₂ hne hadj p.1 hoff = E.edgeSeam N z :=
            fun _ _ _ => rfl
          rw [hEdgeMatch]
          exact E.mkAssign_seam N αA αS αR αT z
      · -- Hub-relay leaf `q`
        rw [dif_neg h2] at hiSpec ⊢
        let q : Fin K_rel := ⟨i.1 - (K_anc + K_seam), Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h2) i.2⟩
        let ρ := Classical.choose (E.hHubRelCov h q hiSpec)
        have hρ := Classical.choose_spec (E.hHubRelCov h q hiSpec)
        have hspR := E.hRelEndSpec ρ
        have hExt : E.leafExt h j idx =
            (E.hubRelNbrCol h q, p9_relSlot hDc j (E.hubRelNbrIsPass h q) (E.hubRelNbrIdx h q)) := by
          dsimp only [leafExt, p9_cellLeafExtCS]; rw [dif_neg h1, dif_neg h2]
        have hSlotSelf : E.treeSlot h hh j (E.leafIdx h hh j idx) = p9_relSlot hDc j false q := by
          apply Fin.ext; rw [hIdxEq, E.treeSlot_leafIdxOf]
          simp only [p9_relSlot, Bool.false_eq_true, ↓reduceIte, q]; omega
        have hpWm : p.1 < E.w_min := by
          have hW0 : E.leafW h j idx = E.hubRelW h q j := by
            dsimp only [leafW, p9_cellLeafW]; rw [dif_neg h1, dif_neg h2]
          have hLe : E.hubRelW h q j ≤ E.w_min := by
            rcases hρ with h0 | hL
            · have h1' : (E.relNode ρ ⟨0, Nat.succ_pos _⟩).1 = h := congrArg Prod.fst h0
              have h2' : (E.relNode ρ ⟨0, Nat.succ_pos _⟩).2.2 = q := congrArg (fun z => z.2.2) h0
              have hw := hspR.2.2.2.2.1 j; rw [h1', h2'] at hw; rw [hw]; exact E.hRelW ρ j
            · have h1' : (E.relNode ρ ⟨E.relLen ρ, Nat.lt_succ_self _⟩).1 = h := congrArg Prod.fst hL
              have h2' : (E.relNode ρ ⟨E.relLen ρ, Nat.lt_succ_self _⟩).2.2 = q := congrArg (fun z => z.2.2) hL
              have hw := hspR.2.2.2.2.2.2.2.2.2 j; rw [h1', h2'] at hw; rw [hw]; exact E.hRelW ρ j
          have hm : max (E.leafW h j idx) E.w_min = E.w_min := by rw [hW0]; exact Nat.max_eq_right hLe
          exact lt_of_lt_of_eq p.2 hm
        by_cases h0 : E.relNode ρ ⟨0, Nat.succ_pos _⟩ = (h, false, q)
        · rw [if_pos h0]
          let t0 : Fin (E.relLen ρ) := ⟨0, E.hRelPos ρ⟩
          let z : E.RelStepEdge := ⟨(⟨ρ, t0⟩, j), ⟨p.1, hpWm⟩⟩
          let v₁ := E.vRelNode N ρ j ⟨0, Nat.succ_pos _⟩
          let v₂ := E.vRelNode N ρ j ⟨1, Nat.lt_succ_of_le (E.hRelPos ρ)⟩
          have hst := E.relStep_sym ρ j t0
          have hvEq : v = v₁ := by
            apply N.hSlotInj; rw [E.vTree_slot, E.vRelNode_slot, h0, hSlotSelf]
          have hExtEq : E.leafExt h j idx = (E.col (N.outSlot v₂).1, (N.outSlot v₂).2) := by
            rw [hExt, E.vRelNode_slot]
            have h1' : (E.relNode ρ ⟨0, Nat.succ_pos _⟩).1 = h := congrArg Prod.fst h0
            have h2' : (E.relNode ρ ⟨0, Nat.succ_pos _⟩).2.2 = q := congrArg (fun z => z.2.2) h0
            have hc := hspR.2.1; have hp := hspR.2.2.1; have hi := hspR.2.2.2.1
            rw [h1', h2'] at hc hp hi; rw [hc, hp, hi]
          have hESpec := (E.edgeOf_spec N v₁ v₂
            (by intro heq; have hh := congrArg (fun w => (N.outSlot w).1) heq
                rw [E.vRelNode_slot, E.vRelNode_slot] at hh
                have ha := hst.1; rw [hh, E.hadj_irref] at ha; exact absurd ha (by decide))
            (by rw [E.vRelNode_slot, E.vRelNode_slot]; exact Or.inr hst.1) p.1
            (by rw [E.vRelNode_slot, E.vRelNode_slot, hst.2.2.2.1]; exact hpWm)).1
          rcases hESpec with ⟨pv₁, _, hpv₁, _, hwire₁, _⟩
          have hIdxEq' : (∑ cs' ∈ Finset.univ.filter (fun cs' : Fin C_D × Fin D_c =>
                cs'.1.1 * D_c + cs'.2.1 < (E.leafExtCD h j idx).1.1 * D_c + (E.leafExtCD h j idx).2.1),
              p9_treeNbrBW_CD hDc (E.myColCD h) j (E.actLeaf h) (E.actLeaf_card_pos h hh)
                (E.leafW h j) E.w_min E.hwm (E.leafExtCD h j) (E.leafIdx h hh j idx) cs') + p.1 = pv₁.1 := by
            rw [hPref, hpv₁, ← hvEq, hEc0, zero_add, E.vTree_slot, hExtEq]
          obtain ⟨hlt, hread⟩ := E.portRead_of_eq N assign x hvEq.symm pv₁ hIdxEq' hwire₁
          rw [dif_pos hlt]; dsimp only [portBits]; rw [hread]
          exact E.mkAssign_rel N αA αS αR αT z
        · rw [if_neg h0]
          have hL : E.relNode ρ ⟨E.relLen ρ, Nat.lt_succ_self _⟩ = (h, false, q) := hρ.resolve_left h0
          have hposL := E.hRelPos ρ
          let tL : Fin (E.relLen ρ) := ⟨E.relLen ρ - 1, by omega⟩
          let z : E.RelStepEdge := ⟨(⟨ρ, tL⟩, j), ⟨p.1, hpWm⟩⟩
          let v₁ := E.vRelNode N ρ j ⟨tL.1, Nat.lt_succ_of_lt tL.2⟩
          let v₂ := E.vRelNode N ρ j ⟨tL.1 + 1, Nat.succ_lt_succ tL.2⟩
          have hLEq : (⟨tL.1 + 1, Nat.succ_lt_succ tL.2⟩ : Fin (E.relLen ρ + 1)) =
              ⟨E.relLen ρ, Nat.lt_succ_self _⟩ := Fin.ext (by dsimp only [tL]; omega)
          have hst := E.relStep_sym ρ j tL
          have hvEq : v = v₂ := by
            apply N.hSlotInj; rw [E.vTree_slot, E.vRelNode_slot, hLEq, hL, hSlotSelf]
          have hExtEq : E.leafExt h j idx = (E.col (N.outSlot v₁).1, (N.outSlot v₁).2) := by
            rw [hExt, E.vRelNode_slot]
            have h1' : (E.relNode ρ ⟨E.relLen ρ, Nat.lt_succ_self _⟩).1 = h := congrArg Prod.fst hL
            have h2' : (E.relNode ρ ⟨E.relLen ρ, Nat.lt_succ_self _⟩).2.2 = q := congrArg (fun z => z.2.2) hL
            have hc := hspR.2.2.2.2.2.2.1; have hp := hspR.2.2.2.2.2.2.2.1; have hi := hspR.2.2.2.2.2.2.2.2.1
            rw [h1', h2'] at hc hp hi; rw [hc, hp, hi]
          have hESpec := (E.edgeOf_spec N v₁ v₂
            (by intro heq; have hh := congrArg (fun w => (N.outSlot w).1) heq
                rw [E.vRelNode_slot, E.vRelNode_slot] at hh
                have ha := hst.1; rw [hh, E.hadj_irref] at ha; exact absurd ha (by decide))
            (by rw [E.vRelNode_slot, E.vRelNode_slot]; exact Or.inr hst.1) p.1
            (by rw [E.vRelNode_slot, E.vRelNode_slot, hst.2.2.2.1]; exact hpWm)).1
          rcases hESpec with ⟨_, pv₂, _, hpv₂, _, hwire₂⟩
          have hIdxEq' : (∑ cs' ∈ Finset.univ.filter (fun cs' : Fin C_D × Fin D_c =>
                cs'.1.1 * D_c + cs'.2.1 < (E.leafExtCD h j idx).1.1 * D_c + (E.leafExtCD h j idx).2.1),
              p9_treeNbrBW_CD hDc (E.myColCD h) j (E.actLeaf h) (E.actLeaf_card_pos h hh)
                (E.leafW h j) E.w_min E.hwm (E.leafExtCD h j) (E.leafIdx h hh j idx) cs') + p.1 = pv₂.1 := by
            rw [hPref, hpv₂, ← hvEq, hEc0, zero_add, E.vTree_slot, hExtEq]
          obtain ⟨hlt, hread⟩ := E.portRead_of_eq N assign x hvEq.symm pv₂ hIdxEq' hwire₂
          rw [dif_pos hlt]; dsimp only [portBits]; rw [hread]
          exact E.mkAssign_rel N αA αS αR αT z

private lemma pass_eval_eq (K : Type) [Field K]
    (ancEvalSym :
      ∀ (d_out : ℕ) (refDegs : List ℕ), List Bool →
        ((i : Fin refDegs.length) → (Fin (refDegs[i]) → Bool) → K) → (Fin d_out → Bool) → K)
    (hubEvalSym :
      List Bool → ∀ (k : ℕ) (w : Fin k → ℕ), (∀ i : Fin k, Fin (w i) → Bool) → K)
    (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc) (N : P9Net E)
    (αA : E.AncEdge → Bool) (αS : E.SeamEdge → Bool)
    (αR : E.RelStepEdge → Bool) (αT : E.TreeEdge → Bool)
    (x : Fin E.nExt → Bool)
    (ρ : Fin E.nRelays) (t : Fin (E.relLen ρ - 1)) (j : Fin M_ch)
    (refDegs : List ℕ) (refTables : (i : Fin refDegs.length) → (Fin (refDegs[i]) → Bool) → K) :
    let t1 : Fin (E.relLen ρ + 1) := ⟨t.1 + 1, by have := t.2; omega⟩
    let ht0 : 0 < t1.1 := Nat.succ_pos _
    let htL : t1.1 < E.relLen ρ := by have := t.2; have := E.hRelPos ρ; dsimp only [t1]; omega
    let nt := E.relNode ρ t1
    let hp : E.passPres nt.1 nt.2.2 = true := (E.hRelPassSpec ρ t1 ht0 htL).1
    let v := E.vPass N nt.1 j nt.2.2 hp
    let outAuxV : List Bool := match E.cellSlot (N.outSlot v).1 (N.outSlot v).2 with
      | none => [] | some z => z.2.2.2.1
    let assign := E.mkAssign N αA αS αR αT
    let portBits : Fin (N.outDeg v) → Bool := fun p =>
      match N.outWire v p with | Sum.inl e => assign e | Sum.inr b => x b
    p9_evalSym K D_c M_ch K_anc K_seam K_rel C_D hDc ancEvalSym hubEvalSym
        (N.outDeg v) refDegs outAuxV refTables portBits =
      if ∀ k : Fin E.w_min,
          αR ⟨(⟨ρ, ⟨t.1, by have := t.2; omega⟩⟩, j), k⟩ =
          αR ⟨(⟨ρ, ⟨t.1 + 1, htL⟩⟩, j), k⟩ then 1 else 0 := by
  intro t1 ht0 htL nt hp v outAuxV assign portBits
  have hAuxEq : outAuxV = [true, false] := by
    dsimp only [outAuxV]; rw [E.vPass_slot, E.cellSlot_at_pass nt.1 j nt.2.2 hp]
  have hDegEq : N.outDeg v = 2 * E.w_min := by
    have hsp := (Classical.choose_spec (N.hSome nt.1 (E.passSlot j nt.2.2)
      (by dsimp only [occ]; rw [E.cellSlot_at_pass nt.1 j nt.2.2 hp]; rfl))).2.2.1
    change N.outDeg v = _ at hsp
    have hec0 : E.extCnt nt.1 (E.passSlot j nt.2.2) = 0 := by
      dsimp only [P9Env.extCnt]; rw [E.cellSlot_at_pass nt.1 j nt.2.2 hp]
    rw [hsp, hec0, zero_add, (E.pass_ends_props nt.1 j nt.2.2 hp).2.2.2.2.1]
  have hEc0 : E.extCnt (N.outSlot v).1 (N.outSlot v).2 = 0 := by
    rw [E.vPass_slot]; dsimp only [P9Env.extCnt]; rw [E.cellSlot_at_pass nt.1 j nt.2.2 hp]
  rw [hAuxEq]; dsimp only [p9_evalSym]
  have hpp := E.pass_ends_props nt.1 j nt.2.2 hp
  have hspR := E.hRelPassSpec ρ t1 ht0 htL
  let t0 : Fin (E.relLen ρ) := ⟨t.1, by have := t.2; omega⟩
  let t1' : Fin (E.relLen ρ) := ⟨t.1 + 1, htL⟩
  let vp := E.vRelNode N ρ j ⟨t.1, Nat.lt_succ_of_lt t0.2⟩
  let vm := E.vRelNode N ρ j t1
  let vn := E.vRelNode N ρ j ⟨t.1 + 2, Nat.succ_lt_succ htL⟩
  have hvm : vm = v := by
    apply N.hSlotInj; rw [E.vRelNode_slot, E.vPass_slot]
    have htTrue : nt.2.1 = true := E.hRelMidTrue ρ t1 ht0 htL
    simp only [nt, passSlot, htTrue]
  have hcs0 : (E.col (N.outSlot vp).1, (N.outSlot vp).2) =
      ((E.passEnd nt.1 nt.2.2 0).1, p9_relSlot hDc j (E.passEnd nt.1 nt.2.2 0).2.1 (E.passEnd nt.1 nt.2.2 0).2.2) := by
    rw [E.vRelNode_slot]
    have h0 := hspR.2.1
    have hSub : (⟨t1.1 - 1, Nat.lt_succ_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) htL)⟩ : Fin (E.relLen ρ + 1)) =
        ⟨t.1, Nat.lt_succ_of_lt t0.2⟩ := Fin.ext (by dsimp only [t1]; omega)
    rw [hSub] at h0; rw [h0]
  have hcs1 : (E.col (N.outSlot vn).1, (N.outSlot vn).2) =
      ((E.passEnd nt.1 nt.2.2 1).1, p9_relSlot hDc j (E.passEnd nt.1 nt.2.2 1).2.1 (E.passEnd nt.1 nt.2.2 1).2.2) := by
    rw [E.vRelNode_slot, hspR.2.2]
  have hLexNe : (E.col (N.outSlot vp).1).1 * D_c + (N.outSlot vp).2.1 ≠
      (E.col (N.outSlot vn).1).1 * D_c + (N.outSlot vn).2.1 := by
    intro heq
    have hD : 0 < D_c := E.dc_pos
    have h1 := (N.outSlot vp).2.2; have h2 := (N.outSlot vn).2.2
    have hDiv := congrArg (· / D_c) heq
    rw [Nat.add_comm ((E.col (N.outSlot vp).1).1 * _), Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt h1, zero_add,
        Nat.add_comm ((E.col (N.outSlot vn).1).1 * _), Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt h2, zero_add] at hDiv
    have hPairEq : (E.col (N.outSlot vp).1, (N.outSlot vp).2) = (E.col (N.outSlot vn).1, (N.outSlot vn).2) :=
      Prod.ext (Fin.ext hDiv) (Fin.ext (by rw [hDiv] at heq; exact Nat.add_left_cancel heq))
    rw [hcs0, hcs1] at hPairEq
    exact hpp.1 hPairEq
  set pref0 := ∑ cs' ∈ Finset.univ.filter (fun cs' : Fin E.numCols × Fin D_c =>
      cs'.1.1 * D_c + cs'.2.1 < (E.col (N.outSlot vp).1).1 * D_c + (N.outSlot vp).2.1),
    E.nbrBW nt.1 (E.passSlot j nt.2.2) cs'
  set pref1 := ∑ cs' ∈ Finset.univ.filter (fun cs' : Fin E.numCols × Fin D_c =>
      cs'.1.1 * D_c + cs'.2.1 < (E.col (N.outSlot vn).1).1 * D_c + (N.outSlot vn).2.1),
    E.nbrBW nt.1 (E.passSlot j nt.2.2) cs'
  have hRead0 : ∀ k : Fin E.w_min,
      ∃ hlt : pref0 + k.1 < N.outDeg v, portBits ⟨pref0 + k.1, hlt⟩ = αR ⟨(⟨ρ, t0⟩, j), k⟩ := by
    intro k
    have hst := E.relStep_sym ρ j t0
    have ht1Eq : (⟨t0.1 + 1, Nat.succ_lt_succ t0.2⟩ : Fin (E.relLen ρ + 1)) = t1 := Fin.ext rfl
    have hbw0 : E.nbrBW (N.outSlot vp).1 (N.outSlot vp).2 (E.col (N.outSlot vm).1, (N.outSlot vm).2) = E.w_min := by
      rw [E.vRelNode_slot, E.vRelNode_slot]
      have := hst.2.2.2.1; rw [ht1Eq] at this; exact this
    have hESpec := (E.edgeOf_spec N vp vm
      (by intro heq; have hh := congrArg (fun w => (N.outSlot w).1) heq
          rw [E.vRelNode_slot, E.vRelNode_slot] at hh
          have ha := hst.1; rw [ht1Eq] at ha; rw [hh, E.hadj_irref] at ha; exact absurd ha (by decide))
      (by rw [E.vRelNode_slot, E.vRelNode_slot]; exact Or.inr (ht1Eq ▸ hst.1)) k.1
      (lt_of_lt_of_eq k.2 hbw0.symm)).1
    rcases hESpec with ⟨_, pv₂, _, hpv₂, _, hwire₂⟩
    have hVal : pref0 + k.1 = pv₂.1 := by
      rw [hpv₂, hvm, hEc0, zero_add, E.vPass_slot]
    obtain ⟨hlt, hread⟩ := E.portRead_of_eq N assign x hvm pv₂ hVal hwire₂
    refine ⟨hlt, ?_⟩
    dsimp only [portBits]; rw [hread]
    have hEdgeMatch : ∀ hne hadj hoff, E.edgeOf N vp vm hne hadj k.1 hoff = E.edgeRelStep N ⟨(⟨ρ, t0⟩, j), k⟩ :=
      fun _ _ _ => rfl
    rw [hEdgeMatch]; exact E.mkAssign_rel N αA αS αR αT ⟨(⟨ρ, t0⟩, j), k⟩
  have hRead1 : ∀ k : Fin E.w_min,
      ∃ hlt : pref1 + k.1 < N.outDeg v, portBits ⟨pref1 + k.1, hlt⟩ = αR ⟨(⟨ρ, t1'⟩, j), k⟩ := by
    intro k
    have hst := E.relStep_sym ρ j t1'
    have hESpec := (E.edgeOf_spec N vm vn
      (by intro heq; have hh := congrArg (fun w => (N.outSlot w).1) heq
          rw [E.vRelNode_slot, E.vRelNode_slot] at hh
          have ha := hst.1; rw [hh, E.hadj_irref] at ha; exact absurd ha (by decide))
      (by rw [E.vRelNode_slot, E.vRelNode_slot]; exact Or.inr hst.1) k.1
      (by rw [E.vRelNode_slot, E.vRelNode_slot, hst.2.2.2.1]; exact k.2)).1
    rcases hESpec with ⟨pv₁, _, hpv₁, _, hwire₁, _⟩
    have hVal : pref1 + k.1 = pv₁.1 := by
      rw [hpv₁, hvm, hEc0, zero_add, E.vPass_slot]
    obtain ⟨hlt, hread⟩ := E.portRead_of_eq N assign x hvm pv₁ hVal hwire₁
    refine ⟨hlt, ?_⟩
    dsimp only [portBits]; rw [hread]
    have hEdgeMatch : ∀ hne hadj hoff, E.edgeOf N vm vn hne hadj k.1 hoff = E.edgeRelStep N ⟨(⟨ρ, t1'⟩, j), k⟩ :=
      fun _ _ _ => rfl
    rw [hEdgeMatch]; exact E.mkAssign_rel N αA αS αR αT ⟨(⟨ρ, t1'⟩, j), k⟩
  have hMod0 : N.outDeg v % 2 = 0 := by omega
  have hDivW : N.outDeg v / 2 = E.w_min := by omega
  have hIff : (N.outDeg v % 2 = 0 ∧
      ∀ p : Fin (N.outDeg v / 2), portBits ⟨p.1, by omega⟩ = portBits ⟨N.outDeg v / 2 + p.1, by omega⟩) ↔
      (∀ k : Fin E.w_min, αR ⟨(⟨ρ, t0⟩, j), k⟩ = αR ⟨(⟨ρ, t1'⟩, j), k⟩) := by
    simp only [hMod0, true_and]
    rcases Nat.lt_or_gt_of_ne hLexNe with hLt | hGt
    · have hp0 : pref0 = 0 := by
        refine Finset.sum_eq_zero fun cs' hcs' => ?_
        have hlt' := (Finset.mem_filter.mp hcs').2
        rw [hpp.2.2.2.1, ← hcs0, ← hcs1]
        have hne0 : cs' ≠ (E.col (N.outSlot vp).1, (N.outSlot vp).2) := by
          intro heq; rw [heq] at hlt'; exact Nat.lt_irrefl _ hlt'
        have hne1 : cs' ≠ (E.col (N.outSlot vn).1, (N.outSlot vn).2) := by
          intro heq; rw [heq] at hlt'; exact absurd (lt_trans hLt hlt') (Nat.lt_irrefl _)
        rw [if_neg hne0, if_neg hne1]; rfl
      have hp1 : pref1 = E.w_min := by
        dsimp only [pref1]
        rw [Finset.sum_eq_single (E.col (N.outSlot vp).1, (N.outSlot vp).2)]
        · rw [hpp.2.2.2.1, ← hcs0, ← hcs1, if_pos rfl, if_neg (by rw [hcs0, hcs1]; exact hpp.1), add_zero]
        · intro cs' hcs' hne0
          have hlt' := (Finset.mem_filter.mp hcs').2
          rw [hpp.2.2.2.1, ← hcs0, ← hcs1, if_neg hne0]
          have hne1 : cs' ≠ (E.col (N.outSlot vn).1, (N.outSlot vn).2) := by
            intro heq; rw [heq] at hlt'; exact Nat.lt_irrefl _ hlt'
          rw [if_neg hne1]; rfl
        · intro hnot
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (E.col (N.outSlot vp).1, (N.outSlot vp).2), hLt⟩) hnot
      constructor
      · intro hall k
        rcases hRead0 k with ⟨hlt0, hr0⟩; rcases hRead1 k with ⟨hlt1, hr1⟩
        have hk := hall ⟨k.1, lt_of_lt_of_eq k.2 hDivW.symm⟩
        have h1 : (⟨k.1, by omega⟩ : Fin (N.outDeg v)) = ⟨pref0 + k.1, hlt0⟩ :=
          Fin.ext (by show k.1 = pref0 + k.1; rw [hp0]; omega)
        have h2 : (⟨N.outDeg v / 2 + k.1, by omega⟩ : Fin (N.outDeg v)) = ⟨pref1 + k.1, hlt1⟩ :=
          Fin.ext (by show N.outDeg v / 2 + k.1 = pref1 + k.1; rw [hp1, hDivW])
        rw [← hr0, ← hr1, ← h1, ← h2]; exact hk
      · intro hall p
        let k : Fin E.w_min := ⟨p.1, lt_of_lt_of_eq p.2 hDivW⟩
        rcases hRead0 k with ⟨hlt0, hr0⟩; rcases hRead1 k with ⟨hlt1, hr1⟩
        have h1 : (⟨p.1, by omega⟩ : Fin (N.outDeg v)) = ⟨pref0 + k.1, hlt0⟩ :=
          Fin.ext (by show p.1 = pref0 + k.1; dsimp only [k]; rw [hp0]; omega)
        have h2 : (⟨N.outDeg v / 2 + p.1, by omega⟩ : Fin (N.outDeg v)) = ⟨pref1 + k.1, hlt1⟩ :=
          Fin.ext (by show N.outDeg v / 2 + p.1 = pref1 + k.1; dsimp only [k]; rw [hp1, ← hDivW])
        rw [h1, h2, hr0, hr1]; exact hall k
    · have hp1 : pref1 = 0 := by
        refine Finset.sum_eq_zero fun cs' hcs' => ?_
        have hlt' := (Finset.mem_filter.mp hcs').2
        rw [hpp.2.2.2.1, ← hcs0, ← hcs1]
        have hne0 : cs' ≠ (E.col (N.outSlot vp).1, (N.outSlot vp).2) := by
          intro heq; rw [heq] at hlt'; exact absurd (lt_trans hGt hlt') (Nat.lt_irrefl _)
        have hne1 : cs' ≠ (E.col (N.outSlot vn).1, (N.outSlot vn).2) := by
          intro heq; rw [heq] at hlt'; exact Nat.lt_irrefl _ hlt'
        rw [if_neg hne0, if_neg hne1]; rfl
      have hp0 : pref0 = E.w_min := by
        dsimp only [pref0]
        rw [Finset.sum_eq_single (E.col (N.outSlot vn).1, (N.outSlot vn).2)]
        · rw [hpp.2.2.2.1, ← hcs0, ← hcs1, if_neg (by rw [hcs0, hcs1]; exact hpp.1.symm), if_pos rfl, zero_add]
        · intro cs' hcs' hne1
          have hlt' := (Finset.mem_filter.mp hcs').2
          rw [hpp.2.2.2.1, ← hcs0, ← hcs1, if_neg hne1]
          have hne0 : cs' ≠ (E.col (N.outSlot vp).1, (N.outSlot vp).2) := by
            intro heq; rw [heq] at hlt'; exact Nat.lt_irrefl _ hlt'
          rw [if_neg hne0]; rfl
        · intro hnot
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (E.col (N.outSlot vn).1, (N.outSlot vn).2), hGt⟩) hnot
      constructor
      · intro hall k
        rcases hRead0 k with ⟨hlt0, hr0⟩; rcases hRead1 k with ⟨hlt1, hr1⟩
        have hk := hall ⟨k.1, lt_of_lt_of_eq k.2 hDivW.symm⟩
        have h1 : (⟨k.1, by omega⟩ : Fin (N.outDeg v)) = ⟨pref1 + k.1, hlt1⟩ :=
          Fin.ext (by show k.1 = pref1 + k.1; rw [hp1]; omega)
        have h2 : (⟨N.outDeg v / 2 + k.1, by omega⟩ : Fin (N.outDeg v)) = ⟨pref0 + k.1, hlt0⟩ :=
          Fin.ext (by show N.outDeg v / 2 + k.1 = pref0 + k.1; rw [hp0, hDivW])
        rw [← hr0, ← hr1, ← h2, ← h1]; exact hk.symm
      · intro hall p
        let k : Fin E.w_min := ⟨p.1, lt_of_lt_of_eq p.2 hDivW⟩
        rcases hRead0 k with ⟨hlt0, hr0⟩; rcases hRead1 k with ⟨hlt1, hr1⟩
        have h1 : (⟨p.1, by omega⟩ : Fin (N.outDeg v)) = ⟨pref1 + k.1, hlt1⟩ :=
          Fin.ext (by show p.1 = pref1 + k.1; dsimp only [k]; rw [hp1]; omega)
        have h2 : (⟨N.outDeg v / 2 + p.1, by omega⟩ : Fin (N.outDeg v)) = ⟨pref0 + k.1, hlt0⟩ :=
          Fin.ext (by show N.outDeg v / 2 + p.1 = pref0 + k.1; dsimp only [k]; rw [hp0, ← hDivW])
        rw [h1, h2, hr0, hr1]; exact (hall k).symm
  by_cases hc : ∀ k : Fin E.w_min, αR ⟨(⟨ρ, t0⟩, j), k⟩ = αR ⟨(⟨ρ, t1'⟩, j), k⟩
  · rw [dif_pos (hIff.mpr hc), if_pos hc]
  · rw [dif_neg (fun h => hc (hIff.mp h)), if_neg hc]

private lemma anc_eval_eq (K : Type) [Field K]
    (ancEvalSym :
      ∀ (d_out : ℕ) (refDegs : List ℕ), List Bool →
        ((i : Fin refDegs.length) → (Fin (refDegs[i]) → Bool) → K) → (Fin d_out → Bool) → K)
    (hubEvalSym :
      List Bool → ∀ (k : ℕ) (w : Fin k → ℕ), (∀ i : Fin k, Fin (w i) → Bool) → K)
    (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc) (N : P9Net E)
    (αA : E.AncEdge → Bool) (αS : E.SeamEdge → Bool)
    (αR : E.RelStepEdge → Bool) (αT : E.TreeEdge → Bool)
    (x : Fin E.nExt → Bool)
    (h : Fin E.numHost) (a : Fin K_anc) (ha : E.ancPres h a = true)
    (hPad0 : ∀ (j : Fin M_ch) (k : Fin (if E.ancPres h a = true then max (E.ancChunkW h a j) E.w_min else 0)),
      E.ancChunkW h a j ≤ k.1 → αA ⟨((h, a), j), k⟩ = false)
    (numVerts : ℕ) (refMap : Fin E.numHost → Fin C_D → Option (Fin numVerts))
    (degIn : Fin numVerts → ℕ)
    (tablesIn : ∀ v : Fin numVerts, (Fin (degIn v) → Bool) → K) :
    let v := E.vAnc N h a ha
    let outRefsV : List (Fin numVerts) :=
      match E.cellSlot (N.outSlot v).1 (N.outSlot v).2 with
      | none => [] | some z => z.2.2.1.filterMap (refMap (N.outSlot v).1)
    let outAuxV : List Bool :=
      match E.cellSlot (N.outSlot v).1 (N.outSlot v).2 with
      | none => [] | some z => z.2.2.2.1
    let assign := E.mkAssign N αA αS αR αT
    let portBits : Fin (N.outDeg v) → Bool := fun p =>
      match N.outWire v p with | Sum.inl e => assign e | Sum.inr b => x b
    let refs := (E.ancRefs h a).filterMap (refMap h)
    let packBit : ℕ → Bool := fun p =>
      if hp : p < E.ancExtCnt h a then x (E.ancExtBit h a ⟨p, hp⟩)
      else
        @dite _ (∃ j : Fin M_ch,
            E.ancExtCnt h a +
              (∑ j' ∈ Finset.univ.filter (fun j' : Fin M_ch => j'.1 < j.1),
                max (E.ancChunkW h a j') E.w_min) ≤ p ∧
            p < E.ancExtCnt h a +
              (∑ j' ∈ Finset.univ.filter (fun j' : Fin M_ch => j'.1 < j.1),
                max (E.ancChunkW h a j') E.w_min) +
              max (E.ancChunkW h a j) E.w_min)
          (Classical.propDecidable _)
          (fun hex =>
            let j := Classical.choose hex
            let off := p - (E.ancExtCnt h a +
              ∑ j' ∈ Finset.univ.filter (fun j' : Fin M_ch => j'.1 < j.1),
                max (E.ancChunkW h a j') E.w_min)
            if hoff : off < E.ancChunkW h a j then
              αA ⟨((h, a), j), ⟨off, by rw [if_pos ha]; exact lt_of_lt_of_le hoff (le_max_left _ _)⟩⟩
            else false)
          (fun _ => false)
    p9_evalSym K D_c M_ch K_anc K_seam K_rel C_D hDc ancEvalSym hubEvalSym
        (N.outDeg v) (outRefsV.map degIn) outAuxV
        (fun i =>
          let idx : Fin outRefsV.length := ⟨i.1, by simpa using i.2⟩
          fun bits => tablesIn (outRefsV[idx]) (fun p => bits ⟨p.1, by simp [idx]⟩))
        portBits =
      ancEvalSym
        (E.ancExtCnt h a + ∑ j : Fin M_ch, max (E.ancChunkW h a j) E.w_min)
        (refs.map degIn) (E.ancAux h a)
        (fun i =>
          let idx : Fin refs.length := ⟨i.1, by simpa using i.2⟩
          fun bits => tablesIn (refs[idx]) (fun p => bits ⟨p.1, by simp [idx]⟩))
        (fun p => packBit p.1) := by
  intro v outRefsV outAuxV assign portBits refs packBit
  have hAux : outAuxV = false :: false :: E.ancAux h a := by
    dsimp only [outAuxV]; rw [E.vAnc_slot, E.cellSlot_at_anc h a ha]
  have hRefs : outRefsV = refs := by
    dsimp only [outRefsV, refs]; rw [E.vAnc_slot, E.cellSlot_at_anc h a ha]
  have hAncProps := p9_anc_nbrBW_props E.w_min hKanc hDc (E.col h) (E.ancChunkW h) a
  have hSome := Classical.choose_spec (N.hSome h (E.ancSlot a)
    (by dsimp only [occ]; rw [E.cellSlot_at_anc h a ha]; rfl))
  have hvAncDef : Classical.choose (N.hSome h (E.ancSlot a)
    (by dsimp only [occ]; rw [E.cellSlot_at_anc h a ha]; rfl)) = v :=
    N.hSlotInj (hSome.1.trans (E.vAnc_slot N h a ha).symm)
  rw [hvAncDef] at hSome
  have hEcEq : E.extCnt h (E.ancSlot a) = E.ancExtCnt h a := by
    dsimp only [P9Env.extCnt]; rw [E.cellSlot_at_anc h a ha]
  have hDegEq : N.outDeg v = E.ancExtCnt h a + ∑ j : Fin M_ch, max (E.ancChunkW h a j) E.w_min := by
    rw [hSome.2.2.1, hEcEq]
    dsimp only [P9Env.nbrBW]; rw [E.cellSlot_at_anc h a ha]; dsimp only
    rw [hAncProps.2.1]
  have hBitEq : ∀ p : Fin (N.outDeg v), portBits p = packBit p.1 := by
    intro p
    dsimp only [packBit]
    by_cases hp : p.1 < E.ancExtCnt h a
    · rw [dif_pos hp]
      have hp' : p.1 < E.extCnt h (E.ancSlot a) := hEcEq.symm ▸ hp
      have hWire := hSome.2.2.2.2 p hp'
      dsimp only [portBits]
      rw [hWire]; dsimp only [extBit]
    · rw [dif_neg hp]
      have hSubLt : p.1 - E.ancExtCnt h a < ∑ j : Fin M_ch, max (E.ancChunkW h a j) E.w_min := by
        have hlt := lt_of_lt_of_eq p.2 hDegEq; omega
      have hSumAll : (∑ j ∈ (Finset.univ : Finset (Fin M_ch)), max (E.ancChunkW h a j) E.w_min) =
          ∑ j : Fin M_ch, max (E.ancChunkW h a j) E.w_min := rfl
      obtain ⟨⟨⟨j, _⟩, off⟩, hJOff⟩ :=
        (p9_sigmaFin_sum_bijective Finset.univ (fun j : Fin M_ch => max (E.ancChunkW h a j) E.w_min)).2
          ⟨p.1 - E.ancExtCnt h a, hSubLt⟩
      have hPval : p.1 = E.ancExtCnt h a +
          (∑ j' ∈ Finset.univ.filter (fun j' : Fin M_ch => j'.1 < j.1), max (E.ancChunkW h a j') E.w_min) +
          off.1 := by
        have hv := congrArg Fin.val hJOff; dsimp only at hv; omega
      have hOffLt : off.1 < max (E.ancChunkW h a j) E.w_min := off.2
      have hex : ∃ j0 : Fin M_ch,
          E.ancExtCnt h a +
            (∑ j' ∈ Finset.univ.filter (fun j' : Fin M_ch => j'.1 < j0.1), max (E.ancChunkW h a j') E.w_min) ≤ p.1 ∧
          p.1 < E.ancExtCnt h a +
            (∑ j' ∈ Finset.univ.filter (fun j' : Fin M_ch => j'.1 < j0.1), max (E.ancChunkW h a j') E.w_min) +
            max (E.ancChunkW h a j0) E.w_min := ⟨j, by omega, by omega⟩
      rw [dif_pos hex]
      have hjUniq : Classical.choose hex = j := by
        set j0 := Classical.choose hex with hj0Def
        have hj0 := Classical.choose_spec hex
        rw [← hj0Def] at hj0
        have hj01 := hj0.1; have hj02 := hj0.2
        by_contra hne
        have hlt_disj : ∀ (j₁ j₂ : Fin M_ch), j₁.1 < j₂.1 →
            (∑ j' ∈ Finset.univ.filter (fun j' : Fin M_ch => j'.1 < j₁.1), max (E.ancChunkW h a j') E.w_min) +
              max (E.ancChunkW h a j₁) E.w_min ≤
            ∑ j' ∈ Finset.univ.filter (fun j' : Fin M_ch => j'.1 < j₂.1), max (E.ancChunkW h a j') E.w_min := by
          intro j₁ j₂ hlt
          have hSub : insert j₁ (Finset.univ.filter fun j' : Fin M_ch => j'.1 < j₁.1) ⊆
              Finset.univ.filter fun j' : Fin M_ch => j'.1 < j₂.1 := by
            intro y hy; rcases Finset.mem_insert.mp hy with rfl | hy'
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hy').2 hlt⟩
          have hLe := Finset.sum_le_sum_of_subset hSub (f := fun j' => max (E.ancChunkW h a j') E.w_min)
          rw [Finset.sum_insert (by simp)] at hLe; omega
        rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
        · have := hlt_disj j0 j hlt; omega
        · have := hlt_disj j j0 hgt; omega
      -- Read port `p` via `edgeOf_spec` on `E.edgeAnc`
      have hh : E.hubPres h = true := E.hAncHub h a ha
      let idx := E.leafIdxOf h ⟨a.1, by have := a.2; omega⟩ (E.mem_actLeaf_anc h a ha)
      let v₂ := E.vTree N h hh j (E.leafIdx h hh j idx)
      let z : E.AncEdge := ⟨((h, a), j), ⟨off.1, by rw [if_pos ha]; exact off.2⟩⟩
      have hTreeSlotVal : (E.treeSlot h hh j (E.leafIdx h hh j idx)).1 =
          p9_chunkBase K_anc (K_anc + K_seam + K_rel) K_rel j + a.1 := E.treeSlot_leafIdxOf h hh j _ _
      have hbwEq : E.nbrBW h (E.ancSlot a) (E.col h, E.treeSlot h hh j (E.leafIdx h hh j idx)) =
          max (E.ancChunkW h a j) E.w_min := by
        dsimp only [P9Env.nbrBW]; rw [E.cellSlot_at_anc h a ha]; dsimp only
        have hcond : E.col h = E.col h ∧ ∃ j' : Fin M_ch,
            (E.treeSlot h hh j (E.leafIdx h hh j idx)).1 =
              p9_chunkBase K_anc (K_anc + K_seam + K_rel) K_rel j' + a.1 := ⟨rfl, ⟨j, hTreeSlotVal⟩⟩
        rw [dif_pos hcond]
        have hjC : Classical.choose hcond.2 = j := by
          have hsp := Classical.choose_spec hcond.2
          have hcb : p9_chunkBase K_anc (K_anc + K_seam + K_rel) K_rel (Classical.choose hcond.2) =
              p9_chunkBase K_anc (K_anc + K_seam + K_rel) K_rel j := by omega
          exact p9_chunkBase_injective E.blk_pos hcb
        rw [hjC]
      have hESpec := (E.edgeOf_spec N v v₂
        (by intro heq; have hs := congrArg (fun w => (N.outSlot w).2.1) heq
            rw [E.vAnc_slot, E.vTree_slot] at hs; dsimp only [ancSlot, treeSlot, p9_chunkBase] at hs
            have := a.2; omega)
        (by rw [E.vAnc_slot, E.vTree_slot]; exact Or.inl rfl) off.1
        (by rw [E.vAnc_slot, E.vTree_slot, hbwEq]; exact off.2)).1
      rcases hESpec with ⟨pv₁, _, hpv₁, _, hwire₁, _⟩
      have hpEq : p = pv₁ := by
        apply Fin.ext; rw [hpv₁, E.vAnc_slot, E.vTree_slot, hEcEq, hTreeSlotVal]
        have hPref := hAncProps.2.2 j
        dsimp only [P9Env.nbrBW]; rw [E.cellSlot_at_anc h a ha]; dsimp only
        rw [hPref]; exact hPval
      have hLHS : portBits p = αA z := by
        dsimp only [portBits]; rw [hpEq, hwire₁]
        have hEdgeMatch : ∀ hne hadj hoff, E.edgeOf N v v₂ hne hadj off.1 hoff = E.edgeAnc N z :=
          fun _ _ _ => rfl
        rw [hEdgeMatch]; exact E.mkAssign_anc N αA αS αR αT z
      rw [hLHS]
      have hoffEq : p.1 - (E.ancExtCnt h a + ∑ j' ∈ Finset.univ.filter (fun j' : Fin M_ch => j'.1 < (Classical.choose hex).1),
          max (E.ancChunkW h a j') E.w_min) = off.1 := by rw [hjUniq]; omega
      by_cases hoffLt : p.1 - (E.ancExtCnt h a + ∑ j' ∈ Finset.univ.filter (fun j' : Fin M_ch => j'.1 < (Classical.choose hex).1),
          max (E.ancChunkW h a j') E.w_min) < E.ancChunkW h a (Classical.choose hex)
      · rw [dif_pos hoffLt]
        have hGenZ : ∀ (j' : Fin M_ch) (hj' : j' = j) (o' : ℕ) (ho' : o' = off.1)
            (hLt : o' < if E.ancPres h a = true then max (E.ancChunkW h a j') E.w_min else 0),
            αA z = αA ⟨((h, a), j'), ⟨o', hLt⟩⟩ := by
          rintro j' rfl o' rfl _; rfl
        exact hGenZ (Classical.choose hex) hjUniq _ hoffEq _
      · rw [dif_neg hoffLt]
        have hGe : E.ancChunkW h a j ≤ off.1 := by rw [hjUniq] at hoffLt; omega
        exact hPad0 j ⟨off.1, by rw [if_pos ha]; exact off.2⟩ hGe
  rw [hAux]; dsimp only [p9_evalSym]
  have hFinal : ∀ (d' : ℕ) (hd : d' = E.ancExtCnt h a + ∑ j : Fin M_ch, max (E.ancChunkW h a j) E.w_min)
      (r' : List (Fin numVerts)) (hr : r' = refs)
      (pb : Fin d' → Bool) (hpb : ∀ p : Fin d', pb p = packBit p.1),
      ancEvalSym d' (r'.map degIn) (E.ancAux h a)
        (fun i => let idx : Fin r'.length := ⟨i.1, by simpa using i.2⟩
                  fun bits => tablesIn (r'[idx]) (fun p => bits ⟨p.1, by simp [idx]⟩)) pb =
      ancEvalSym (E.ancExtCnt h a + ∑ j : Fin M_ch, max (E.ancChunkW h a j) E.w_min)
        (refs.map degIn) (E.ancAux h a)
        (fun i => let idx : Fin refs.length := ⟨i.1, by simpa using i.2⟩
                  fun bits => tablesIn (refs[idx]) (fun p => bits ⟨p.1, by simp [idx]⟩))
        (fun p => packBit p.1) := by
    rintro d' rfl r' rfl pb hpb
    congr 1; funext p; exact hpb p
  exact hFinal (N.outDeg v) hDegEq outRefsV hRefs portBits hBitEq

private abbrev AncVIdx (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc) :=
  {p : Fin E.numHost × Fin K_anc // E.ancPres p.1 p.2 = true}

private abbrev PassVIdx (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc) :=
  (Σ ρ : Fin E.nRelays, Fin (E.relLen ρ - 1)) × Fin M_ch

private abbrev OuterPad (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc) :=
  (E.AncEdge → Bool) × (E.SeamEdge → Bool) × (E.RelStepEdge → Bool)

private lemma part5_after_tree (K : Type) [Field K]
    (ancEvalSym :
      ∀ (d_out : ℕ) (refDegs : List ℕ), List Bool →
        ((i : Fin refDegs.length) → (Fin (refDegs[i]) → Bool) → K) → (Fin d_out → Bool) → K)
    (hubEvalSym :
      List Bool → ∀ (k : ℕ) (w : Fin k → ℕ), (∀ i : Fin k, Fin (w i) → Bool) → K)
    (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc) (N : P9Net E)
    (numVerts : ℕ) (refMap : Fin E.numHost → Fin C_D → Option (Fin numVerts))
    (degIn : Fin numVerts → ℕ) (tablesIn : ∀ v : Fin numVerts, (Fin (degIn v) → Bool) → K)
    (x : Fin E.nExt → Bool) :
    let outRefs : Fin N.outNumVerts → List (Fin numVerts) := fun v =>
      match E.cellSlot (N.outSlot v).1 (N.outSlot v).2 with
      | none => [] | some z => z.2.2.1.filterMap (refMap (N.outSlot v).1)
    let outAux : Fin N.outNumVerts → List Bool := fun v =>
      match E.cellSlot (N.outSlot v).1 (N.outSlot v).2 with
      | none => [] | some z => z.2.2.2.1
    let 𝒩_out : TensorNet K E.nExt :=
      { numVerts := N.outNumVerts
        numIntEdges := N.outNumIntEdges
        deg := N.outDeg
        wire := N.outWire
        int_deg_le_two := N.outInt
        ext_deg_le_one := N.outExt
        table := fun v =>
          p9_evalSym K D_c M_ch K_anc K_seam K_rel C_D hDc ancEvalSym hubEvalSym
            (N.outDeg v) ((outRefs v).map degIn) (outAux v)
            (fun i =>
              let idx : Fin (outRefs v).length := ⟨i.1, by simpa using i.2⟩
              fun bits => tablesIn ((outRefs v)[idx]) (fun p => bits ⟨p.1, by simp [idx]⟩)) }
    𝒩_out.eval x =
      ∑ outer : E.OuterPad,
        (∏ p : E.AncVIdx,
          𝒩_out.table (E.vAnc N p.1.1 p.1.2 p.2)
            (fun q => Sum.elim (E.mkAssign N outer.1 outer.2.1 outer.2.2 (fun _ => false)) x
              (N.outWire (E.vAnc N p.1.1 p.1.2 p.2) q))) *
        (∏ p : E.PassVIdx,
          if ∀ k : Fin E.w_min,
              outer.2.2 ⟨(⟨p.1.1, ⟨p.1.2.1, by have := p.1.2.2; omega⟩⟩, p.2), k⟩ =
              outer.2.2 ⟨(⟨p.1.1, ⟨p.1.2.1 + 1, by have := p.1.2.2; have := E.hRelPos p.1.1; omega⟩⟩, p.2), k⟩
          then (1 : K) else 0) *
        (∏ h : {h : Fin E.numHost // E.hubPres h = true}, ∏ j : Fin M_ch,
          if ∀ (idx : Fin (E.actLeaf h.1).card) (p : Fin (max (E.leafW h.1 j idx) E.w_min)),
              E.leafW h.1 j idx ≤ p.1 → E.extLeafOf outer.1 outer.2.1 outer.2.2 h.1 j idx p = false then
            hubEvalSym (E.hubAux h.1 j) (E.actLeaf h.1).card (E.leafW h.1 j)
              (fun idx p => E.extLeafOf outer.1 outer.2.1 outer.2.2 h.1 j idx
                ⟨p.1, lt_of_lt_of_le p.2 (le_max_left _ _)⟩)
          else 0) := by
  intro outRefs outAux 𝒩_out
  classical
  -- Vertex-set partition: `Fin N.outNumVerts` = `ancVerts ⊔ treeVerts ⊔ passVerts`
  have hVertOcc : ∀ v : Fin N.outNumVerts, E.occ (N.outSlot v).1 (N.outSlot v).2 = true := by
    intro v; by_contra hno
    have hf : E.occ (N.outSlot v).1 (N.outSlot v).2 = false := by cases h : E.occ _ _ <;> simp_all
    exact N.hNone _ _ hf v rfl
  let TreeVIdx := Σ (h : {h : Fin E.numHost // E.hubPres h = true}) (j : Fin M_ch), Fin (E.nNodes h.1 h.2 j)
  let vertOfSum : E.AncVIdx ⊕ TreeVIdx ⊕ E.PassVIdx → Fin N.outNumVerts
    | Sum.inl x => E.vAnc N x.1.1 x.1.2 x.2
    | Sum.inr (Sum.inl x) => E.vTree N x.1.1 x.1.2 x.2.1 x.2.2
    | Sum.inr (Sum.inr x) =>
      let t1 : Fin (E.relLen x.1.1 + 1) := ⟨x.1.2.1 + 1, by have := x.1.2.2; omega⟩
      let htL : t1.1 < E.relLen x.1.1 := by have := x.1.2.2; have := E.hRelPos x.1.1; dsimp only [t1]; omega
      let nt := E.relNode x.1.1 t1
      E.vPass N nt.1 x.2 nt.2.2 (E.hRelPassSpec x.1.1 t1 (Nat.succ_pos _) htL).1
  have hVertBij : Function.Bijective vertOfSum := by
    have hTreeNePass : ∀ h hh j₁ u j₂ p, E.treeSlot h hh j₁ u ≠ E.passSlot j₂ p := by
      intro h hh j₁ u j₂ p heq
      have hv := congrArg Fin.val heq
      simp only [p9_relSlot, ↓reduceIte] at hv
      have h1 : (E.slotOf h hh j₁ u).1 < E.blk := by have := (E.slotOf h hh j₁ u).2; dsimp only [blk]; omega
      have h2 : 2 * (K_anc + K_seam + K_rel) + p.1 < E.blk := by have := p.2; dsimp only [blk]; omega
      have hSum : p9_chunkBase K_anc (K_anc + K_seam + K_rel) K_rel j₁ + (E.slotOf h hh j₁ u).1 =
          p9_chunkBase K_anc (K_anc + K_seam + K_rel) K_rel j₂ + (2 * (K_anc + K_seam + K_rel) + p.1) := by omega
      have hP := E.slot_chunk_eq h1 h2 hSum
      have := (E.slotOf h hh j₁ u).2; omega
    constructor
    · intro a b heq
      rcases a with x | (x | x) <;> rcases b with y | (y | y)
      · have hs := congrArg N.outSlot heq; rw [E.vAnc_slot, E.vAnc_slot] at hs
        exact congrArg Sum.inl (Subtype.ext (Prod.ext (congrArg (fun p : Fin E.numHost × Fin D_c => p.1) hs)
          (Fin.ext (congrArg (fun p : Fin E.numHost × Fin D_c => p.2.1) hs))))
      · exfalso; have hs := congrArg (fun v => (N.outSlot v).2.1) heq
        rw [E.vAnc_slot, E.vTree_slot] at hs; dsimp only [ancSlot, treeSlot, p9_chunkBase] at hs
        have := x.1.2.2; omega
      · exfalso; have hs := congrArg (fun v => (N.outSlot v).2.1) heq
        rw [E.vAnc_slot, E.vPass_slot] at hs; simp only [p9_relSlot, ↓reduceIte, p9_chunkBase] at hs
        have := x.1.2.2; omega
      · exfalso; have hs := congrArg (fun v => (N.outSlot v).2.1) heq
        rw [E.vTree_slot, E.vAnc_slot] at hs; dsimp only [ancSlot, treeSlot, p9_chunkBase] at hs
        have := y.1.2.2; omega
      · have hs := congrArg N.outSlot heq; rw [E.vTree_slot, E.vTree_slot] at hs
        rcases x with ⟨⟨hx, hhx⟩, jx, ux⟩; rcases y with ⟨⟨hy, hhy⟩, jy, uy⟩
        have hh : hx = hy := congrArg Prod.fst hs; subst hh
        have hs2 : E.treeSlot hx hhx jx ux = E.treeSlot hx hhy jy uy := congrArg Prod.snd hs
        have hj := (E.slot_chunk_eq
          (by have := (E.slotOf hx hhx jx ux).2; dsimp only [blk]; omega)
          (by have := (E.slotOf hx hhy jy uy).2; dsimp only [blk]; omega) (congrArg Fin.val hs2)).1
        subst hj; have hu := E.treeSlot_injective hx hhx jx hs2; subst hu; rfl
      · exfalso; have hs := congrArg (fun v => (N.outSlot v).2) heq
        rw [E.vTree_slot, E.vPass_slot] at hs; exact hTreeNePass _ _ _ _ _ _ hs
      · exfalso; have hs := congrArg (fun v => (N.outSlot v).2.1) heq
        rw [E.vPass_slot, E.vAnc_slot] at hs; simp only [p9_relSlot, ↓reduceIte, p9_chunkBase] at hs
        have := y.1.2.2; omega
      · exfalso; have hs := congrArg (fun v => (N.outSlot v).2) heq
        rw [E.vPass_slot, E.vTree_slot] at hs; exact hTreeNePass _ _ _ _ _ _ hs.symm
      · rcases x with ⟨⟨ρ₁, t₁⟩, j₁⟩; rcases y with ⟨⟨ρ₂, t₂⟩, j₂⟩
        have hL1 : t₁.1 + 1 < E.relLen ρ₁ := by have := t₁.2; have := E.hRelPos ρ₁; omega
        have hL2 : t₂.1 + 1 < E.relLen ρ₂ := by have := t₂.2; have := E.hRelPos ρ₂; omega
        have hv1 : vertOfSum (Sum.inr (Sum.inr (⟨ρ₁, t₁⟩, j₁))) = E.vRelNode N ρ₁ j₁ ⟨t₁.1 + 1, Nat.lt_succ_of_lt hL1⟩ := by
          apply N.hSlotInj; rw [E.vPass_slot, E.vRelNode_slot]
          have ht := E.hRelMidTrue ρ₁ ⟨t₁.1 + 1, Nat.lt_succ_of_lt hL1⟩ (Nat.succ_pos _) hL1
          simp only [passSlot, ht]
        have hv2 : vertOfSum (Sum.inr (Sum.inr (⟨ρ₂, t₂⟩, j₂))) = E.vRelNode N ρ₂ j₂ ⟨t₂.1 + 1, Nat.lt_succ_of_lt hL2⟩ := by
          apply N.hSlotInj; rw [E.vPass_slot, E.vRelNode_slot]
          have ht := E.hRelMidTrue ρ₂ ⟨t₂.1 + 1, Nat.lt_succ_of_lt hL2⟩ (Nat.succ_pos _) hL2
          simp only [passSlot, ht]
        rw [hv1, hv2] at heq
        obtain ⟨hρ, ht, hj⟩ := E.vRelNode_inj N heq
        dsimp only at ht; subst hρ hj
        have htEq : t₁ = t₂ := Fin.ext (by omega); subst htEq; rfl
    · intro v
      rcases E.occ_cases (N.outSlot v).1 (N.outSlot v).2 (hVertOcc v) with
        ⟨a, hsa, ha⟩ | ⟨hh, j, u, hst⟩ | ⟨j, p, hsp, hp⟩
      · refine ⟨Sum.inl ⟨((N.outSlot v).1, a), ha⟩, N.hSlotInj ?_⟩
        rw [E.vAnc_slot]; exact Prod.ext rfl hsa.symm
      · refine ⟨Sum.inr (Sum.inl ⟨⟨(N.outSlot v).1, hh⟩, j, u⟩), N.hSlotInj ?_⟩
        rw [E.vTree_slot]; exact Prod.ext rfl hst.symm
      · rcases E.hPassCov (N.outSlot v).1 p hp with ⟨ρ, t, ht0, htL, hnt⟩
        let t' : Fin (E.relLen ρ - 1) := ⟨t.1 - 1, by omega⟩
        refine ⟨Sum.inr (Sum.inr (⟨ρ, t'⟩, j)), N.hSlotInj ?_⟩
        dsimp only [vertOfSum]; rw [E.vPass_slot]
        have htEq : (⟨t'.1 + 1, by have := t'.2; omega⟩ : Fin (E.relLen ρ + 1)) = t := Fin.ext (by dsimp only [t']; omega)
        rw [htEq, hnt]; exact Prod.ext rfl hsp.symm
  let vertEquiv := Equiv.ofBijective vertOfSum hVertBij
  -- Reindex `∑ assign : Fin N.outNumIntEdges → Bool` into `∑ (αA, αS, αR), ∑ αT`
  let assignEquiv : (E.OuterPad × (E.TreeEdge → Bool)) ≃ (Fin N.outNumIntEdges → Bool) :=
    { toFun := fun p => E.mkAssign N p.1.1 p.1.2.1 p.1.2.2 p.2
      invFun := fun f =>
        ((fun z => f (E.edgeAnc N z), fun z => f (E.edgeSeam N z), fun z => f (E.edgeRelStep N z)),
         fun z => f (E.edgeTree N z))
      left_inv := by
        rintro ⟨⟨αA, αS, αR⟩, αT⟩
        ext z
        · exact E.mkAssign_anc N αA αS αR αT z
        · exact E.mkAssign_seam N αA αS αR αT z
        · exact E.mkAssign_rel N αA αS αR αT z
        · exact E.mkAssign_tree N αA αS αR αT z
      right_inv := by
        intro f; funext e; dsimp only [mkAssign]
        cases h : (E.edgeAllEquiv N).symm e with
        | inl z =>
          dsimp only
          have he : E.edgeAnc N z = e := by simpa [edgeAllEquiv, edgeAll] using (E.edgeAllEquiv N).apply_symm_apply e ▸ congrArg (E.edgeAllEquiv N) h.symm
          rw [he]
        | inr s =>
          rcases s with z | (z | z)
          · dsimp only
            have he : E.edgeSeam N z = e := by simpa [edgeAllEquiv, edgeAll] using (E.edgeAllEquiv N).apply_symm_apply e ▸ congrArg (E.edgeAllEquiv N) h.symm
            rw [he]
          · dsimp only
            have he : E.edgeRelStep N z = e := by simpa [edgeAllEquiv, edgeAll] using (E.edgeAllEquiv N).apply_symm_apply e ▸ congrArg (E.edgeAllEquiv N) h.symm
            rw [he]
          · dsimp only
            have he : E.edgeTree N z = e := by simpa [edgeAllEquiv, edgeAll] using (E.edgeAllEquiv N).apply_symm_apply e ▸ congrArg (E.edgeAllEquiv N) h.symm
            rw [he] }
  dsimp only [TensorNet.eval]
  let _ : Fintype (E.TreeEdge → Bool) := Fintype.ofFinite _
  rw [← Fintype.sum_equiv assignEquiv _ _ (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun outer _ => ?_
  change (∑ αT : E.TreeEdge → Bool, ∏ v : Fin N.outNumVerts,
      𝒩_out.table v (fun q => Sum.elim (E.mkAssign N outer.1 outer.2.1 outer.2.2 αT) x (N.outWire v q))) = _
  have hSplitV : ∀ αT : E.TreeEdge → Bool,
      (∏ v : Fin N.outNumVerts, 𝒩_out.table v (fun q => Sum.elim (E.mkAssign N outer.1 outer.2.1 outer.2.2 αT) x (N.outWire v q))) =
      (∏ p : E.AncVIdx, 𝒩_out.table (E.vAnc N p.1.1 p.1.2 p.2)
        (fun q => Sum.elim (E.mkAssign N outer.1 outer.2.1 outer.2.2 (fun _ => false)) x
          (N.outWire (E.vAnc N p.1.1 p.1.2 p.2) q))) *
      (∏ p : E.PassVIdx,
        if ∀ k : Fin E.w_min,
            outer.2.2 ⟨(⟨p.1.1, ⟨p.1.2.1, by have := p.1.2.2; omega⟩⟩, p.2), k⟩ =
            outer.2.2 ⟨(⟨p.1.1, ⟨p.1.2.1 + 1, by have := p.1.2.2; have := E.hRelPos p.1.1; omega⟩⟩, p.2), k⟩
        then (1 : K) else 0) *
      (∏ h : {h : Fin E.numHost // E.hubPres h = true}, ∏ j : Fin M_ch, ∏ u : Fin (E.nNodes h.1 h.2 j),
        p9_nodeTable K (E.actLeaf h.1).card (E.actLeaf_card_pos h.1 h.2) (E.leafW h.1 j) E.w_min E.hwm
          (hubEvalSym (E.hubAux h.1 j) (E.actLeaf h.1).card (E.leafW h.1 j)) u
          (fun e_t _ p => αT ⟨⟨h, j, e_t⟩, p⟩)
          (fun idx _ p => E.extLeafOf outer.1 outer.2.1 outer.2.2 h.1 j idx p)) := by
    intro αT
    rw [← Fintype.prod_equiv vertEquiv _ _ (fun _ => rfl)]
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
    have hAncIndep : (∏ p : E.AncVIdx,
        𝒩_out.table (E.vAnc N p.1.1 p.1.2 p.2)
          (fun q => Sum.elim (E.mkAssign N outer.1 outer.2.1 outer.2.2 αT) x (N.outWire (E.vAnc N p.1.1 p.1.2 p.2) q))) =
        ∏ p : E.AncVIdx,
        𝒩_out.table (E.vAnc N p.1.1 p.1.2 p.2)
          (fun q => Sum.elim (E.mkAssign N outer.1 outer.2.1 outer.2.2 (fun _ => false)) x (N.outWire (E.vAnc N p.1.1 p.1.2 p.2) q)) := by
        refine Finset.prod_congr rfl fun p _ => ?_
        congr 1; funext q
        cases hw : N.outWire (E.vAnc N p.1.1 p.1.2 p.2) q with
        | inr b => rfl
        | inl e =>
          dsimp only [Sum.elim, mkAssign]
          cases he : (E.edgeAllEquiv N).symm e with
          | inl _ => rfl
          | inr s =>
            rcases s with _ | (_ | z)
            · rfl
            · rfl
            · exfalso
              have hEqE : E.edgeTree N z = e := by
                have := (E.edgeAllEquiv N).apply_symm_apply e
                rw [he] at this; exact this
              rcases E.edgeTree_wires N z with ⟨pv₁, pv₂, hw₁, hw₂⟩
              rw [hEqE] at hw₁ hw₂
              have hcard := N.outInt e
              have hne1 : (⟨E.vAnc N p.1.1 p.1.2 p.2, q⟩ : Σ v, Fin (N.outDeg v)) ≠ ⟨_, pv₁⟩ := by
                intro h; have hv := congrArg Sigma.fst h
                have hs := congrArg (fun v => (N.outSlot v).2.1) hv
                rw [E.vAnc_slot, E.vTree_slot] at hs; dsimp only [ancSlot, treeSlot, p9_chunkBase] at hs
                have := p.1.2.2; omega
              have hne2 : (⟨E.vAnc N p.1.1 p.1.2 p.2, q⟩ : Σ v, Fin (N.outDeg v)) ≠ ⟨_, pv₂⟩ := by
                intro h; have hv := congrArg Sigma.fst h
                have hs := congrArg (fun v => (N.outSlot v).2.1) hv
                rw [E.vAnc_slot, E.vTree_slot] at hs; dsimp only [ancSlot, treeSlot, p9_chunkBase] at hs
                have := p.1.2.2; omega
              have hne12 : (⟨E.vTree N z.1.1.1 z.1.1.2 z.1.2.1 (E.edgeEnd _ _ _ z.1.2.2).1, pv₁⟩ : Σ v, Fin (N.outDeg v)) ≠
                  ⟨_, pv₂⟩ := by
                intro h; have hv := congrArg Sigma.fst h
                have hs := congrArg (fun v => (N.outSlot v).2) hv
                rw [E.vTree_slot, E.vTree_slot] at hs
                exact (p9_tree _ _ _ _ _).hNoLoop z.1.2.2 (E.treeSlot_injective _ _ _ hs)
              have hSub : ({⟨E.vAnc N p.1.1 p.1.2 p.2, q⟩, ⟨_, pv₁⟩, ⟨_, pv₂⟩} : Finset (Σ v, Fin (N.outDeg v))) ⊆
                  Finset.univ.filter (fun vp => N.outWire vp.1 vp.2 = Sum.inl e) := by
                intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                rcases hy with rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
              have h3 : 3 ≤ (Finset.univ.filter (fun vp : Σ v, Fin (N.outDeg v) => N.outWire vp.1 vp.2 = Sum.inl e)).card := by
                calc 3 = ({⟨E.vAnc N p.1.1 p.1.2 p.2, q⟩, ⟨_, pv₁⟩, ⟨_, pv₂⟩} : Finset (Σ v, Fin (N.outDeg v))).card := by
                      rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]), Finset.card_pair hne12]
                  _ ≤ _ := Finset.card_le_card hSub
              omega
    have hTreeProd : (∏ y : TreeVIdx, 𝒩_out.table (vertOfSum (Sum.inr (Sum.inl y)))
        (fun q => Sum.elim (E.mkAssign N outer.1 outer.2.1 outer.2.2 αT) x (N.outWire (vertOfSum (Sum.inr (Sum.inl y))) q))) =
        ∏ h : {h : Fin E.numHost // E.hubPres h = true}, ∏ j : Fin M_ch, ∏ u : Fin (E.nNodes h.1 h.2 j),
          p9_nodeTable K (E.actLeaf h.1).card (E.actLeaf_card_pos h.1 h.2) (E.leafW h.1 j) E.w_min E.hwm
            (hubEvalSym (E.hubAux h.1 j) (E.actLeaf h.1).card (E.leafW h.1 j)) u
            (fun e_t _ p => αT ⟨⟨h, j, e_t⟩, p⟩)
            (fun idx _ p => E.extLeafOf outer.1 outer.2.1 outer.2.2 h.1 j idx p) := by
      simp only [TreeVIdx, Fintype.prod_sigma]
      refine Finset.prod_congr rfl fun h _ => Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun u _ => ?_
      have hSumEq : (fun q => Sum.elim (E.mkAssign N outer.1 outer.2.1 outer.2.2 αT) x
          (N.outWire (E.vTree N h.1 h.2 j u) q)) =
          (fun q => match N.outWire (E.vTree N h.1 h.2 j u) q with
            | Sum.inl e => E.mkAssign N outer.1 outer.2.1 outer.2.2 αT e | Sum.inr b => x b) :=
        funext fun q => by cases N.outWire _ q <;> rfl
      dsimp only [𝒩_out, vertOfSum]; rw [hSumEq]
      exact E.tree_eval_eq K ancEvalSym hubEvalSym N outer.1 outer.2.1 outer.2.2 αT x h.1 h.2 j u _ _
    have hPassProd : (∏ y : E.PassVIdx, 𝒩_out.table (vertOfSum (Sum.inr (Sum.inr y)))
        (fun q => Sum.elim (E.mkAssign N outer.1 outer.2.1 outer.2.2 αT) x (N.outWire (vertOfSum (Sum.inr (Sum.inr y))) q))) =
        ∏ p : E.PassVIdx,
          if ∀ k : Fin E.w_min,
              outer.2.2 ⟨(⟨p.1.1, ⟨p.1.2.1, by have := p.1.2.2; omega⟩⟩, p.2), k⟩ =
              outer.2.2 ⟨(⟨p.1.1, ⟨p.1.2.1 + 1, by have := p.1.2.2; have := E.hRelPos p.1.1; omega⟩⟩, p.2), k⟩
          then (1 : K) else 0 := by
      refine Finset.prod_congr rfl fun p _ => ?_
      have hSumEq : (fun q => Sum.elim (E.mkAssign N outer.1 outer.2.1 outer.2.2 αT) x
          (N.outWire (vertOfSum (Sum.inr (Sum.inr p))) q)) =
          (fun q => match N.outWire (vertOfSum (Sum.inr (Sum.inr p))) q with
            | Sum.inl e => E.mkAssign N outer.1 outer.2.1 outer.2.2 αT e | Sum.inr b => x b) :=
        funext fun q => by cases N.outWire _ q <;> rfl
      dsimp only [𝒩_out]; rw [hSumEq]
      exact E.pass_eval_eq K ancEvalSym hubEvalSym N outer.1 outer.2.1 outer.2.2 αT x p.1.1 p.1.2 p.2 _ _
    exact (congrArg₂ (· * ·) hAncIndep (congrArg₂ (· * ·) hTreeProd hPassProd)).trans (by ring)
  rw [Finset.sum_congr rfl (fun αT _ => hSplitV αT), ← Finset.mul_sum]
  congr 1
  -- Pull `∑ αT : E.TreeEdge → Bool` inside `∏ h, ∏ j` and apply `p9_nodeTable_spec`!
  let hjEquiv : (E.TreeEdge → Bool) ≃
      (∀ p : {h : Fin E.numHost // E.hubPres h = true} × Fin M_ch,
        ∀ e_t : Fin (E.nInt p.1.1 p.1.2 p.2), Fin (E.edgeW p.1.1 p.1.2 p.2 e_t) → Bool) :=
    { toFun := fun αT p e_t q => αT ⟨⟨p.1, p.2, e_t⟩, q⟩
      invFun := fun g z => g (z.1.1, z.1.2.1) z.1.2.2 z.2
      left_inv := fun αT => by funext ⟨⟨h, j, e_t⟩, q⟩; rfl
      right_inv := fun g => by funext ⟨h, j⟩ e_t q; rfl }
  rw [Fintype.sum_equiv hjEquiv _
    (fun g => ∏ p : {h : Fin E.numHost // E.hubPres h = true} × Fin M_ch,
      ∏ u : Fin (E.nNodes p.1.1 p.1.2 p.2),
        p9_nodeTable K (E.actLeaf p.1.1).card (E.actLeaf_card_pos p.1.1 p.1.2) (E.leafW p.1.1 p.2) E.w_min E.hwm
          (hubEvalSym (E.hubAux p.1.1 p.2) (E.actLeaf p.1.1).card (E.leafW p.1.1 p.2)) u
          (fun e_t _ => g p e_t) (fun idx _ => E.extLeafOf outer.1 outer.2.1 outer.2.2 p.1.1 p.2 idx))
    (fun αT => by rw [Fintype.prod_prod_type]; rfl)]
  rw [← Fintype.prod_sum (fun (p : {h : Fin E.numHost // E.hubPres h = true} × Fin M_ch)
      (gp : ∀ e_t : Fin (E.nInt p.1.1 p.1.2 p.2), Fin (E.edgeW p.1.1 p.1.2 p.2 e_t) → Bool) =>
      ∏ u : Fin (E.nNodes p.1.1 p.1.2 p.2),
        p9_nodeTable K (E.actLeaf p.1.1).card (E.actLeaf_card_pos p.1.1 p.1.2) (E.leafW p.1.1 p.2) E.w_min E.hwm
          (hubEvalSym (E.hubAux p.1.1 p.2) (E.actLeaf p.1.1).card (E.leafW p.1.1 p.2)) u
          (fun e_t _ => gp e_t) (fun idx _ => E.extLeafOf outer.1 outer.2.1 outer.2.2 p.1.1 p.2 idx)),
    Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun h _ => Finset.prod_congr rfl fun j _ => ?_
  exact p9_nodeTable_spec K (E.actLeaf h.1).card (E.actLeaf_card_pos h.1 h.2) (E.leafW h.1 j)
    E.w_min E.hwm (hubEvalSym (E.hubAux h.1 j) (E.actLeaf h.1).card (E.leafW h.1 j))
    (E.extLeafOf outer.1 outer.2.1 outer.2.2 h.1 j)

private abbrev AncAssign (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc) :=
  ∀ p : (Fin E.numHost × Fin K_anc) × Fin M_ch,
    Fin (if E.ancPres p.1.1 p.1.2 = true then E.ancChunkW p.1.1 p.1.2 p.2 else 0) → Bool

private abbrev SeamAssign (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc) :=
  ∀ p : Fin E.nSeams × Fin M_ch, Fin (E.seamW p.1 p.2) → Bool

private abbrev RelAssign (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc) :=
  ∀ p : Fin E.nRelays × Fin M_ch, Fin (E.relW p.1 p.2) → Bool

private abbrev UnpadAssign (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc) :=
  E.AncAssign × E.SeamAssign × E.RelAssign

private def embedOuter (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (u : E.UnpadAssign) : E.OuterPad :=
  (fun z => if hlt : z.2.1 < (if E.ancPres z.1.1.1 z.1.1.2 = true then E.ancChunkW z.1.1.1 z.1.1.2 z.1.2 else 0)
            then u.1 z.1 ⟨z.2.1, hlt⟩ else false,
   fun z => if hlt : z.2.1 < E.seamW z.1.1 z.1.2 then u.2.1 z.1 ⟨z.2.1, hlt⟩ else false,
   fun z => if hlt : z.2.1 < E.relW z.1.1.1 z.1.2 then u.2.2 (z.1.1.1, z.1.2) ⟨z.2.1, hlt⟩ else false)

private lemma embedOuter_inj (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc) :
    Function.Injective E.embedOuter := by
  intro u₁ u₂ heq
  have hA := congrArg Prod.fst heq
  have hS := congrArg (fun p => p.2.1) heq
  have hR := congrArg (fun p => p.2.2) heq
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext p q
    have hlt : q.1 < (if E.ancPres p.1.1 p.1.2 = true then max (E.ancChunkW p.1.1 p.1.2 p.2) E.w_min else 0) := by
      by_cases ha : E.ancPres p.1.1 p.1.2 = true
      · exact lt_of_lt_of_eq (lt_of_lt_of_le (lt_of_lt_of_eq q.2 (if_pos ha)) (le_max_left _ _)) (if_pos ha).symm
      · exfalso; exact Nat.not_lt_zero _ (lt_of_lt_of_eq q.2 (if_neg ha))
    have hv := congrFun hA ⟨p, ⟨q.1, hlt⟩⟩
    dsimp only [embedOuter] at hv; rw [dif_pos q.2, dif_pos q.2] at hv; exact hv
  · funext p q
    have hv := congrFun hS ⟨p, ⟨q.1, lt_of_lt_of_le q.2 (le_max_left _ _)⟩⟩
    dsimp only [embedOuter] at hv; rw [dif_pos q.2, dif_pos q.2] at hv; exact hv
  · funext p q
    have hv := congrFun hR ⟨(⟨p.1, ⟨0, E.hRelPos p.1⟩⟩, p.2), ⟨q.1, lt_of_lt_of_le q.2 (E.hRelW p.1 p.2)⟩⟩
    dsimp only [embedOuter] at hv; rw [dif_pos q.2, dif_pos q.2] at hv; exact hv

private lemma outer_not_mem_range (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc)
    (outer : E.OuterPad)
    (hnot : ∀ u : E.UnpadAssign, E.embedOuter u ≠ outer)
    (hConstR : ∀ (ρ : Fin E.nRelays) (j : Fin M_ch) (t : Fin (E.relLen ρ - 1)) (k : Fin E.w_min),
      outer.2.2 ⟨(⟨ρ, ⟨t.1, by have := t.2; omega⟩⟩, j), k⟩ =
      outer.2.2 ⟨(⟨ρ, ⟨t.1 + 1, by have := t.2; have := E.hRelPos ρ; omega⟩⟩, j), k⟩) :
    ∃ (h : {h : Fin E.numHost // E.hubPres h = true}) (j : Fin M_ch),
      ¬ (∀ (idx : Fin (E.actLeaf h.1).card) (p : Fin (max (E.leafW h.1 j idx) E.w_min)),
          E.leafW h.1 j idx ≤ p.1 → E.extLeafOf outer.1 outer.2.1 outer.2.2 h.1 j idx p = false) := by
  have hConstAll : ∀ (ρ : Fin E.nRelays) (j : Fin M_ch) (t : Fin (E.relLen ρ)) (k : Fin E.w_min),
      outer.2.2 ⟨(⟨ρ, t⟩, j), k⟩ = outer.2.2 ⟨(⟨ρ, ⟨0, E.hRelPos ρ⟩⟩, j), k⟩ := by
    intro ρ j t k
    rcases t with ⟨tn, htn⟩
    induction tn with
    | zero => rfl
    | succ m ih =>
      have hm1 : m < E.relLen ρ - 1 := by omega
      exact (hConstR ρ j ⟨m, hm1⟩ k).symm.trans (ih (by omega))
  by_contra hAllOk
  push Not at hAllOk
  let u : E.UnpadAssign :=
    (fun p q => outer.1 ⟨p, ⟨q.1, by
        by_cases ha : E.ancPres p.1.1 p.1.2 = true
        · exact lt_of_lt_of_eq (lt_of_lt_of_le (lt_of_lt_of_eq q.2 (if_pos ha)) (le_max_left _ _)) (if_pos ha).symm
        · exfalso; exact Nat.not_lt_zero _ (lt_of_lt_of_eq q.2 (if_neg ha))⟩⟩,
     fun p q => outer.2.1 ⟨p, ⟨q.1, lt_of_lt_of_le q.2 (le_max_left _ _)⟩⟩,
     fun p q => outer.2.2 ⟨(⟨p.1, ⟨0, E.hRelPos p.1⟩⟩, p.2), ⟨q.1, lt_of_lt_of_le q.2 (E.hRelW p.1 p.2)⟩⟩)
  apply hnot u
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext z; dsimp only [embedOuter, u]
    have ha : E.ancPres z.1.1.1 z.1.1.2 = true := ancEdge_pres z
    by_cases hlt : z.2.1 < (if E.ancPres z.1.1.1 z.1.1.2 = true then E.ancChunkW z.1.1.1 z.1.1.2 z.1.2 else 0)
    · rw [dif_pos hlt]
    · rw [dif_neg hlt]
      have hge : E.ancChunkW z.1.1.1 z.1.1.2 z.1.2 ≤ z.2.1 := by
        have hlt' : ¬ z.2.1 < E.ancChunkW z.1.1.1 z.1.1.2 z.1.2 :=
          fun h => hlt (lt_of_lt_of_eq h (if_pos ha).symm)
        omega
      have hh : E.hubPres z.1.1.1 = true := E.hAncHub _ _ ha
      let idx := E.leafIdxOf z.1.1.1 ⟨z.1.1.2.1, by have := z.1.1.2.2; omega⟩ (E.mem_actLeaf_anc _ _ ha)
      have hW := E.leafW_anc z.1.1.1 z.1.2 z.1.1.2 ha
      have hp : z.2.1 < max (E.leafW z.1.1.1 z.1.2 idx) E.w_min := by
        rw [hW]; exact lt_of_lt_of_eq z.2.2 (if_pos ha)
      have hZero := hAllOk ⟨z.1.1.1, hh⟩ z.1.2 idx ⟨z.2.1, hp⟩ (by show E.leafW _ _ idx ≤ z.2.1; rw [hW]; exact hge)
      have hExtVal : E.extLeafOf outer.1 outer.2.1 outer.2.2 z.1.1.1 z.1.2 idx ⟨z.2.1, hp⟩ = outer.1 z := by
        dsimp only [extLeafOf]
        have hOrd := E.orderIso_leafIdxOf z.1.1.1 ⟨z.1.1.2.1, by have := z.1.1.2.2; omega⟩ (E.mem_actLeaf_anc _ _ ha)
        have h1 : (((E.actLeaf z.1.1.1).orderIsoOfFin rfl idx).1 : Fin (K_anc + K_seam + K_rel)).1 < K_anc := by
          rw [hOrd]; exact z.1.1.2.2
        rw [dif_pos h1]
        have haEq : (⟨(((E.actLeaf z.1.1.1).orderIsoOfFin rfl idx).1 : Fin (K_anc + K_seam + K_rel)).1, h1⟩ : Fin K_anc) =
            z.1.1.2 := Fin.ext (by dsimp only; rw [hOrd])
        have hGen : ∀ (a' : Fin K_anc) (hA : a' = z.1.1.2)
            (hLt : z.2.1 < if E.ancPres z.1.1.1 a' = true then max (E.ancChunkW z.1.1.1 a' z.1.2) E.w_min else 0),
            outer.1 ⟨((z.1.1.1, a'), z.1.2), ⟨z.2.1, hLt⟩⟩ = outer.1 z := by
          rintro a' rfl _; rfl
        exact hGen _ haEq _
      rw [hExtVal] at hZero; exact hZero.symm
  · funext z; dsimp only [embedOuter, u]
    by_cases hlt : z.2.1 < E.seamW z.1.1 z.1.2
    · rw [dif_pos hlt]
    · rw [dif_neg hlt]
      have hsp := E.hSeamSpec z.1.1
      let p₁ := (E.seamEnd z.1.1).1
      have hh : E.hubPres p₁.1 = true := E.hSeamHub p₁.1 p₁.2 hsp.2.1
      let idx := E.leafIdxOf p₁.1 ⟨K_anc + p₁.2.1, by have := p₁.2.2; omega⟩ (E.mem_actLeaf_seam p₁.1 p₁.2 hsp.2.1)
      have hW : E.leafW p₁.1 z.1.2 idx = E.seamW z.1.1 z.1.2 := by
        rw [E.leafW_seam p₁.1 z.1.2 p₁.2 hsp.2.1]; exact (hsp.2.2.2.2.2.2.2 z.1.2).1
      have hp : z.2.1 < max (E.leafW p₁.1 z.1.2 idx) E.w_min := by rw [hW]; exact z.2.2
      have hZero := hAllOk ⟨p₁.1, hh⟩ z.1.2 idx ⟨z.2.1, hp⟩ (by show E.leafW _ _ idx ≤ z.2.1; rw [hW]; omega)
      have hExtVal : E.extLeafOf outer.1 outer.2.1 outer.2.2 p₁.1 z.1.2 idx ⟨z.2.1, hp⟩ = outer.2.1 z := by
        dsimp only [extLeafOf]
        have hOrd := E.orderIso_leafIdxOf p₁.1 ⟨K_anc + p₁.2.1, by have := p₁.2.2; omega⟩ (E.mem_actLeaf_seam p₁.1 p₁.2 hsp.2.1)
        have h1 : ¬ (((E.actLeaf p₁.1).orderIsoOfFin rfl idx).1 : Fin (K_anc + K_seam + K_rel)).1 < K_anc := by
          rw [hOrd]; dsimp only; omega
        have h2 : (((E.actLeaf p₁.1).orderIsoOfFin rfl idx).1 : Fin (K_anc + K_seam + K_rel)).1 < K_anc + K_seam := by
          rw [hOrd]; dsimp only; have := p₁.2.2; omega
        rw [dif_neg h1, dif_pos h2]
        have hrEq : (⟨(((E.actLeaf p₁.1).orderIsoOfFin rfl idx).1 : Fin (K_anc + K_seam + K_rel)).1 - K_anc,
            Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) h2⟩ : Fin K_seam) = p₁.2 := by
          apply Fin.ext; dsimp only; rw [hOrd]; dsimp only; omega
        have hrPres : E.seamPres p₁.1 ⟨_, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) h2⟩ = true := by
          rw [hrEq]; exact hsp.2.1
        have hesUniq : Classical.choose (E.hSeamCov p₁.1 ⟨_, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) h2⟩ hrPres) = z.1.1 := by
          have hcs := Classical.choose_spec (E.hSeamCov p₁.1 ⟨_, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) h2⟩ hrPres)
          have hPair : (p₁.1, (⟨_, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) h2⟩ : Fin K_seam)) = p₁ :=
            Prod.ext rfl hrEq
          rcases hcs with hA | hB
          · exact E.hSeamInj1 _ _ (hA.trans hPair)
          · exact absurd (hB.trans hPair).symm (E.hSeamDisj z.1.1 _)
        have hGen : ∀ (e' : Fin E.nSeams) (he' : e' = z.1.1) (hLt : z.2.1 < max (E.seamW e' z.1.2) E.w_min),
            outer.2.1 ⟨(e', z.1.2), ⟨z.2.1, hLt⟩⟩ = outer.2.1 z := by rintro e' rfl _; rfl
        exact hGen _ hesUniq _
      rw [hExtVal] at hZero; exact hZero.symm
  · funext z; dsimp only [embedOuter, u]
    rw [hConstAll z.1.1.1 z.1.2 z.1.1.2 z.2]
    by_cases hlt : z.2.1 < E.relW z.1.1.1 z.1.2
    · rw [dif_pos hlt]
    · rw [dif_neg hlt]
      let ρ := z.1.1.1
      let n0 := E.relNode ρ ⟨0, Nat.succ_pos _⟩
      have hspR := E.hRelEndSpec ρ
      have hh : E.hubPres n0.1 = true := E.hRelHub n0.1 n0.2.2 hspR.1
      let idx := E.leafIdxOf n0.1 ⟨K_anc + K_seam + n0.2.2.1, by have := n0.2.2.2; omega⟩
        (E.mem_actLeaf_hubRel n0.1 n0.2.2 hspR.1)
      have hW : E.leafW n0.1 z.1.2 idx = E.relW ρ z.1.2 := by
        rw [E.leafW_hubRel n0.1 z.1.2 n0.2.2 hspR.1]; exact hspR.2.2.2.2.1 z.1.2
      have hp : z.2.1 < max (E.leafW n0.1 z.1.2 idx) E.w_min :=
        lt_of_lt_of_le z.2.2 (le_max_right _ _)
      have hZero := hAllOk ⟨n0.1, hh⟩ z.1.2 idx ⟨z.2.1, hp⟩ (by show E.leafW _ _ idx ≤ z.2.1; rw [hW]; dsimp only [ρ]; omega)
      have hExtVal : E.extLeafOf outer.1 outer.2.1 outer.2.2 n0.1 z.1.2 idx ⟨z.2.1, hp⟩ =
          outer.2.2 ⟨(⟨ρ, ⟨0, E.hRelPos ρ⟩⟩, z.1.2), z.2⟩ := by
        dsimp only [extLeafOf]
        have hOrd := E.orderIso_leafIdxOf n0.1 ⟨K_anc + K_seam + n0.2.2.1, by have := n0.2.2.2; omega⟩
          (E.mem_actLeaf_hubRel n0.1 n0.2.2 hspR.1)
        have h1 : ¬ (((E.actLeaf n0.1).orderIsoOfFin rfl idx).1 : Fin (K_anc + K_seam + K_rel)).1 < K_anc := by
          rw [hOrd]; dsimp only; omega
        have h2 : ¬ (((E.actLeaf n0.1).orderIsoOfFin rfl idx).1 : Fin (K_anc + K_seam + K_rel)).1 < K_anc + K_seam := by
          rw [hOrd]; dsimp only; omega
        rw [dif_neg h1, dif_neg h2]
        have hqLt : (((E.actLeaf n0.1).orderIsoOfFin rfl idx).1 : Fin (K_anc + K_seam + K_rel)).1 - (K_anc + K_seam) < K_rel :=
          Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h2)
            (((E.actLeaf n0.1).orderIsoOfFin rfl idx).1 : Fin (K_anc + K_seam + K_rel)).2
        have hqEq : (⟨(((E.actLeaf n0.1).orderIsoOfFin rfl idx).1 : Fin (K_anc + K_seam + K_rel)).1 - (K_anc + K_seam),
            hqLt⟩ : Fin K_rel) = n0.2.2 := by
          apply Fin.ext; dsimp only; rw [hOrd]; dsimp only; omega
        have hqPres : E.hubRelPres n0.1 ⟨_, hqLt⟩ = true := by rw [hqEq]; exact hspR.1
        have hρUniq : Classical.choose (E.hHubRelCov n0.1 ⟨_, hqLt⟩ hqPres) = ρ := by
          have hcs := Classical.choose_spec (E.hHubRelCov n0.1 ⟨_, hqLt⟩ hqPres)
          have hPair : (n0.1, false, (⟨_, hqLt⟩ : Fin K_rel)) = n0 :=
            Prod.ext rfl (Prod.ext (E.hRelEndFalse ρ).1.symm hqEq)
          rcases hcs with hA | hB
          · exact (E.hRelInj _ _ ρ _ (hA.trans hPair)).1
          · exact (E.hRelInj _ _ ρ _ (hB.trans hPair)).1
        have h0Cond : E.relNode (Classical.choose (E.hHubRelCov n0.1 ⟨_, hqLt⟩ hqPres))
            ⟨0, Nat.succ_pos _⟩ = (n0.1, false, ⟨_, hqLt⟩) := by
          rw [hρUniq, hqEq]; exact Prod.ext rfl (Prod.ext (E.hRelEndFalse ρ).1 rfl)
        rw [if_pos h0Cond]
        have hGen : ∀ (ρ' : Fin E.nRelays) (hρ' : ρ' = ρ),
            outer.2.2 ⟨(⟨ρ', ⟨0, E.hRelPos ρ'⟩⟩, z.1.2), z.2⟩ =
            outer.2.2 ⟨(⟨ρ, ⟨0, E.hRelPos ρ⟩⟩, z.1.2), z.2⟩ := by rintro ρ' rfl; rfl
        exact hGen _ hρUniq
      rw [hExtVal] at hZero; exact hZero.symm

private lemma part5_eval_contract (K : Type) [Field K]
    (ancEvalSym :
      ∀ (d_out : ℕ) (refDegs : List ℕ), List Bool →
        ((i : Fin refDegs.length) → (Fin (refDegs[i]) → Bool) → K) → (Fin d_out → Bool) → K)
    (hubEvalSym :
      List Bool → ∀ (k : ℕ) (w : Fin k → ℕ), (∀ i : Fin k, Fin (w i) → Bool) → K)
    (E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc) (N : P9Net E)
    (numVerts : ℕ) (refMap : Fin E.numHost → Fin C_D → Option (Fin numVerts))
    (degIn : Fin numVerts → ℕ) (tablesIn : ∀ v : Fin numVerts, (Fin (degIn v) → Bool) → K)
    (x : Fin E.nExt → Bool) :
    let outRefs : Fin N.outNumVerts → List (Fin numVerts) := fun v =>
      match E.cellSlot (N.outSlot v).1 (N.outSlot v).2 with
      | none => [] | some z => z.2.2.1.filterMap (refMap (N.outSlot v).1)
    let outAux : Fin N.outNumVerts → List Bool := fun v =>
      match E.cellSlot (N.outSlot v).1 (N.outSlot v).2 with
      | none => [] | some z => z.2.2.2.1
    let 𝒩_out : TensorNet K E.nExt :=
      { numVerts := N.outNumVerts
        numIntEdges := N.outNumIntEdges
        deg := N.outDeg
        wire := N.outWire
        int_deg_le_two := N.outInt
        ext_deg_le_one := N.outExt
        table := fun v =>
          p9_evalSym K D_c M_ch K_anc K_seam K_rel C_D hDc ancEvalSym hubEvalSym
            (N.outDeg v) ((outRefs v).map degIn) (outAux v)
            (fun i =>
              let idx : Fin (outRefs v).length := ⟨i.1, by simpa using i.2⟩
              fun bits => tablesIn ((outRefs v)[idx]) (fun p => bits ⟨p.1, by simp [idx]⟩)) }
    let packAncBit : ∀ (h : Fin E.numHost) (a : Fin K_anc),
        (Fin (E.ancExtCnt h a) → Bool) →
        (∀ j : Fin M_ch, Fin (E.ancChunkW h a j) → Bool) → ℕ → Bool :=
      fun h a extB chB p =>
        if hp : p < E.ancExtCnt h a then extB ⟨p, hp⟩
        else
          @dite _ (∃ j : Fin M_ch,
              E.ancExtCnt h a +
                (∑ j' ∈ Finset.univ.filter (fun j' : Fin M_ch => j'.1 < j.1),
                  max (E.ancChunkW h a j') E.w_min) ≤ p ∧
              p < E.ancExtCnt h a +
                (∑ j' ∈ Finset.univ.filter (fun j' : Fin M_ch => j'.1 < j.1),
                  max (E.ancChunkW h a j') E.w_min) +
                max (E.ancChunkW h a j) E.w_min)
            (Classical.propDecidable _)
            (fun hex =>
              let j := Classical.choose hex
              let off := p - (E.ancExtCnt h a +
                ∑ j' ∈ Finset.univ.filter (fun j' : Fin M_ch => j'.1 < j.1),
                  max (E.ancChunkW h a j') E.w_min)
              if hoff : off < E.ancChunkW h a j then chB j ⟨off, hoff⟩
              else false)
            (fun _ => false)
    let leafBitOf : ∀ (h : Fin E.numHost) (_j : Fin M_ch),
        E.AncAssign → E.SeamAssign → E.RelAssign → Fin (E.actLeaf h).card → ℕ → Bool :=
      fun h j α_anc α_seam α_rel idx p =>
        let i : Fin (K_anc + K_seam + K_rel) := ((E.actLeaf h).orderIsoOfFin rfl idx).1
        if h1 : i.1 < K_anc then
          if hlt : p < (if E.ancPres h ⟨i.1, h1⟩ = true then E.ancChunkW h ⟨i.1, h1⟩ j else 0) then
            α_anc ((h, ⟨i.1, h1⟩), j) ⟨p, hlt⟩
          else false
        else if h2 : i.1 < K_anc + K_seam then
          let r : Fin K_seam := ⟨i.1 - K_anc, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) h2⟩
          @dite _ (∃ e : Fin E.nSeams, (E.seamEnd e).1 = (h, r) ∨ (E.seamEnd e).2 = (h, r))
            (Classical.propDecidable _)
            (fun hex =>
              let e := Classical.choose hex
              if hlt : p < E.seamW e j then α_seam (e, j) ⟨p, hlt⟩ else false)
            (fun _ => false)
        else
          let q : Fin K_rel := ⟨i.1 - (K_anc + K_seam), Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h2) i.2⟩
          @dite _ (∃ ρ : Fin E.nRelays,
              E.relNode ρ ⟨0, Nat.succ_pos _⟩ = (h, false, q) ∨
              E.relNode ρ ⟨E.relLen ρ, Nat.lt_succ_self _⟩ = (h, false, q))
            (Classical.propDecidable _)
            (fun hex =>
              let ρ := Classical.choose hex
              if hlt : p < E.relW ρ j then α_rel (ρ, j) ⟨p, hlt⟩ else false)
            (fun _ => false)
    𝒩_out.eval x =
      ∑ α_anc : E.AncAssign, ∑ α_seam : E.SeamAssign, ∑ α_rel : E.RelAssign,
        (∏ h : Fin E.numHost, ∏ a : Fin K_anc,
          if ha : E.ancPres h a = true then
            let refs := (E.ancRefs h a).filterMap (refMap h)
            ancEvalSym
              (E.ancExtCnt h a + ∑ j : Fin M_ch, max (E.ancChunkW h a j) E.w_min)
              (refs.map degIn) (E.ancAux h a)
              (fun i =>
                let idx : Fin refs.length := ⟨i.1, by simpa using i.2⟩
                fun bits => tablesIn (refs[idx]) (fun p => bits ⟨p.1, by simp [idx]⟩))
              (fun p => packAncBit h a (fun q => x (E.ancExtBit h a q))
                (fun j q => α_anc ((h, a), j) ⟨q.1, by simp [ha, q.2]⟩) p.1)
          else 1) *
        (∏ h : Fin E.numHost,
          if E.hubPres h = true then
            ∏ j : Fin M_ch,
              hubEvalSym (E.hubAux h j) (E.actLeaf h).card (E.leafW h j)
                (fun idx p => leafBitOf h j α_anc α_seam α_rel idx p.1)
          else 1) := by
  intro outRefs outAux 𝒩_out packAncBit leafBitOf
  classical
  have hAfterTree := E.part5_after_tree K ancEvalSym hubEvalSym N numVerts refMap degIn tablesIn x
  rw [hAfterTree]
  have hRhsProd : (∑ α_anc : E.AncAssign, ∑ α_seam : E.SeamAssign, ∑ α_rel : E.RelAssign,
        (∏ h : Fin E.numHost, ∏ a : Fin K_anc,
          if ha : E.ancPres h a = true then
            let refs := (E.ancRefs h a).filterMap (refMap h)
            ancEvalSym
              (E.ancExtCnt h a + ∑ j : Fin M_ch, max (E.ancChunkW h a j) E.w_min)
              (refs.map degIn) (E.ancAux h a)
              (fun i =>
                let idx : Fin refs.length := ⟨i.1, by simpa using i.2⟩
                fun bits => tablesIn (refs[idx]) (fun p => bits ⟨p.1, by simp [idx]⟩))
              (fun p => packAncBit h a (fun q => x (E.ancExtBit h a q))
                (fun j q => α_anc ((h, a), j) ⟨q.1, by simp [ha, q.2]⟩) p.1)
          else 1) *
        (∏ h : Fin E.numHost,
          if E.hubPres h = true then
            ∏ j : Fin M_ch,
              hubEvalSym (E.hubAux h j) (E.actLeaf h).card (E.leafW h j)
                (fun idx p => leafBitOf h j α_anc α_seam α_rel idx p.1)
          else 1)) =
      ∑ u : E.UnpadAssign,
        (∏ h : Fin E.numHost, ∏ a : Fin K_anc,
          if ha : E.ancPres h a = true then
            let refs := (E.ancRefs h a).filterMap (refMap h)
            ancEvalSym
              (E.ancExtCnt h a + ∑ j : Fin M_ch, max (E.ancChunkW h a j) E.w_min)
              (refs.map degIn) (E.ancAux h a)
              (fun i =>
                let idx : Fin refs.length := ⟨i.1, by simpa using i.2⟩
                fun bits => tablesIn (refs[idx]) (fun p => bits ⟨p.1, by simp [idx]⟩))
              (fun p => packAncBit h a (fun q => x (E.ancExtBit h a q))
                (fun j q => u.1 ((h, a), j) ⟨q.1, by simp [ha, q.2]⟩) p.1)
          else 1) *
        (∏ h : Fin E.numHost,
          if E.hubPres h = true then
            ∏ j : Fin M_ch,
              hubEvalSym (E.hubAux h j) (E.actLeaf h).card (E.leafW h j)
                (fun idx p => leafBitOf h j u.1 u.2.1 u.2.2 idx p.1)
          else 1) := by
    simp only [UnpadAssign, Fintype.sum_prod_type]
  rw [hRhsProd]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image E.embedOuter))]
  swap
  · intro outer _ hnot
    by_cases hConstR : ∀ (ρ : Fin E.nRelays) (j : Fin M_ch) (t : Fin (E.relLen ρ - 1)) (k : Fin E.w_min),
        outer.2.2 ⟨(⟨ρ, ⟨t.1, by have := t.2; omega⟩⟩, j), k⟩ =
        outer.2.2 ⟨(⟨ρ, ⟨t.1 + 1, by have := t.2; have := E.hRelPos ρ; omega⟩⟩, j), k⟩
    · rcases E.outer_not_mem_range outer (fun u hu => hnot (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, hu⟩)) hConstR with
        ⟨h, j, hBad⟩
      have hZero : (∏ h' : {h : Fin E.numHost // E.hubPres h = true}, ∏ j' : Fin M_ch,
          if ∀ (idx : Fin (E.actLeaf h'.1).card) (p : Fin (max (E.leafW h'.1 j' idx) E.w_min)),
              E.leafW h'.1 j' idx ≤ p.1 → E.extLeafOf outer.1 outer.2.1 outer.2.2 h'.1 j' idx p = false then
            hubEvalSym (E.hubAux h'.1 j') (E.actLeaf h'.1).card (E.leafW h'.1 j')
              (fun idx p => E.extLeafOf outer.1 outer.2.1 outer.2.2 h'.1 j' idx
                ⟨p.1, lt_of_lt_of_le p.2 (le_max_left _ _)⟩)
          else 0) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ h) ?_
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        rw [if_neg hBad]
      rw [hZero, mul_zero]
    · push Not at hConstR
      rcases hConstR with ⟨ρ, j, t, k, hne⟩
      have hZero : (∏ p : E.PassVIdx,
          if ∀ k' : Fin E.w_min,
              outer.2.2 ⟨(⟨p.1.1, ⟨p.1.2.1, by have := p.1.2.2; omega⟩⟩, p.2), k'⟩ =
              outer.2.2 ⟨(⟨p.1.1, ⟨p.1.2.1 + 1, by have := p.1.2.2; have := E.hRelPos p.1.1; omega⟩⟩, p.2), k'⟩
          then (1 : K) else 0) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ (⟨ρ, t⟩, j)) ?_
        rw [if_neg]; intro hall; exact hne (hall k)
      rw [hZero, mul_zero, zero_mul]
  · rw [Finset.sum_image (fun u₁ _ u₂ _ h => E.embedOuter_inj h)]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hPass1 : (∏ p : E.PassVIdx,
        if ∀ k : Fin E.w_min,
            (E.embedOuter u).2.2 ⟨(⟨p.1.1, ⟨p.1.2.1, by have := p.1.2.2; omega⟩⟩, p.2), k⟩ =
            (E.embedOuter u).2.2 ⟨(⟨p.1.1, ⟨p.1.2.1 + 1, by have := p.1.2.2; have := E.hRelPos p.1.1; omega⟩⟩, p.2), k⟩
        then (1 : K) else 0) = 1 := by
      refine Finset.prod_eq_one fun p _ => ?_
      rw [if_pos (fun _ => by dsimp only [embedOuter])]
    rw [hPass1, mul_one]
    congr 1
    · have hAncSub : (∏ p : E.AncVIdx,
          𝒩_out.table (E.vAnc N p.1.1 p.1.2 p.2)
            (fun q => Sum.elim (E.mkAssign N (E.embedOuter u).1 (E.embedOuter u).2.1 (E.embedOuter u).2.2 (fun _ => false)) x
              (N.outWire (E.vAnc N p.1.1 p.1.2 p.2) q))) =
          ∏ p : E.AncVIdx,
            let refs := (E.ancRefs p.1.1 p.1.2).filterMap (refMap p.1.1)
            ancEvalSym
              (E.ancExtCnt p.1.1 p.1.2 + ∑ j : Fin M_ch, max (E.ancChunkW p.1.1 p.1.2 j) E.w_min)
              (refs.map degIn) (E.ancAux p.1.1 p.1.2)
              (fun i =>
                let idx : Fin refs.length := ⟨i.1, by simpa using i.2⟩
                fun bits => tablesIn (refs[idx]) (fun q => bits ⟨q.1, by simp [idx]⟩))
              (fun q => packAncBit p.1.1 p.1.2 (fun r => x (E.ancExtBit p.1.1 p.1.2 r))
                (fun j r => u.1 ((p.1.1, p.1.2), j) ⟨r.1, by simp [p.2, r.2]⟩) q.1) := by
        refine Finset.prod_congr rfl fun p _ => ?_
        have hEqA := E.anc_eval_eq K ancEvalSym hubEvalSym N (E.embedOuter u).1 (E.embedOuter u).2.1 (E.embedOuter u).2.2
          (fun _ => false) x p.1.1 p.1.2 p.2
          (fun j k hk => by dsimp only [embedOuter]; rw [dif_neg (fun h => Nat.not_lt.mpr hk (lt_of_lt_of_eq h (if_pos p.2)))])
          numVerts refMap degIn tablesIn
        have hSumEq : (fun q => Sum.elim (E.mkAssign N (E.embedOuter u).1 (E.embedOuter u).2.1 (E.embedOuter u).2.2 (fun _ => false)) x
            (N.outWire (E.vAnc N p.1.1 p.1.2 p.2) q)) =
            (fun q => match N.outWire (E.vAnc N p.1.1 p.1.2 p.2) q with
              | Sum.inl e => E.mkAssign N (E.embedOuter u).1 (E.embedOuter u).2.1 (E.embedOuter u).2.2 (fun _ => false) e
              | Sum.inr b => x b) := funext fun q => by cases N.outWire _ q <;> rfl
        dsimp only [𝒩_out]; rw [hSumEq, hEqA]
        congr 1; funext q; dsimp only [packAncBit]
        by_cases h1 : q.1 < E.ancExtCnt p.1.1 p.1.2
        · rw [dif_pos h1, dif_pos h1]
        · rw [dif_neg h1, dif_neg h1]
          by_cases h2 : ∃ j : Fin M_ch,
              E.ancExtCnt p.1.1 p.1.2 +
                (∑ j' ∈ Finset.univ.filter (fun j' : Fin M_ch => j'.1 < j.1),
                  max (E.ancChunkW p.1.1 p.1.2 j') E.w_min) ≤ q.1 ∧
              q.1 < E.ancExtCnt p.1.1 p.1.2 +
                (∑ j' ∈ Finset.univ.filter (fun j' : Fin M_ch => j'.1 < j.1),
                  max (E.ancChunkW p.1.1 p.1.2 j') E.w_min) +
                max (E.ancChunkW p.1.1 p.1.2 j) E.w_min
          · rw [dif_pos h2, dif_pos h2]
            by_cases h3 : q.1 - (E.ancExtCnt p.1.1 p.1.2 +
                ∑ j' ∈ Finset.univ.filter (fun j' : Fin M_ch => j'.1 < (Classical.choose h2).1),
                  max (E.ancChunkW p.1.1 p.1.2 j') E.w_min) < E.ancChunkW p.1.1 p.1.2 (Classical.choose h2)
            · rw [dif_pos h3, dif_pos h3]
              dsimp only [embedOuter]
              rw [dif_pos (lt_of_lt_of_eq h3 (if_pos p.2).symm)]
            · rw [dif_neg h3, dif_neg h3]
          · rw [dif_neg h2, dif_neg h2]
      rw [hAncSub]
      have hFiltProd : (∏ p : Fin E.numHost × Fin K_anc,
          if ha : E.ancPres p.1 p.2 = true then
            let refs := (E.ancRefs p.1 p.2).filterMap (refMap p.1)
            ancEvalSym
              (E.ancExtCnt p.1 p.2 + ∑ j : Fin M_ch, max (E.ancChunkW p.1 p.2 j) E.w_min)
              (refs.map degIn) (E.ancAux p.1 p.2)
              (fun i =>
                let idx : Fin refs.length := ⟨i.1, by simpa using i.2⟩
                fun bits => tablesIn (refs[idx]) (fun q => bits ⟨q.1, by simp [idx]⟩))
              (fun q => packAncBit p.1 p.2 (fun r => x (E.ancExtBit p.1 p.2 r))
                (fun j r => u.1 ((p.1, p.2), j) ⟨r.1, by simp [ha, r.2]⟩) q.1)
          else 1) =
          ∏ p : E.AncVIdx,
            let refs := (E.ancRefs p.1.1 p.1.2).filterMap (refMap p.1.1)
            ancEvalSym
              (E.ancExtCnt p.1.1 p.1.2 + ∑ j : Fin M_ch, max (E.ancChunkW p.1.1 p.1.2 j) E.w_min)
              (refs.map degIn) (E.ancAux p.1.1 p.1.2)
              (fun i =>
                let idx : Fin refs.length := ⟨i.1, by simpa using i.2⟩
                fun bits => tablesIn (refs[idx]) (fun q => bits ⟨q.1, by simp [idx]⟩))
              (fun q => packAncBit p.1.1 p.1.2 (fun r => x (E.ancExtBit p.1.1 p.1.2 r))
                (fun j r => u.1 ((p.1.1, p.1.2), j) ⟨r.1, by simp [p.2, r.2]⟩) q.1) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun p : Fin E.numHost × Fin K_anc => E.ancPres p.1 p.2 = true)]
        rw [Finset.prod_eq_one (fun p hp => dif_neg (Finset.mem_filter.mp hp).2), mul_one]
        refine (Finset.prod_bij (fun (p : E.AncVIdx) _ => p.1) (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩)
          (fun _ _ _ _ h => Subtype.ext h) (fun p hp => ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
          (fun p _ => by rw [dif_pos p.2])).symm
      rw [Fintype.prod_prod_type] at hFiltProd
      exact hFiltProd.symm
    · -- Hub product matches
      have hExtMatch : ∀ (h : Fin E.numHost) (j : Fin M_ch) (idx : Fin (E.actLeaf h).card)
          (p : Fin (max (E.leafW h j idx) E.w_min)),
          E.extLeafOf (E.embedOuter u).1 (E.embedOuter u).2.1 (E.embedOuter u).2.2 h j idx p =
            if E.leafW h j idx ≤ p.1 then false else leafBitOf h j u.1 u.2.1 u.2.2 idx p.1 := by
        intro h j idx p
        dsimp only [extLeafOf, leafBitOf, embedOuter]
        let i := ((E.actLeaf h).orderIsoOfFin rfl idx).1
        have hiMem : i ∈ E.actLeaf h := ((E.actLeaf h).orderIsoOfFin rfl idx).2
        simp only [p9_cellActLeafSet, Finset.mem_filter, Finset.mem_univ, true_and] at hiMem
        by_cases h1 : i.1 < K_anc
        · rw [dif_pos h1] at hiMem
          have hW : E.leafW h j idx = E.ancChunkW h ⟨i.1, h1⟩ j := by
            dsimp only [leafW, p9_cellLeafW]; rw [dif_pos h1]
          by_cases hge : E.leafW h j idx ≤ p.1
          · simp only [i, h1, hge, ↓reduceDIte, ↓reduceIte]
            rw [dif_neg (by rw [if_pos hiMem, ← hW]; omega)]
          · simp only [i, h1, hge, ↓reduceDIte, ↓reduceIte]
        · rw [dif_neg h1] at hiMem
          by_cases h2 : i.1 < K_anc + K_seam
          · rw [dif_pos h2] at hiMem
            let r : Fin K_seam := ⟨i.1 - K_anc, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) h2⟩
            have hex := E.hSeamCov h r hiMem
            have hW : E.leafW h j idx = E.seamW (Classical.choose hex) j := by
              have hW0 : E.leafW h j idx = E.seamChunkW h r j := by
                dsimp only [leafW, p9_cellLeafW]; rw [dif_neg h1, dif_pos h2]
              rw [hW0]
              have hsp := E.hSeamSpec (Classical.choose hex)
              rcases Classical.choose_spec hex with he1 | he2
              · rw [he1] at hsp; exact (hsp.2.2.2.2.2.2.2 j).1
              · rw [he2] at hsp; exact (hsp.2.2.2.2.2.2.2 j).2
            by_cases hge : E.leafW h j idx ≤ p.1
            · simp only [i, h1, h2, hge, ↓reduceDIte, ↓reduceIte]
              rw [dif_neg (by rw [← hW]; omega)]
            · simp only [i, h1, h2, hge, ↓reduceDIte, ↓reduceIte]
              rw [dif_pos hex]
          · rw [dif_neg h2] at hiMem
            let q : Fin K_rel := ⟨i.1 - (K_anc + K_seam), Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h2) i.2⟩
            have hex := E.hHubRelCov h q hiMem
            have hW : E.leafW h j idx = E.relW (Classical.choose hex) j := by
              have hW0 : E.leafW h j idx = E.hubRelW h q j := by
                dsimp only [leafW, p9_cellLeafW]; rw [dif_neg h1, dif_neg h2]
              rw [hW0]
              have hsp := E.hRelEndSpec (Classical.choose hex)
              rcases Classical.choose_spec hex with h0 | hL
              · have h1' : (E.relNode (Classical.choose hex) ⟨0, Nat.succ_pos _⟩).1 = h := congrArg Prod.fst h0
                have h2' : (E.relNode (Classical.choose hex) ⟨0, Nat.succ_pos _⟩).2.2 = q := congrArg (fun z => z.2.2) h0
                have hw := hsp.2.2.2.2.1 j; rw [h1', h2'] at hw; exact hw
              · have h1' : (E.relNode (Classical.choose hex) ⟨E.relLen (Classical.choose hex), Nat.lt_succ_self _⟩).1 = h := congrArg Prod.fst hL
                have h2' : (E.relNode (Classical.choose hex) ⟨E.relLen (Classical.choose hex), Nat.lt_succ_self _⟩).2.2 = q := congrArg (fun z => z.2.2) hL
                have hw := hsp.2.2.2.2.2.2.2.2.2 j; rw [h1', h2'] at hw; exact hw
            by_cases hge : E.leafW h j idx ≤ p.1
            · simp only [i, h1, h2, hge, ↓reduceDIte, ↓reduceIte]
              split_ifs with _ hlt hlt
              · exfalso; rw [← hW] at hlt; omega
              · rfl
              · exfalso; rw [← hW] at hlt; omega
              · rfl
            · simp only [i, h1, h2, hge, ↓reduceDIte, ↓reduceIte]
              rw [dif_pos hex]
              split_ifs <;> rfl
      have hSubHub : (∏ h : {h : Fin E.numHost // E.hubPres h = true}, ∏ j : Fin M_ch,
          if ∀ (idx : Fin (E.actLeaf h.1).card) (p : Fin (max (E.leafW h.1 j idx) E.w_min)),
              E.leafW h.1 j idx ≤ p.1 → E.extLeafOf (E.embedOuter u).1 (E.embedOuter u).2.1 (E.embedOuter u).2.2 h.1 j idx p = false then
            hubEvalSym (E.hubAux h.1 j) (E.actLeaf h.1).card (E.leafW h.1 j)
              (fun idx p => E.extLeafOf (E.embedOuter u).1 (E.embedOuter u).2.1 (E.embedOuter u).2.2 h.1 j idx
                ⟨p.1, lt_of_lt_of_le p.2 (le_max_left _ _)⟩)
          else 0) =
          ∏ h : {h : Fin E.numHost // E.hubPres h = true}, ∏ j : Fin M_ch,
            hubEvalSym (E.hubAux h.1 j) (E.actLeaf h.1).card (E.leafW h.1 j)
              (fun idx p => leafBitOf h.1 j u.1 u.2.1 u.2.2 idx p.1) := by
        refine Finset.prod_congr rfl fun h _ => Finset.prod_congr rfl fun j _ => ?_
        rw [if_pos (fun idx p hp => by rw [hExtMatch, if_pos hp])]
        congr 1; funext idx p; rw [hExtMatch, if_neg (not_le.mpr p.2)]
      rw [hSubHub]
      symm
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun h : Fin E.numHost => E.hubPres h = true)]
      rw [Finset.prod_eq_one (fun h hh => if_neg (Finset.mem_filter.mp hh).2), mul_one]
      exact (Finset.prod_bij (fun (h : {h : Fin E.numHost // E.hubPres h = true}) _ => h.1)
        (fun h _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun h hh => ⟨⟨h, (Finset.mem_filter.mp hh).2⟩, Finset.mem_univ _, rfl⟩)
        (fun h _ => (if_pos h.2).symm)).symm

end P9Env

end SimpleOmega94.LocalConcStep9

open BigOperators
open scoped Classical
open SimpleOmega94
open SimpleOmega94.LocalConcStep9

/-- **Solution matching `SimpleOmega94.local_conc_step9` byte-for-byte.** -/
theorem solution :
    ∀ (K : Type) [Field K]
      (D_c M_ch K_anc K_seam K_rel C_D : ℕ),
      1 ≤ M_ch → ∀ (hKanc : 1 ≤ K_anc), 1 ≤ C_D →
      let K_hub : ℕ := K_anc + K_seam + K_rel
      ∀ (hDc : K_anc + M_ch * (2 * K_hub + K_rel) ≤ D_c),
      ∀ (ancEvalSym :
          ∀ (d_out : ℕ) (refDegs : List ℕ),
            List Bool →
            ((i : Fin refDegs.length) → (Fin (refDegs[i]) → Bool) → K) →
            (Fin d_out → Bool) → K)
        (hubEvalSym :
          List Bool → ∀ (k : ℕ) (w : Fin k → ℕ),
            (∀ i : Fin k, Fin (w i) → Bool) → K),
        ∃ (B_aux : ℕ)
          (evalSym :
            ∀ (d_out : ℕ) (refDegs : List ℕ),
              List Bool →
              ((i : Fin refDegs.length) → (Fin (refDegs[i]) → Bool) → K) →
              (Fin d_out → Bool) → K)
          (compileCell :
            ∀ (numCols _w_min : ℕ),
              Fin numCols →
              Bool →
              (Fin K_anc → Bool) →
              (Fin K_anc → ℕ) →
              (Fin K_anc → List (Fin C_D)) →
              (Fin K_anc → List Bool) →
              (Fin K_anc → Fin M_ch → ℕ) →
              (Fin K_seam → Bool) →
              (Fin K_seam → Fin numCols) →
              (Fin K_seam → Fin K_seam) →
              (Fin K_seam → Fin M_ch → ℕ) →
              (Fin K_rel → Bool) →
              (Fin K_rel → Fin numCols) →
              (Fin K_rel → Bool) →
              (Fin K_rel → Fin K_rel) →
              (Fin K_rel → Fin M_ch → ℕ) →
              (Fin M_ch → List Bool) →
              (Fin K_rel → Bool) →
              (Fin K_rel → Fin 2 → Fin numCols × Bool × Fin K_rel) →
              Fin D_c →
              Option (Bool × ℕ × List (Fin C_D) × List Bool × ℕ ×
                (Fin numCols × Fin D_c → ℕ))),
          1 ≤ B_aux ∧
          (∀ (numCols w_min : ℕ) (_hnc : numCols ≤ C_D) (_hwm : 1 ≤ w_min)
              (myCol : Fin numCols) (hubPres : Bool)
              (ancPres : Fin K_anc → Bool) (ancExtCnt : Fin K_anc → ℕ)
              (ancRefs : Fin K_anc → List (Fin C_D)) (ancAux : Fin K_anc → List Bool)
              (ancChunkW : Fin K_anc → Fin M_ch → ℕ)
              (seamPres : Fin K_seam → Bool) (seamNbrCol : Fin K_seam → Fin numCols)
              (seamNbrIdx : Fin K_seam → Fin K_seam) (seamChunkW : Fin K_seam → Fin M_ch → ℕ)
              (hubRelPres : Fin K_rel → Bool) (hubRelNbrCol : Fin K_rel → Fin numCols)
              (hubRelNbrIsPass : Fin K_rel → Bool) (hubRelNbrIdx : Fin K_rel → Fin K_rel)
              (hubRelW : Fin K_rel → Fin M_ch → ℕ) (hubAux : Fin M_ch → List Bool)
              (passPres : Fin K_rel → Bool)
              (passEnd : Fin K_rel → Fin 2 → Fin numCols × Bool × Fin K_rel)
              (maxW maxHubAux : ℕ),
              (∀ a j, ancPres a = true → ancChunkW a j ≤ maxW) →
              (∀ r j, seamPres r = true → seamChunkW r j ≤ maxW) →
              (∀ q j, hubRelPres q = true → hubRelW q j ≤ w_min) →
              (∀ j, (hubAux j).length ≤ maxHubAux) →
              ∀ s : Fin D_c,
                match compileCell numCols w_min myCol hubPres ancPres ancExtCnt ancRefs ancAux
                    ancChunkW seamPres seamNbrCol seamNbrIdx seamChunkW hubRelPres hubRelNbrCol
                    hubRelNbrIsPass hubRelNbrIdx hubRelW hubAux passPres passEnd s with
                | none => True
                | some (isFrz, dOut, refIdxs, auxB, extCnt, nbrBW) =>
                  dOut = extCnt + ∑ cs : Fin numCols × Fin D_c, nbrBW cs ∧
                  nbrBW (myCol, s) = 0 ∧
                  (isFrz = true →
                    ∃ a : Fin K_anc,
                      s.1 = a.1 ∧ ancPres a = true ∧ refIdxs = ancRefs a ∧
                      auxB.length = 2 + (ancAux a).length ∧
                      extCnt = ancExtCnt a ∧
                      dOut = ancExtCnt a + ∑ j : Fin M_ch, max (ancChunkW a j) w_min) ∧
                  (isFrz = false →
                    refIdxs = [] ∧ extCnt = 0 ∧
                    auxB.length ≤ B_aux * (Nat.log 2 (max w_min maxW) + 1) + maxHubAux)) ∧
          (∀ (numHost numCols nExt numVerts w_min : ℕ),
              numCols ≤ C_D → 1 ≤ w_min →
              ∀ (adj : Fin numHost → Fin numHost → Bool),
                (∀ u v, adj u v = adj v u) →
                (∀ u, adj u u = false) →
                ∀ (col : Fin numHost → Fin numCols),
                  (∀ u v, u ≠ v →
                    (adj u v = true ∨ ∃ w, adj u w = true ∧ adj w v = true) → col u ≠ col v) →
                  ∀ (hubPres : Fin numHost → Bool)
                    (ancPres : Fin numHost → Fin K_anc → Bool)
                    (ancExtCnt : Fin numHost → Fin K_anc → ℕ)
                    (ancExtBit : ∀ h a, Fin (ancExtCnt h a) → Fin nExt)
                    (ancRefs : Fin numHost → Fin K_anc → List (Fin C_D))
                    (ancAux : Fin numHost → Fin K_anc → List Bool)
                    (ancChunkW : Fin numHost → Fin K_anc → Fin M_ch → ℕ)
                    (seamPres : Fin numHost → Fin K_seam → Bool)
                    (seamNbrCol : Fin numHost → Fin K_seam → Fin numCols)
                    (seamNbrIdx : Fin numHost → Fin K_seam → Fin K_seam)
                    (seamChunkW : Fin numHost → Fin K_seam → Fin M_ch → ℕ)
                    (hubRelPres : Fin numHost → Fin K_rel → Bool)
                    (hubRelNbrCol : Fin numHost → Fin K_rel → Fin numCols)
                    (hubRelNbrIsPass : Fin numHost → Fin K_rel → Bool)
                    (hubRelNbrIdx : Fin numHost → Fin K_rel → Fin K_rel)
                    (hubRelW : Fin numHost → Fin K_rel → Fin M_ch → ℕ)
                    (hubAux : Fin numHost → Fin M_ch → List Bool)
                    (passPres : Fin numHost → Fin K_rel → Bool)
                    (passEnd : Fin numHost → Fin K_rel → Fin 2 → Fin numCols × Bool × Fin K_rel)
                    (nSeams : ℕ)
                    (seamEnd : Fin nSeams → (Fin numHost × Fin K_seam) × (Fin numHost × Fin K_seam))
                    (seamW : Fin nSeams → Fin M_ch → ℕ)
                    (nRelays : ℕ)
                    (relLen : Fin nRelays → ℕ)
                    (relNode : ∀ ρ : Fin nRelays, Fin (relLen ρ + 1) → Fin numHost × Bool × Fin K_rel)
                    (relW : Fin nRelays → Fin M_ch → ℕ),
                    (∀ h, hubPres h = true → ancPres h ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hKanc⟩ = true) →
                    (∀ h a, ancPres h a = true → hubPres h = true) →
                    (∀ h r, seamPres h r = true → hubPres h = true) →
                    (∀ h q, hubRelPres h q = true → hubPres h = true) →
                    (∀ h₁ a₁ p₁ h₂ a₂ p₂,
                      ancPres h₁ a₁ = true → ancPres h₂ a₂ = true →
                      ancExtBit h₁ a₁ p₁ = ancExtBit h₂ a₂ p₂ →
                      h₁ = h₂ ∧ a₁ = a₂ ∧ p₁.1 = p₂.1) →
                    (∀ e : Fin nSeams,
                      let p₁ := (seamEnd e).1
                      let p₂ := (seamEnd e).2
                      adj p₁.1 p₂.1 = true ∧
                      seamPres p₁.1 p₁.2 = true ∧ seamPres p₂.1 p₂.2 = true ∧
                      seamNbrCol p₁.1 p₁.2 = col p₂.1 ∧ seamNbrIdx p₁.1 p₁.2 = p₂.2 ∧
                      seamNbrCol p₂.1 p₂.2 = col p₁.1 ∧ seamNbrIdx p₂.1 p₂.2 = p₁.2 ∧
                      (∀ j, seamChunkW p₁.1 p₁.2 j = seamW e j ∧ seamChunkW p₂.1 p₂.2 j = seamW e j)) →
                    (∀ e₁ e₂ : Fin nSeams, (seamEnd e₁).1 = (seamEnd e₂).1 → e₁ = e₂) →
                    (∀ e₁ e₂ : Fin nSeams, (seamEnd e₁).2 = (seamEnd e₂).2 → e₁ = e₂) →
                    (∀ e₁ e₂ : Fin nSeams, (seamEnd e₁).1 ≠ (seamEnd e₂).2) →
                    (∀ h r, seamPres h r = true →
                      ∃ e : Fin nSeams, (seamEnd e).1 = (h, r) ∨ (seamEnd e).2 = (h, r)) →
                    ∀ (hRelPos : ∀ ρ, 1 ≤ relLen ρ),
                    (∀ ρ j, relW ρ j ≤ w_min) →
                    (∀ ρ, (relNode ρ ⟨0, Nat.succ_pos _⟩).2.1 = false ∧
                          (relNode ρ ⟨relLen ρ, Nat.lt_succ_self _⟩).2.1 = false) →
                    (∀ ρ (t : Fin (relLen ρ + 1)), 0 < t.1 → t.1 < relLen ρ → (relNode ρ t).2.1 = true) →
                    (∀ ρ (t : Fin (relLen ρ)),
                      adj (relNode ρ ⟨t.1, Nat.lt_succ_of_lt t.2⟩).1
                          (relNode ρ ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩).1 = true) →
                    (∀ ρ₁ t₁ ρ₂ t₂, relNode ρ₁ t₁ = relNode ρ₂ t₂ → ρ₁ = ρ₂ ∧ t₁.1 = t₂.1) →
                    (∀ ρ,
                      let n0 := relNode ρ ⟨0, Nat.succ_pos _⟩
                      let n1 := relNode ρ ⟨1, Nat.lt_succ_of_le (hRelPos ρ)⟩
                      let nL := relNode ρ ⟨relLen ρ, Nat.lt_succ_self _⟩
                      let nLm := relNode ρ ⟨relLen ρ - 1, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩
                      hubRelPres n0.1 n0.2.2 = true ∧
                      hubRelNbrCol n0.1 n0.2.2 = col n1.1 ∧
                      hubRelNbrIsPass n0.1 n0.2.2 = n1.2.1 ∧
                      hubRelNbrIdx n0.1 n0.2.2 = n1.2.2 ∧
                      (∀ j, hubRelW n0.1 n0.2.2 j = relW ρ j) ∧
                      hubRelPres nL.1 nL.2.2 = true ∧
                      hubRelNbrCol nL.1 nL.2.2 = col nLm.1 ∧
                      hubRelNbrIsPass nL.1 nL.2.2 = nLm.2.1 ∧
                      hubRelNbrIdx nL.1 nL.2.2 = nLm.2.2 ∧
                      (∀ j, hubRelW nL.1 nL.2.2 j = relW ρ j)) →
                    (∀ ρ (t : Fin (relLen ρ + 1)) (_ht0 : 0 < t.1) (htL : t.1 < relLen ρ),
                      let nt := relNode ρ t
                      let np := relNode ρ ⟨t.1 - 1, Nat.lt_succ_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) htL)⟩
                      let nn := relNode ρ ⟨t.1 + 1, Nat.succ_lt_succ htL⟩
                      passPres nt.1 nt.2.2 = true ∧
                      passEnd nt.1 nt.2.2 0 = (col np.1, np.2.1, np.2.2) ∧
                      passEnd nt.1 nt.2.2 1 = (col nn.1, nn.2.1, nn.2.2)) →
                    (∀ h q, hubRelPres h q = true →
                      ∃ ρ : Fin nRelays,
                        relNode ρ ⟨0, Nat.succ_pos _⟩ = (h, false, q) ∨
                        relNode ρ ⟨relLen ρ, Nat.lt_succ_self _⟩ = (h, false, q)) →
                    (∀ h p, passPres h p = true →
                      ∃ (ρ : Fin nRelays) (t : Fin (relLen ρ + 1)),
                        0 < t.1 ∧ t.1 < relLen ρ ∧ relNode ρ t = (h, true, p)) →
                    ∀ (refMap : Fin numHost → Fin C_D → Option (Fin numVerts))
                      (degIn : Fin numVerts → ℕ),
                      let cellSlot := fun h =>
                        compileCell numCols w_min (col h) (hubPres h) (ancPres h) (ancExtCnt h)
                          (ancRefs h) (ancAux h) (ancChunkW h) (seamPres h) (seamNbrCol h)
                          (seamNbrIdx h) (seamChunkW h) (hubRelPres h) (hubRelNbrCol h)
                          (hubRelNbrIsPass h) (hubRelNbrIdx h) (hubRelW h) (hubAux h)
                          (passPres h) (passEnd h)
                      ∃ (outNumVerts outNumIntEdges outNumBundles : ℕ)
                        (outDeg : Fin outNumVerts → ℕ)
                        (outWire : ∀ v : Fin outNumVerts, Fin (outDeg v) → Fin outNumIntEdges ⊕ Fin nExt)
                        (outInt : ∀ e : Fin outNumIntEdges,
                          (Finset.univ.filter fun vp : Σ v : Fin outNumVerts, Fin (outDeg v) =>
                            outWire vp.1 vp.2 = Sum.inl e).card ≤ 2)
                        (outExt : ∀ b : Fin nExt,
                          (Finset.univ.filter fun vp : Σ v : Fin outNumVerts, Fin (outDeg v) =>
                            outWire vp.1 vp.2 = Sum.inr b).card ≤ 1)
                        (outSlot : Fin outNumVerts → Fin numHost × Fin D_c)
                        (outFrozen : Fin outNumVerts → Bool)
                        (outBundle : Fin outNumIntEdges → Fin outNumBundles)
                        (outRefs : Fin outNumVerts → List (Fin numVerts))
                        (outAux : Fin outNumVerts → List Bool),
                        Function.Injective outSlot ∧
                        (∀ h s, match cellSlot h s with
                          | none => ∀ v : Fin outNumVerts, outSlot v ≠ (h, s)
                          | some (isFrz, dOut, refIdxs, auxB, extCnt, nbrBW) =>
                            ∃ v : Fin outNumVerts,
                              outSlot v = (h, s) ∧
                              outFrozen v = isFrz ∧
                              outDeg v = dOut ∧
                              outRefs v = refIdxs.filterMap (refMap h) ∧
                              outAux v = auxB ∧
                              dOut = extCnt + ∑ cs : Fin numCols × Fin D_c, nbrBW cs ∧
                              nbrBW (col h, s) = 0 ∧
                              (∀ p : Fin (outDeg v), p.1 < extCnt ↔ ∃ b, outWire v p = Sum.inr b) ∧
                              (isFrz = true →
                                ∀ (a : Fin K_anc), s.1 = a.1 →
                                  ∀ (p : Fin (outDeg v)) (hp : p.1 < ancExtCnt h a),
                                    outWire v p = Sum.inr (ancExtBit h a ⟨p.1, hp⟩)) ∧
                              (∀ (c' : Fin numCols) (s' : Fin D_c) (h' : Fin numHost)
                                  (v' : Fin outNumVerts),
                                (h' = h ∨ adj h h' = true) → col h' = c' →
                                outSlot v' = (h', s') → v' ≠ v →
                                (Finset.univ.filter (fun e : Fin outNumIntEdges =>
                                  (∃ p, outWire v p = Sum.inl e) ∧
                                  (∃ q, outWire v' q = Sum.inl e))).card = nbrBW (c', s') ∧
                                ∀ j : ℕ, j < nbrBW (c', s') →
                                  ∃ (e : Fin outNumIntEdges)
                                    (pv : Fin (outDeg v)) (pv' : Fin (outDeg v')),
                                    pv.1 = extCnt +
                                      (∑ cs' ∈ Finset.univ.filter
                                        (fun cs' : Fin numCols × Fin D_c =>
                                          cs'.1.1 * D_c + cs'.2.1 < c'.1 * D_c + s'.1),
                                        nbrBW cs') + j ∧
                                    (match cellSlot h' s' with
                                      | none => False
                                      | some (_, _, _, _, extCnt', nbrBW') =>
                                        nbrBW' (col h, s) = nbrBW (c', s') ∧
                                        pv'.1 = extCnt' +
                                          (∑ cs' ∈ Finset.univ.filter
                                            (fun cs' : Fin numCols × Fin D_c =>
                                              cs'.1.1 * D_c + cs'.2.1 <
                                              (col h).1 * D_c + s.1),
                                            nbrBW' cs') + j) ∧
                                    outWire v pv = Sum.inl e ∧
                                    outWire v' pv' = Sum.inl e)) ∧
                        (∀ v₁ p₁ v₂ p₂ e,
                          outWire v₁ p₁ = Sum.inl e → outWire v₂ p₂ = Sum.inl e →
                          (outSlot v₁).1 = (outSlot v₂).1 ∨
                          adj (outSlot v₁).1 (outSlot v₂).1 = true) ∧
                        let frozenSet := Finset.univ.filter (fun v => outFrozen v = true)
                        let activeSet := Finset.univ.filter (fun v => outFrozen v = false)
                        (frozenSet.card =
                          ∑ h : Fin numHost,
                            (Finset.univ.filter fun a : Fin K_anc => ancPres h a = true).card) ∧
                        (∀ v ∈ frozenSet,
                          ∃ (h : Fin numHost) (a : Fin K_anc),
                            outSlot v = (h, ⟨a.1, Nat.lt_of_lt_of_le a.2 (le_trans (Nat.le_add_right _ _) hDc)⟩) ∧
                            ancPres h a = true ∧
                            outDeg v = ancExtCnt h a + ∑ j : Fin M_ch, max (ancChunkW h a j) w_min) ∧
                        (∀ v p b, outWire v p = Sum.inr b → outFrozen v = true) ∧
                        (∀ v₁ p₁ v₂ p₂ e,
                          outWire v₁ p₁ = Sum.inl e → outWire v₂ p₂ = Sum.inl e →
                          (⟨v₁, p₁⟩ : Σ v, Fin (outDeg v)) ≠ ⟨v₂, p₂⟩ →
                          ¬ (outFrozen v₁ = true ∧ outFrozen v₂ = true)) ∧
                        (∀ v ∈ activeSet, outRefs v = []) ∧
                        (∀ v ∈ activeSet,
                          (Finset.univ.filter fun b : Fin outNumBundles =>
                            ∃ p e, outWire v p = Sum.inl e ∧ outBundle e = b).card ≤ 3) ∧
                        (∀ b : Fin outNumBundles,
                          (∃ u v : Fin outNumVerts, u ≠ v ∧
                            ∀ e : Fin outNumIntEdges, outBundle e = b →
                              ∀ w p, outWire w p = Sum.inl e → w = u ∨ w = v) ∧
                          w_min ≤ (Finset.univ.filter fun e => outBundle e = b).card) ∧
                        (∀ v ∈ activeSet,
                          outDeg v ≤ 2 * w_min ∨
                          ∃ (h : Fin numHost) (j : Fin M_ch),
                            hubPres h = true ∧
                            outDeg v ≤ 2 *
                              ((∑ a ∈ Finset.univ.filter (fun a => ancPres h a = true), ancChunkW h a j) +
                               (∑ r ∈ Finset.univ.filter (fun r => seamPres h r = true), seamChunkW h r j) +
                               (∑ q ∈ Finset.univ.filter (fun q => hubRelPres h q = true), hubRelW h q j)) +
                              3 * w_min) ∧
                        ((∑ v ∈ activeSet, outDeg v) ≤
                          (2 * Nat.log 2 K_hub + 3) *
                            ((∑ h : Fin numHost,
                                ∑ a ∈ Finset.univ.filter (fun a => ancPres h a = true),
                                  ∑ j : Fin M_ch, ancChunkW h a j) +
                             (∑ h : Fin numHost,
                                ∑ r ∈ Finset.univ.filter (fun r => seamPres h r = true),
                                  ∑ j : Fin M_ch, seamChunkW h r j) +
                             (∑ h : Fin numHost,
                                ∑ q ∈ Finset.univ.filter (fun q => hubRelPres h q = true),
                                  ∑ j : Fin M_ch, hubRelW h q j)) +
                          (Finset.univ.filter fun h : Fin numHost => hubPres h = true).card *
                            M_ch * 6 * K_hub * w_min +
                          (∑ ρ : Fin nRelays, (relLen ρ - 1)) * M_ch * (2 * w_min)) ∧
                        (∀ (tablesIn : ∀ v : Fin numVerts, (Fin (degIn v) → Bool) → K)
                            (x : Fin nExt → Bool),
                          let 𝒩_out : TensorNet K nExt :=
                            { numVerts := outNumVerts
                              numIntEdges := outNumIntEdges
                              deg := outDeg
                              wire := outWire
                              int_deg_le_two := outInt
                              ext_deg_le_one := outExt
                              table := fun v =>
                                evalSym (outDeg v) ((outRefs v).map degIn) (outAux v)
                                  (fun i =>
                                    let idx : Fin (outRefs v).length :=
                                      ⟨i.1, by simpa using i.2⟩
                                    fun bits =>
                                      tablesIn ((outRefs v)[idx])
                                        (fun p => bits ⟨p.1, by simp [idx]⟩)) }
                          let AncAssign :=
                            ∀ p : (Fin numHost × Fin K_anc) × Fin M_ch,
                              Fin (if ancPres p.1.1 p.1.2 = true then ancChunkW p.1.1 p.1.2 p.2 else 0) → Bool
                          let SeamAssign :=
                            ∀ p : Fin nSeams × Fin M_ch, Fin (seamW p.1 p.2) → Bool
                          let RelAssign :=
                            ∀ p : Fin nRelays × Fin M_ch, Fin (relW p.1 p.2) → Bool
                          let packAncBit : ∀ (h : Fin numHost) (a : Fin K_anc),
                              (Fin (ancExtCnt h a) → Bool) →
                              (∀ j : Fin M_ch, Fin (ancChunkW h a j) → Bool) →
                              ℕ → Bool :=
                            fun h a extB chB p =>
                              if hp : p < ancExtCnt h a then extB ⟨p, hp⟩
                              else
                                @dite _ (∃ j : Fin M_ch,
                                    ancExtCnt h a +
                                      (∑ j' ∈ Finset.univ.filter (fun j' : Fin M_ch => j'.1 < j.1),
                                        max (ancChunkW h a j') w_min) ≤ p ∧
                                    p < ancExtCnt h a +
                                      (∑ j' ∈ Finset.univ.filter (fun j' : Fin M_ch => j'.1 < j.1),
                                        max (ancChunkW h a j') w_min) +
                                      max (ancChunkW h a j) w_min)
                                  (Classical.propDecidable _)
                                  (fun hex =>
                                    let j := Classical.choose hex
                                    let off := p - (ancExtCnt h a +
                                      ∑ j' ∈ Finset.univ.filter (fun j' : Fin M_ch => j'.1 < j.1),
                                        max (ancChunkW h a j') w_min)
                                    if hoff : off < ancChunkW h a j then chB j ⟨off, hoff⟩
                                    else false)
                                  (fun _ => false)
                          let actLeafSet : Fin numHost → Finset (Fin K_hub) := fun h =>
                            Finset.univ.filter fun i : Fin K_hub =>
                              if h1 : i.1 < K_anc then ancPres h ⟨i.1, h1⟩ = true
                              else if h2 : i.1 < K_anc + K_seam then
                                seamPres h ⟨i.1 - K_anc, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) h2⟩ = true
                              else
                                hubRelPres h ⟨i.1 - (K_anc + K_seam),
                                  Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h2) i.2⟩ = true
                          let leafWOf : ∀ (h : Fin numHost) (_j : Fin M_ch),
                              Fin (actLeafSet h).card → ℕ := fun h j idx =>
                            let i : Fin K_hub :=
                              ((actLeafSet h).orderIsoOfFin (rfl : (actLeafSet h).card = (actLeafSet h).card) idx).1
                            if h1 : i.1 < K_anc then ancChunkW h ⟨i.1, h1⟩ j
                            else if h2 : i.1 < K_anc + K_seam then
                              seamChunkW h ⟨i.1 - K_anc, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) h2⟩ j
                            else
                              hubRelW h ⟨i.1 - (K_anc + K_seam),
                                Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h2) i.2⟩ j
                          let leafBitOf : ∀ (h : Fin numHost) (_j : Fin M_ch),
                              AncAssign → SeamAssign → RelAssign →
                              Fin (actLeafSet h).card → ℕ → Bool :=
                            fun h j α_anc α_seam α_rel idx p =>
                              let i : Fin K_hub :=
                                ((actLeafSet h).orderIsoOfFin (rfl : (actLeafSet h).card = (actLeafSet h).card) idx).1
                              if h1 : i.1 < K_anc then
                                if hlt : p < (if ancPres h ⟨i.1, h1⟩ = true then ancChunkW h ⟨i.1, h1⟩ j else 0) then
                                  α_anc ((h, ⟨i.1, h1⟩), j) ⟨p, hlt⟩
                                else false
                              else if h2 : i.1 < K_anc + K_seam then
                                let r : Fin K_seam :=
                                  ⟨i.1 - K_anc, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) h2⟩
                                @dite _ (∃ e : Fin nSeams, (seamEnd e).1 = (h, r) ∨ (seamEnd e).2 = (h, r))
                                  (Classical.propDecidable _)
                                  (fun hex =>
                                    let e := Classical.choose hex
                                    if hlt : p < seamW e j then α_seam (e, j) ⟨p, hlt⟩
                                    else false)
                                  (fun _ => false)
                              else
                                let q : Fin K_rel :=
                                  ⟨i.1 - (K_anc + K_seam), Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h2) i.2⟩
                                @dite _ (∃ ρ : Fin nRelays,
                                    relNode ρ ⟨0, Nat.succ_pos _⟩ = (h, false, q) ∨
                                    relNode ρ ⟨relLen ρ, Nat.lt_succ_self _⟩ = (h, false, q))
                                  (Classical.propDecidable _)
                                  (fun hex =>
                                    let ρ := Classical.choose hex
                                    if hlt : p < relW ρ j then α_rel (ρ, j) ⟨p, hlt⟩
                                    else false)
                                  (fun _ => false)
                          𝒩_out.eval x =
                            ∑ α_anc : AncAssign,
                              ∑ α_seam : SeamAssign,
                                ∑ α_rel : RelAssign,
                                  (∏ h : Fin numHost, ∏ a : Fin K_anc,
                                    if ha : ancPres h a = true then
                                      let refs := (ancRefs h a).filterMap (refMap h)
                                      ancEvalSym
                                        (ancExtCnt h a + ∑ j : Fin M_ch, max (ancChunkW h a j) w_min)
                                        (refs.map degIn)
                                        (ancAux h a)
                                        (fun i =>
                                          let idx : Fin refs.length :=
                                            ⟨i.1, by simpa using i.2⟩
                                          fun bits =>
                                            tablesIn (refs[idx])
                                              (fun p => bits ⟨p.1, by simp [idx]⟩))
                                        (fun p => packAncBit h a (fun q => x (ancExtBit h a q))
                                          (fun j q => α_anc ((h, a), j) ⟨q.1, by simp [ha, q.2]⟩) p.1)
                                    else 1) *
                                  (∏ h : Fin numHost,
                                    if hubPres h = true then
                                      ∏ j : Fin M_ch,
                                        hubEvalSym (hubAux h j) (actLeafSet h).card (leafWOf h j)
                                          (fun idx p => leafBitOf h j α_anc α_seam α_rel idx p.1)
                                    else 1))) := by
  intro K _ D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD K_hub hDc ancEvalSym hubEvalSym
  refine ⟨p9_B_aux D_c M_ch K_hub C_D,
    p9_evalSym K D_c M_ch K_anc K_seam K_rel C_D hDc ancEvalSym hubEvalSym,
    p9_compileCell D_c M_ch K_anc K_seam K_rel C_D hDc, ?_, ?_, ?_⟩
  · have := p9_B_aux_pos D_c M_ch K_hub C_D; omega
  · exact p9_part1_local_invariants D_c M_ch K_anc K_seam K_rel C_D hKanc hDc
  · intro numHost numCols nExt numVerts w_min hnc hwm adj hadj_sym hadj_irref col hcol2
      hubPres ancPres ancExtCnt ancExtBit ancRefs ancAux ancChunkW seamPres seamNbrCol seamNbrIdx
      seamChunkW hubRelPres hubRelNbrCol hubRelNbrIsPass hubRelNbrIdx hubRelW hubAux passPres passEnd
      nSeams seamEnd seamW nRelays relLen relNode relW
      hHubAnc hAncHub hSeamHub hRelHub hExtInj hSeamSpec hSeamInj1 hSeamInj2 hSeamDisj hSeamCov
      hRelPos hRelW hRelEndFalse hRelMidTrue hRelAdj hRelInj hRelEndSpec hRelPassSpec hHubRelCov hPassCov
      refMap degIn
    let E : P9Env D_c M_ch K_anc K_seam K_rel C_D hM hKanc hCD hDc :=
      { numHost, numCols, nExt, w_min, hnc, hwm, adj, hadj_sym, hadj_irref, col, hcol2,
        hubPres, ancPres, ancExtCnt, ancExtBit, ancRefs, ancAux, ancChunkW,
        seamPres, seamNbrCol, seamNbrIdx, seamChunkW,
        hubRelPres, hubRelNbrCol, hubRelNbrIsPass, hubRelNbrIdx, hubRelW, hubAux,
        passPres, passEnd, nSeams, seamEnd, seamW, nRelays, relLen, relNode, relW,
        hHubAnc, hAncHub, hSeamHub, hRelHub, hExtInj,
        hSeamSpec, hSeamInj1, hSeamInj2, hSeamDisj, hSeamCov,
        hRelPos, hRelW, hRelEndFalse, hRelMidTrue, hRelAdj, hRelInj,
        hRelEndSpec, hRelPassSpec, hHubRelCov, hPassCov }
    let N := E.buildNet
    have h4 := E.part4_bounds N numVerts refMap
    refine ⟨N.outNumVerts, N.outNumIntEdges, N.outNumBundles, N.outDeg, N.outWire,
      N.outInt, N.outExt, N.outSlot, N.outFrozen, N.outBundle,
      (fun v => match E.cellSlot (N.outSlot v).1 (N.outSlot v).2 with
        | none => [] | some z => z.2.2.1.filterMap (refMap (N.outSlot v).1)),
      (fun v => match E.cellSlot (N.outSlot v).1 (N.outSlot v).2 with
        | none => [] | some z => z.2.2.2.1),
      N.hSlotInj, ?_, N.hAdjEdge, h4.2.1, h4.2.2.1, h4.2.2.2.1, h4.2.2.2.2.1,
      h4.2.2.2.2.2.1, h4.2.2.2.2.2.2.1, h4.2.2.2.2.2.2.2.1, h4.2.2.2.2.2.2.2.2.1,
      h4.2.2.2.2.2.2.2.2.2,
      fun tablesIn x => E.part5_eval_contract K ancEvalSym hubEvalSym N numVerts refMap degIn tablesIn x⟩
    intro h s
    have h1 := h4.1 h s
    split
    · rename_i hnone
      have hnone' : E.cellSlot h s = none := hnone
      rw [hnone'] at h1; exact h1
    · rename_i isFrz dOut refIdxs auxB extCnt nbrBW hsome
      have hsome' : E.cellSlot h s = some (isFrz, dOut, refIdxs, auxB, extCnt, nbrBW) := hsome
      rw [hsome'] at h1; dsimp only at h1 ⊢
      rcases h1 with ⟨v, h1, h2, h3, h4r, h5, h6, h7, h8, h9, h10⟩
      refine ⟨v, h1, h2, h3, h4r, h5, h6, h7, h8, h9, fun c' s' h' v' ha hc hs' hne => ?_⟩
      rcases h10 c' s' h' v' ha hc hs' hne with ⟨hcard, hj⟩
      refine ⟨hcard, fun j hlt => ?_⟩
      rcases hj j hlt with ⟨e, pv, pv', hpv, hmatch, hw1, hw2⟩
      refine ⟨e, pv, pv', hpv, ?_, hw1, hw2⟩
      split
      · rename_i hn'; have hn'' : E.cellSlot h' s' = none := hn'
        rw [hn''] at hmatch; exact hmatch
      · rename_i a1 a2 a3 a4 ec' nb' hs'
        have hs'' : E.cellSlot h' s' = some (a1, a2, a3, a4, ec', nb') := hs'
        rw [hs''] at hmatch; exact hmatch

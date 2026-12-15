-- Prove2me | solution 1 for RTStringIndex.Main.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T00:35:12.103903+00:00
-- url     : https://prove2.me/submissions/933c3302-659d-480a-a95f-b8285e7cde0b

import Mathlib
import Definitions.hex_9e.hex_c7.Def_RTStringIndex_Main_PST
import Definitions.hex_91.hex_35.Def_RTStringIndex_Main_Machine

set_option autoImplicit false

open DynConnWC RTStringIndex.Main

def l1Prog : Program :=
  [Instr.read 0, Instr.read 1, Instr.read 2, Instr.load 3 1, Instr.one 4, Instr.add 5 1 4,
   Instr.load 6 5, Instr.add 7 0 3, Instr.add 7 7 6, Instr.add 7 7 2, Instr.sub 7 7 4,
   Instr.load 8 7, Instr.write 8, Instr.halt]

theorem l1_run (W : ℕ) (mem : ℕ → BitVec W) (base rec k : ℕ) (ω : ℕ → Fin (2 ^ W))
    (hb : 20 ≤ base) (hr : 20 ≤ rec) (hbW : base < 2 ^ W) (hrW : rec + 2 < 2 ^ W) (hkW : k < 2 ^ W)
    (ih f1 : ℕ) (hih : mem rec = BitVec.ofNat W ih) (hf1 : mem (rec + 1) = BitVec.ofNat W f1)
    (hk1 : 1 ≤ k) (hsum : base + ih + f1 + k < 2 ^ W) :
    (confFrom W l1Prog mem [base, rec, k] ω 13).pc = 13 ∧
    (confFrom W l1Prog mem [base, rec, k] ω 13).output =
      [(mem (base + ih + f1 + (k - 1))).toNat] := by
  have h2 : (2:ℕ) ≤ 2 ^ W := by omega
  have e1 : rec % 2 ^ W = rec := Nat.mod_eq_of_lt (by omega)
  have e2 : (rec + 1) % 2 ^ W = rec + 1 := Nat.mod_eq_of_lt (by omega)
  have e3 : base % 2 ^ W = base := Nat.mod_eq_of_lt (by omega)
  have e4 : k % 2 ^ W = k := Nat.mod_eq_of_lt (by omega)
  have e5 : 1 % 2 ^ W = 1 := Nat.mod_eq_of_lt (by omega)
  have r0 : rec ≠ 0 := by omega
  have r1 : rec ≠ 1 := by omega
  have r2 : rec ≠ 2 := by omega
  have s0 : rec + 1 ≠ 0 := by omega
  have s1 : rec + 1 ≠ 1 := by omega
  have s2 : rec + 1 ≠ 2 := by omega
  have s3 : rec + 1 ≠ 3 := by omega
  have s4 : rec + 1 ≠ 4 := by omega
  have s5 : rec + 1 ≠ 5 := by omega
  simp [confFrom, Function.iterate_succ_apply', step, l1Prog, Config.assign, Function.update,
    e1, e2, e3, e4, e5, r0, r1, r2, s0, s1, s2, s3, s4, s5, hih, hf1]
  have e6 : (2 ^ W - 1 + (base + ih + f1 + k)) % 2 ^ W = base + ih + f1 + (k - 1) := by
    rw [show 2 ^ W - 1 + (base + ih + f1 + k) = (base + ih + f1 + (k - 1)) + 2 ^ W by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [e6]
  have : ∀ m, m < 20 → base + ih + f1 + (k - 1) ≠ m := by intro m hm; omega
  simp [this 7 (by norm_num), this 6 (by norm_num), this 5 (by norm_num), this 4 (by norm_num),
    this 3 (by norm_num), this 2 (by norm_num), this 1 (by norm_num)]
  rw [if_neg (by omega)]

theorem l1_chr_cons (a : ℕ) (L : List ℕ) :
    (a :: L).map (fun a => (a : Chr)) = (a : Chr) :: L.map (fun a => (a : Chr)) := by
  simp

theorem l1_term_drop (T : List ℕ) (ih : ℕ) (h : ih ≤ T.length) :
    term (T.drop ih) = (term T).drop ih := by
  simp only [term]
  rw [List.drop_append_of_le_length (by simpa using h)]
  congr 1
  generalize ih = m at *
  clear h
  induction T generalizing m with
  | nil => simp
  | cons a L ih' =>
    cases m with
    | zero => simp
    | succ m =>
      simp only [List.drop_succ_cons]
      rw [l1_chr_cons]
      simp only [List.drop_succ_cons]
      exact ih' m

theorem l1_term_mem (T : List ℕ) (x : Chr) (hx : x ∈ term T) : x = ⊤ ∨ ∃ a ∈ T, x = (a : Chr) := by
  simp [term] at hx
  rcases hx with ⟨a, ha, rfl⟩ | rfl
  · exact Or.inr ⟨a, ha, rfl⟩
  · exact Or.inl rfl

theorem solution :
    ∃ (Q : Program) (C : ℕ),
      ∀ (T : List ℕ) (τ : ℝ) (Big : Set (List Chr)) (D : Finset CPath) (lev : CPath → ℕ),
        Admissible (sufSet T) τ Big D lev →
        ∀ h ∈ D, ∀ ih : ℕ, ih ≤ T.length → h.2 <+: term (T.drop ih) →
        ∀ k : ℕ, 1 ≤ k → k ≤ (pathLabel h).length →
        ∀ (W : ℕ) (mem : ℕ → BitVec W) (base rec : ℕ),
          C ≤ base → C ≤ rec → base + T.length + 1 < 2 ^ W → rec + 2 < 2 ^ W →
          (∀ a ∈ T, a + 1 < 2 ^ W) →
          (∀ (j : ℕ) (hj : j < (term T).length),
            mem (base + j) = BitVec.ofNat W (symCode ((term T)[j]'hj))) →
          mem rec = BitVec.ofNat W ih →
          mem (rec + 1) = BitVec.ofNat W (topDepth h) →
          ∀ ω : ℕ → Fin (2 ^ W), ∃ t ≤ C,
            Halted Q (confFrom W Q mem [base, rec, k] ω t) ∧
            ∃ hk : k - 1 < (pathLabel h).length,
              (confFrom W Q mem [base, rec, k] ω t).output =
                [symCode ((pathLabel h)[k - 1]'hk)] := by
  refine ⟨l1Prog, 20, ?_⟩
  intro T τ Big D lev _ h _ ih hih hpre k hk1 hkl W mem base rec hb hr hbW hrW haW hmem hmih hmf ω
  have hplen : (pathLabel h).length = h.2.length - topDepth h := by
    simp [pathLabel]
  have hpl := hpre.length_le
  have htl : (term (T.drop ih)).length = T.length - ih + 1 := by simp [term]
  have htT : (term T).length = T.length + 1 := by simp [term]
  have hj : ih + (topDepth h + (k - 1)) < (term T).length := by omega
  obtain ⟨hpc, hout⟩ := l1_run W mem base rec k ω hb hr (by omega) hrW (by omega) ih (topDepth h)
    hmih hmf hk1 (by omega)
  refine ⟨13, by norm_num, ?_, by omega, ?_⟩
  · right; rw [hpc]; rfl
  · rw [hout]
    have e : base + ih + topDepth h + (k - 1) = base + (ih + (topDepth h + (k - 1))) := by ring
    rw [e, hmem _ hj]
    congr 1
    have hsym : (pathLabel h)[k - 1]'(by omega) = (term T)[ih + (topDepth h + (k - 1))]'hj := by
      have h1 : (pathLabel h)[k - 1]'(by omega) = h.2[topDepth h + (k - 1)]'(by omega) := by
        simp [pathLabel]
      have h2 : h.2[topDepth h + (k - 1)]'(by omega) =
          (term (T.drop ih))[topDepth h + (k - 1)]'(by omega) := hpre.getElem _
      have h3 : (term (T.drop ih))[topDepth h + (k - 1)]'(by omega) =
          (term T)[ih + (topDepth h + (k - 1))]'hj := by
        simp only [l1_term_drop T ih hih, List.getElem_drop]
      rw [h1, h2, h3]
    rw [hsym]
    have hx := l1_term_mem T _ (List.getElem_mem hj)
    rcases hx with hx | ⟨a, ha, hx⟩
    · rw [hx]; simp [symCode]
    · rw [hx]
      simp only [symCode]
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (haW a ha)

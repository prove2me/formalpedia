-- Prove2me | solution 1 for RecoveryStorage3SUM.Variant.prep_ram
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:48:14.58555+00:00
-- url     : https://prove2.me/submissions/1f6590ab-7499-44b1-b590-c759bbf83917

import Mathlib
import Definitions.hex_06.hex_02.Def_RecoveryStorage3SUM_PR
import Theorems.hex_b3.hex_89.Thm_RecoveryStorage3SUM_FN_fn_prep
import Theorems.hex_49.hex_5c.Thm_RecoveryStorage3SUM_Variant_support
import Theorems.hex_98.hex_ea.Thm_RecoveryStorage3SUM_PR_mirror_att
import Theorems.hex_ce.hex_81.Thm_RecoveryStorage3SUM_PR_width_ok
import Theorems.hex_6d.hex_75.Thm_RecoveryStorage3SUM_PR_out_fits
import Theorems.hex_69.hex_23.Thm_RecoveryStorage3SUM_PR_cost_ok
import Theorems.hex_ce.hex_c5.Thm_RecoveryStorage3SUM_PR_ph_parse
import Theorems.hex_35.hex_20.Thm_RecoveryStorage3SUM_PR_ph_brute
import Theorems.hex_42.hex_cf.Thm_RecoveryStorage3SUM_PR_ph_params
import Theorems.hex_38.hex_97.Thm_RecoveryStorage3SUM_PR_ph_sampleR
import Theorems.hex_01.hex_3e.Thm_RecoveryStorage3SUM_PR_ph_mk
import Theorems.hex_68.hex_e7.Thm_RecoveryStorage3SUM_PR_ph_sieve
import Theorems.hex_fe.hex_f5.Thm_RecoveryStorage3SUM_PR_ph_att
import Theorems.hex_4c.hex_fa.Thm_RecoveryStorage3SUM_PR_ph_fail
import Theorems.hex_70.hex_f6.Thm_RecoveryStorage3SUM_PR_ph_head
import Theorems.hex_45.hex_2b.Thm_RecoveryStorage3SUM_PR_ph_fn
import Theorems.hex_89.hex_36.Thm_RecoveryStorage3SUM_PR_ph_finish

set_option autoImplicit false

namespace RS3_G10

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RecoveryStorage3SUM.FN
  RecoveryStorage3SUM.Sampler RS3_RR RecoveryStorage3SUM.PR
open RecoveryStorage3SUM.Variant (lg theta fySteps sampleR labelOf vecS primesIn primeS
  attemptS retry seqOpt blocksS fnOrder gMap fnPr prepSampler Stored WFStored)


theorem prep_run_eq (X : PCtx) (h : X.cfg.n0 < X.n) :
    ((prepSampler X.cfg X.as X.bs).run X.ω 0).1 =
      match X.att.1 with
      | none => .fail
      | some runsL => .ok X.Rl (X.runsOf runsL) (X.blk runsL).1 := by
  have key : (seqOpt X.J (retry (attemptS X.as X.Rp X.K X.L (X.cfg.L_pos X.n))
      (LoadCheckP X.bs.toFinset X.Rl.toFinset (theta X.n)) (X.cfg.NA X.n))).run X.ω X.c1 =
      (X.att.1.map (fun f j => convA X.as (X.cfg.L_pos X.n) (f j)), X.att.2) := mirror_att _ _ _ _ _ _ _ _ _ _
  unfold prepSampler
  rw [if_neg (Nat.not_le.mpr h), Sampler.run_bind, Sampler.run_bind]
  erw [key]
  cases hO : X.att.1 with
  | none => rfl
  | some r =>
    simp only [Option.map_some]
    rw [Sampler.run_map]
    rfl

theorem guest_exists (D : ℕ) (hD : 1 ≤ D) : Nonempty (Guest D) := by
  obtain ⟨b₀, hb⟩ := fn_prep D hD
  obtain ⟨e, C, P, hC, h⟩ := hb (b₀ + D + 10) (by omega)
  exact ⟨⟨b₀ + D + 10, e, C, P, hC, by omega, fun N T f h1 h2 h3 h4 ω => h N T f h1 h2 h3 h4 ω⟩⟩

noncomputable def guestOf (D : ℕ) (hD : 1 ≤ D) : Guest D := Classical.choice (guest_exists D hD)

/-- The host program, assembled from the chosen phase codes. -/
noncomputable def prog (S : PSt) : HS :=
  .seq (ph_parse S).choose (.ite vBR (ph_brute S).choose
    (.seq (ph_params S).choose (.seq (ph_sampleR S).choose (.seq (ph_mk S).choose
      (.seq (ph_sieve S).choose (.seq (ph_att S).choose (.ite vFAIL (ph_fail S).choose
        (.seq (ph_head S).choose (.seq (ph_fn S).choose (ph_finish S).choose)))))))))

theorem prog_evalFree (S : PSt) : (prog S).EvalFree :=
  ⟨(ph_parse S).choose_spec.1, (ph_brute S).choose_spec.1, (ph_params S).choose_spec.1,
    (ph_sampleR S).choose_spec.1, (ph_mk S).choose_spec.1, (ph_sieve S).choose_spec.1,
    (ph_att S).choose_spec.1, (ph_fail S).choose_spec.1, (ph_head S).choose_spec.1,
    (ph_fn S).choose_spec.1, (ph_finish S).choose_spec.1⟩

theorem EL_append {w : ℕ} (A : St w) (p : ℕ) (l1 l2 : List ℤ) :
    EL A p (l1 ++ l2) ↔ EL A p l1 ∧ EL A (p + l1.length) l2 := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have := h i (by simp; omega)
      rwa [List.getD_append _ _ _ _ hi] at this
    · have := h (l1.length + i) (by simp; omega)
      rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left] at this
      rwa [Nat.add_assoc]
  · rintro ⟨h1, h2⟩ i hi
    by_cases hi1 : i < l1.length
    · rw [List.getD_append _ _ _ _ hi1]; exact h1 i hi1
    · have := h2 (i - l1.length) (by simp at hi; omega)
      rw [List.getD_append_right _ _ _ _ (by omega)]
      rwa [Nat.add_assoc, Nat.add_sub_cancel' (by omega)] at this

/-- Every cost of the form `κᵢ * s` is bounded by `κ * s` once `κᵢ ≤ κ`. -/
theorem Runs.kmono {w : ℕ} {E : Env} {s : HS} {A : St w} {c ki k sh : ℕ} {P : St w → ℕ → Prop}
    (h : Runs E s A c (ki * sh) P) (hk : ki ≤ k) : Runs E s A c (k * sh) P :=
  h.mono (Nat.mul_le_mul_right _ hk) (fun _ _ h => h)

/-- **Main assembly**: the program runs within `softSteps - 1` and ends in `OutOK`. -/
theorem prog_runs (cfg : VCfg) (hc : 0 < cfg.c) (hac : 2 * cfg.a ≤ cfg.c) (hD : 1 ≤ cfg.D)
    (H kp : ℕ) :
    ∃ b₀ : ℕ, ∀ b, b₀ ≤ b → ∃ (e : ℕ) (C : ℝ), 0 < C ∧
      ∀ (as bs : List ℤ), LegalInput H kp as.length as bs → ∀ ω : Coins,
        Runs (envOf ω) (prog ⟨cfg, guestOf cfg.D hD, b⟩)
          (St.init (loadWords (wordWidth b as.length) (prepInput as bs))) 0
          (softSteps C 2 e as.length - 1)
          (fun A _ => OutOK A (RecoveryStorage3SUM.Variant.storedWords cfg as bs
            ((prepSampler cfg as bs).run ω 0).1)) := by
  obtain ⟨b₁, hb₁⟩ := width_ok cfg H kp (guestOf cfg.D hD)
  obtain ⟨b₂, hb₂⟩ := out_fits cfg hc hac hD H kp
  refine ⟨max b₁ b₂, fun b hb => ?_⟩
  set S : PSt := ⟨cfg, guestOf cfg.D hD, b⟩ with hS
  obtain ⟨-, k0, h0⟩ := (ph_parse S).choose_spec
  obtain ⟨-, k1, h1⟩ := (ph_brute S).choose_spec
  obtain ⟨-, k2, h2⟩ := (ph_params S).choose_spec
  obtain ⟨-, k3, h3⟩ := (ph_sampleR S).choose_spec
  obtain ⟨-, k4, h4⟩ := (ph_mk S).choose_spec
  obtain ⟨-, k5, h5⟩ := (ph_sieve S).choose_spec
  obtain ⟨-, k6, h6⟩ := (ph_att S).choose_spec
  obtain ⟨-, k7, h7⟩ := (ph_fail S).choose_spec
  obtain ⟨-, k8, h8⟩ := (ph_head S).choose_spec
  obtain ⟨-, k9, h9⟩ := (ph_fn S).choose_spec
  obtain ⟨-, k10, h10⟩ := (ph_finish S).choose_spec
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = k0 + k1 + k2 + k3 + k4 + k5 + k6 + k7 + k8 + k9 + k10 := ⟨_, rfl⟩
  obtain ⟨e, C, hC, hcost⟩ := cost_ok cfg hc hac hD H kp (guestOf cfg.D hD) b κ
  refine ⟨e, C, hC, fun as bs hL ω => ?_⟩
  set X : PCtx := ⟨S, H, kp, as, bs, ω⟩ with hXdef
  have hX : X.Good := ⟨hL, hb₁ b (le_trans (le_max_left _ _) hb) _, hc, hac, hD⟩
  have hWF := RecoveryStorage3SUM.Variant.support cfg hc hac as bs hL.as_nodup ω
  have hfit := hb₂ b (le_trans (le_max_right _ _) hb) as bs hL _ hWF
  have hpass : X.cfg.n0 < X.n → ∀ runsL, X.att.1 = some runsL → ∀ j,
      X.runsOf runsL j ∈ passingAttemptsP X.as.toFinset X.bs.toFinset X.Rl.toFinset X.Rp
        (theta X.n) X.K X.L := by
    intro hn runsL hr j
    have := hWF
    rw [prep_run_eq X hn, hr] at this
    exact this.2.2.2.2.1 j
  have hk : κ * X.shapeAll + 101 ≤ softSteps C 2 e as.length := hcost X rfl hX hpass
  have hP0 := h0 X rfl hX
  show Runs X.E (prog S) _ 0 _ _
  unfold prog
  have kk : ∀ {ki : ℕ}, ki ≤ κ → ∀ {s : HS} {A : St X.w} {c sh : ℕ} {P : St X.w → ℕ → Prop},
      Runs X.E s A c (ki * sh) P → Runs X.E s A c (κ * sh) P := fun hki _ _ _ _ _ h => Runs.kmono h hki
  have kk1 : ∀ {ki : ℕ}, ki ≤ κ → ∀ {s : HS} {A : St X.w} {c : ℕ} {P : St X.w → ℕ → Prop},
      Runs X.E s A c ki P → Runs X.E s A c κ P := fun hki _ _ _ _ h => Runs.mono h hki (fun _ _ h => h)
  by_cases hbr : X.n ≤ X.cfg.n0
  · -- brute mode
    have hsh : X.shapeAll = X.sh0 + X.sh0 := by simp [PCtx.shapeAll, hbr]
    have hout : ((prepSampler cfg as bs).run ω 0).1 = .brute := by
      unfold prepSampler; rw [if_pos hbr]; rfl
    refine Runs.mono (k := κ * X.sh0 + (κ * X.sh0 + 1))
      (P := fun A' c' => OutOK A' ([0, (X.n : ℤ)] ++ X.as ++ X.bs) ∧ c' = 0)
      (Runs.seq (kk (by omega) (h0 X rfl hX)) (fun A c hA => by
        obtain ⟨hin, hext, rfl⟩ := hA
        have hflag : (A.v vBR).toInt < 0 := by
          rw [hin.2.2.2.2, if_pos hbr]; norm_num
        exact Runs.iteT' hflag (kk (by omega) (h1 X rfl hX hbr (by rw [hout] at hfit; exact hfit) A 0 hin hext)))) ?_
      (fun A c hA => ?_)
    · rw [hsh, Nat.mul_add] at hk; omega
    · rw [hout]; exact hA.1
  · have hn : X.cfg.n0 < X.n := by omega
    have hflag : ∀ A : St X.w, X.S_in A → ¬ (A.v vBR).toInt < 0 := by
      intro A hin; rw [hin.2.2.2.2, if_neg hbr]; norm_num
    -- the common prefix: parse, params, sampleR, mk, sieve, attempts
    have hpre : ∀ {k : ℕ} {s : HS} {P : St X.w → ℕ → Prop},
        (∀ A, X.S_att A → X.ExtInit A → Runs X.E s A X.c2 k P) →
        Runs X.E (.seq (ph_parse S).choose (.ite vBR (ph_brute S).choose
          (.seq (ph_params S).choose (.seq (ph_sampleR S).choose (.seq (ph_mk S).choose
            (.seq (ph_sieve S).choose (.seq (ph_att S).choose s)))))))
          (St.init (loadWords X.w (prepInput X.as X.bs))) 0
          (κ * X.sh0 + ((κ * X.shPar + (κ * X.sh0 + (κ * X.shMK + (κ * X.shSv +
            (κ * X.shAtt + k))))) + 5)) P := by
      intro k s P hs
      refine Runs.seq (kk (by omega) (h0 X rfl hX)) (fun A c hA => ?_)
      obtain ⟨hin, hext, rfl⟩ := hA
      refine Runs.iteF' (hflag A hin) ?_
      refine Runs.seq (kk (by omega) (h2 X rfl hX hn A 0 hin hext)) (fun A c hA => ?_)
      obtain ⟨hA, hext, rfl⟩ := hA
      refine Runs.seq (kk (by omega) (h3 X rfl hX hn A hA hext)) (fun A c hA => ?_)
      obtain ⟨hA, hext, rfl⟩ := hA
      refine Runs.seq (kk (by omega) (h4 X rfl hX hn A _ hA hext)) (fun A c hA => ?_)
      obtain ⟨hA, hext, rfl⟩ := hA
      refine Runs.seq (kk (by omega) (h5 X rfl hX hn A _ hA hext)) (fun A c hA => ?_)
      obtain ⟨hA, hext, rfl⟩ := hA
      refine Runs.seq (kk (by omega) (h6 X rfl hX hn A hA hext)) (fun A c hA => ?_)
      obtain ⟨hA, hext, rfl⟩ := hA
      exact hs A hA hext
    cases hO : X.att.1 with
    | none =>
      have hsh : X.shapeAll = X.sh0 + X.shPar + X.sh0 + X.shMK + X.shSv + X.shAtt + 1 := by
        simp only [PCtx.shapeAll, if_neg hbr, hO]
      have hout : ((prepSampler cfg as bs).run ω 0).1 = .fail := by
        have := prep_run_eq X hn; rw [hO] at this; exact this
      have hrun := hpre (k := κ + 1) (s := .ite vFAIL (ph_fail S).choose
          (.seq (ph_head S).choose (.seq (ph_fn S).choose (ph_finish S).choose)))
        (P := fun A' _ => OutOK A' [1]) (fun A hA hext => by
          have hf : (A.v vFAIL).toInt < 0 := by
            rw [hA.2.1, hO]; norm_num
          exact Runs.iteT' hf ((kk1 (by omega) (h7 X rfl hX (by rw [hout] at hfit; exact hfit) A _ hA.1.1.1.1.1.2.1)).mono le_rfl
            (fun A' c' h => h.1)))
      refine hrun.mono ?_ (fun A c hA => ?_)
      · rw [hsh] at hk; simp only [Nat.mul_add, Nat.mul_one] at hk; omega
      · rw [hout]; exact hA
    | some r =>
      have hsh : X.shapeAll = X.sh0 + X.shPar + X.sh0 + X.shMK + X.shSv + X.shAtt +
          (X.sh0 + X.shFN r + 1) := by
        simp only [PCtx.shapeAll, if_neg hbr, hO]
      have hout : ((prepSampler cfg as bs).run ω 0).1 = .ok X.Rl (X.runsOf r) (X.blk r).1 := by
        have := prep_run_eq X hn; rw [hO] at this; exact this
      have hW : RecoveryStorage3SUM.Variant.storedWords cfg as bs
          ((prepSampler cfg as bs).run ω 0).1 = X.headW ++ X.runsW r := by
        rw [hout]; rfl
      have hfit' : ((X.headW ++ X.runsW r).length + 2) * X.w < 2 ^ (X.w - 2) := by
        rw [← hW]; exact hfit
      have hrun := hpre (k := (κ * X.sh0 + (κ * X.shFN r + κ)) + 5)
        (s := .ite vFAIL (ph_fail S).choose
          (.seq (ph_head S).choose (.seq (ph_fn S).choose (ph_finish S).choose)))
        (P := fun A' _ => OutOK A' (X.headW ++ X.runsW r)) (fun A hA hext => by
          have hf : ¬ (A.v vFAIL).toInt < 0 := by
            rw [hA.2.1, hO]; norm_num
          refine Runs.iteF' hf ?_
          refine Runs.seq (kk (by omega) (h8 X rfl hX hn A _ hA hext)) (fun A c hA => ?_)
          obtain ⟨hA, hel, hwp, hez, rfl⟩ := hA
          refine Runs.seq (kk (by omega) (h9 X rfl hX hn r hO A hA hel hwp hez hfit'))
            (fun A c hA => ?_)
          obtain ⟨hwh, hel, hwp, rfl⟩ := hA
          exact (kk1 (by omega) (h10 X rfl hX _ A _ hwh hwp hel hfit')).mono le_rfl
            (fun A' c' h => h.1))
      refine hrun.mono ?_ (fun A c hA => ?_)
      · rw [hsh] at hk; simp only [Nat.mul_add, Nat.mul_one] at hk; omega
      · rw [hW]; exact hA

/-- **`prep_ram`** from the phase specs. -/
theorem prep_ram_sol (cfg : VCfg) (hc : 0 < cfg.c) (hac : 2 * cfg.a ≤ cfg.c) (hD : 1 ≤ cfg.D)
    (H κ : ℕ) :
    ∃ b₀ : ℕ, ∀ b, b₀ ≤ b → ∃ (e : ℕ) (C : ℝ) (P : List Instr), 0 < C ∧
      ∀ (n : ℕ) (as bs : List ℤ), LegalInput H κ n as bs → ∀ ω : Coins, ∃ mP,
        exec P ω (softSteps C 2 e n) 0 0 (loadWords (wordWidth b n) (prepInput as bs)) = some mP ∧
          StoredAs (RecoveryStorage3SUM.Variant.storedWords cfg as bs
            ((prepSampler cfg as bs).run ω 0).1) mP := by
  obtain ⟨b₀, hb⟩ := prog_runs cfg hc hac hD H κ
  refine ⟨max b₀ 1, fun b hb' => ?_⟩
  obtain ⟨e, C, hC, hR⟩ := hb b (le_trans (le_max_left _ _) hb')
  refine ⟨e, C, (prog ⟨cfg, guestOf cfg.D hD, b⟩).prog.map unbase, hC, ?_⟩
  intro n as bs hL ω
  obtain rfl := hL.as_length
  have hw : 0 < wordWidth b as.length := by
    unfold wordWidth; have : 1 ≤ b := le_trans (le_max_right _ _) hb'; positivity
  have hpos : 1 ≤ softSteps C 2 e as.length := by
    unfold softSteps softBound
    apply Nat.one_le_iff_ne_zero.mpr
    intro h0
    rw [Nat.ceil_eq_zero] at h0
    have h2 : (0 : ℝ) < Real.log ((as.length : ℝ) + 2) := Real.log_pos (by
      have := (as.length : ℕ).cast_nonneg (α := ℝ); linarith)
    have : 0 < C * ((as.length : ℝ) + 2) ^ (2 : ℝ) * Real.log ((as.length : ℝ) + 2) ^ e := by
      positivity
    linarith
  obtain ⟨m', A', c', hP, hRep, hex⟩ := (hR as bs hL ω).run_exec (E := envOf ω) hw
    (prog_evalFree _) _ (Rep.loadWords _ _)
  refine ⟨m', by rwa [Nat.sub_add_cancel hpos] at hex, ?_⟩
  obtain ⟨h0, hel⟩ := hP
  refine ⟨by rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, hRep.2.2 0]; exact h0, fun a ha => ?_⟩
  have := hel a ha
  rw [show ((a : ℤ) + 1) = ((1 + a : ℕ) : ℤ) by push_cast; ring, hRep.2.2 (1 + a)]
  exact this


end RS3_G10

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RecoveryStorage3SUM.FN
  RecoveryStorage3SUM.Sampler RecoveryStorage3SUM.Variant in
theorem solution (cfg : Cfg) (hc : 0 < cfg.c) (hac : 2 * cfg.a ≤ cfg.c) (hD : 1 ≤ cfg.D)
    (H κ : ℕ) :
    ∃ b₀ : ℕ, ∀ b, b₀ ≤ b → ∃ (e : ℕ) (C : ℝ) (P : List Instr), 0 < C ∧
      ∀ (n : ℕ) (as bs : List ℤ), LegalInput H κ n as bs → ∀ ω : Coins, ∃ mP,
        exec P ω (softSteps C 2 e n) 0 0 (loadWords (wordWidth b n) (prepInput as bs)) = some mP ∧
          StoredAs (RecoveryStorage3SUM.Variant.storedWords cfg as bs
            ((prepSampler cfg as bs).run ω 0).1) mP :=
  RS3_G10.prep_ram_sol cfg hc hac hD H κ

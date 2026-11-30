-- Prove2me | solution 1 for CountingLLL.DetCount.theorem_1_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:21:28.470964+00:00
-- url     : https://prove2.me/submissions/13ec9adb-dbf9-48a3-adc3-70acc89d3381

import Definitions.hex_79.hex_0d.Def_CountingLLL_DetCount_CL_Enum
import Definitions.hex_fe.hex_df.Def_CountingLLL_DetCount_CL_LeafB
import Definitions.hex_4c.hex_b7.Def_CountingLLL_DetCount_CL_MainA
import Definitions.hex_cc.hex_32.Def_CountingLLL_DetCount_CL_CompF
import Definitions.hex_4f.hex_12.Def_CountingLLL_DetCount_CL_Core
import Theorems.hex_89.hex_cc.Thm_CountingLLL_DetCount_dyadic_truncation_accuracy
section
set_option autoImplicit false
namespace CountingLLL.DetCount.HL
open CountingLLL.DetCount CSP
variable (Φ : CSP)
theorem rh_rhat_zero (E : Finset (Fin Φ.m)) (c₀ : Fin Φ.m) : Φ.rhat 0 E c₀ = 0 := by
  unfold CSP.rhat; rw [CSP.rhatWith]
theorem rh_mem_of_twoTrees {E T : Finset (Fin Φ.m)} {c₀ : Fin Φ.m} (hT : T ∈ Φ.twoTrees E c₀) :
    c₀ ∈ T := by
  unfold CSP.twoTrees at hT
  simp only [Finset.mem_filter] at hT
  exact hT.2.1
theorem rh_rhat_succ (L : ℕ) (E : Finset (Fin Φ.m)) (c₀ : Fin Φ.m) :
    Φ.rhat (L + 1) E c₀ =
      ∑ T ∈ (Φ.twoTrees E c₀).filter (fun T => T.card ≤ L + 1), leafTerm Φ (L + 1) E c₀ T := by
  unfold CSP.rhat; rw [CSP.rhatWith]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hc : 0 < T.card :=
    Finset.card_pos.2 ⟨c₀, rh_mem_of_twoTrees Φ (Finset.mem_filter.1 hT).1⟩
  unfold leafTerm
  simp only [hc, if_true]
  rfl
theorem rh_costR_succ (L : ℕ) (E : Finset (Fin Φ.m)) (c₀ : Fin Φ.m) :
    costR Φ (L + 1) E c₀ = 256 * (Φ.m + 1) +
      ∑ T ∈ (Φ.twoTrees E c₀).filter (fun T => T.card ≤ L + 1), leafCost Φ (L + 1) E c₀ T := by
  rw [costR]
  congr 1
  refine Finset.sum_congr rfl fun T hT => ?_
  have hc : 0 < T.card :=
    Finset.card_pos.2 ⟨c₀, rh_mem_of_twoTrees Φ (Finset.mem_filter.1 hT).1⟩
  unfold leafCost
  simp only [hc, if_true]
theorem rh_costR_le_costMax {L Lt : ℕ} (h : L ≤ Lt) (E : Finset (Fin Φ.m)) (c : Fin Φ.m) :
    costR Φ L E c ≤ costMax Φ Lt := by
  unfold costMax
  refine le_trans ?_ (Finset.le_sup (f := fun L => (Finset.univ : Finset (Finset (Fin Φ.m))).sup
    fun E => (Finset.univ : Finset (Fin Φ.m)).sup fun c => costR Φ L E c)
    (Finset.mem_range.2 (Nat.lt_succ_of_le h)))
  refine le_trans ?_ (Finset.le_sup (f := fun E => (Finset.univ : Finset (Fin Φ.m)).sup
    fun c => costR Φ L E c) (Finset.mem_univ E))
  exact Finset.le_sup (f := fun c => costR Φ L E c) (Finset.mem_univ c)
theorem rh_costMax_le_capBits (Lt : ℕ) : costMax Φ Lt + 2 ≤ capBits Φ Lt := by
  unfold capBits
  nlinarith [Nat.zero_le (Nat.size (idxB Φ Lt)), Nat.zero_le Φ.qmax, Nat.zero_le (Φ.m + Φ.n)]
theorem rh_bl_le {Lt W : ℕ} (hW : capBits Φ Lt ≤ W) {z : ℤ} (h0 : 0 ≤ z)
    (hz : z ≤ (idxB Φ Lt : ℤ)) : bl z ≤ W := by
  unfold bl
  have h1 : z.natAbs ≤ idxB Φ Lt := by omega
  have h2 : Nat.size z.natAbs ≤ Nat.size (idxB Φ Lt) := Nat.size_le_size h1
  have h3 : Nat.size (idxB Φ Lt) ≤ capBits Φ Lt := by unfold capBits; omega
  omega
theorem rh_idx {Lt lev : ℕ} (h : lev ≤ Lt) : (lev + 1) * Φ.m ≤ idxB Φ Lt := by
  unfold idxB
  have h1 : Φ.m ≤ (Φ.m + Φ.n + 4) ^ 4 :=
    le_trans (by omega) (Nat.le_self_pow (by norm_num) (Φ.m + Φ.n + 4))
  exact Nat.mul_le_mul (by omega) h1
theorem rh_lay {s t : St} (h : Lay Φ s) (h1 : t.loc VM = s.loc VM) (h2 : t.loc VN = s.loc VN)
    (h3 : t.loc VZ = s.loc VZ) (h4 : t.loc VO = s.loc VO) (h5 : t.arr AQ = s.arr AQ)
    (h6 : t.arr ASLEN = s.arr ASLEN) (h7 : t.arr ASOFF = s.arr ASOFF) (h8 : t.arr ASV = s.arr ASV)
    (h9 : t.arr AADJ = s.arr AADJ) : Lay Φ t := by
  obtain ⟨⟨hm, hn, hz, ho, hq, hsl, hso, hsol, hsv⟩, hadj⟩ := h
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [h1]; exact hm
  · rw [h2]; exact hn
  · rw [h3]; exact hz
  · rw [h4]; exact ho
  · intro v; rw [h5]; exact hq v
  · intro c; rw [h6]; exact hsl c
  · intro c; rw [h7]; exact hso c
  · intro c; rw [h7]; exact hsol c
  · intro c j hj; rw [h8, h7]; exact hsv c j hj
  · intro c c'; rw [h9]; exact hadj c c'
theorem rh_clear {W Lt : ℕ} (hW : capBits Φ Lt ≤ W) (lev : ℕ) (hlev : lev ≤ Lt) (s2 : St)
    (h17 : s2.loc 17 = ((lev * Φ.m : ℕ) : ℤ)) (h18 : s2.loc 18 = 0) (hVM : s2.loc VM = Φ.m)
    (hZ : s2.loc VZ = 0) (hO : s2.loc VO = 1) :
    ∃ sF, Exec Φ W procsHL
      (.loop 18 VM (.seq (seqs [.add 19 17 18, .astore ATS 19 VZ, .astore ARS 19 VZ]) (inc 18)))
        s2 sF ∧
      (∀ i, i ≠ 18 → i ≠ 19 → sF.loc i = s2.loc i) ∧ sF.raw = s2.raw ∧ sF.depth = s2.depth ∧
      sF.oracle = s2.oracle ∧ sF.ops = s2.ops + 5 * Φ.m + 1 ∧
      (∀ j i, sF.arr j i =
        if (j = ATS ∨ j = ARS) ∧ lev * Φ.m ≤ i ∧ i < lev * Φ.m + Φ.m then 0 else s2.arr j i) := by
  have hidx := rh_idx Φ hlev
  let P : ℕ → St → Prop := fun k t =>
    t.loc 18 = k ∧ (∀ i, i ≠ 18 → i ≠ 19 → t.loc i = s2.loc i) ∧ t.raw = s2.raw ∧
    t.depth = s2.depth ∧ t.oracle = s2.oracle ∧ t.ops = s2.ops + 4 * k ∧
    (∀ j i, t.arr j i =
      if (j = ATS ∨ j = ARS) ∧ lev * Φ.m ≤ i ∧ i < lev * Φ.m + k then 0 else s2.arr j i)
  have hcond : ∀ k t, k ≤ Φ.m → P k t → (t.loc 18 < t.loc VM ↔ k < Φ.m) := by
    intro k t _ hP
    rw [hP.1, hP.2.1 VM (by decide) (by decide), hVM]; exact Nat.cast_lt
  have hbody : ∀ k, k < Φ.m → ∀ t, P k t → ∃ t', Exec Φ W procsHL
      (.seq (seqs [.add 19 17 18, .astore ATS 19 VZ, .astore ARS 19 VZ]) (inc 18)) t t' ∧
      P (k + 1) t' := by
    intro k hk t ⟨h18', hloc, hraw, hdep, hor, hops, harr⟩
    have t17 : t.loc 17 = ((lev * Φ.m : ℕ) : ℤ) := by rw [hloc 17 (by decide) (by decide), h17]
    have tZ : t.loc VZ = 0 := by rw [hloc VZ (by decide) (by decide), hZ]
    have tO : t.loc VO = 1 := by rw [hloc VO (by decide) (by decide), hO]
    have hv : t.loc 17 + t.loc 18 = ((lev * Φ.m + k : ℕ) : ℤ) := by rw [t17, h18']; push_cast; ring
    have b1 := Exec.add (Φ := Φ) (W := W) (procs := procsHL) 19 17 18 t (by decide) (by decide)
      (by decide) (by rw [hv]; exact rh_bl_le Φ hW (by positivity) (by
        have : lev * Φ.m + k ≤ idxB Φ Lt := by have : (lev + 1) * Φ.m = lev * Φ.m + Φ.m := (by ring); clear * - this hidx hk; omega
        exact_mod_cast this))
    set t1 := (t.setLoc 19 (t.loc 17 + t.loc 18)).tick with ht1
    have t1_19 : t1.loc 19 = ((lev * Φ.m + k : ℕ) : ℤ) := by rw [ht1]; simp [hv]
    have b2 := Exec.astore (Φ := Φ) (W := W) (procs := procsHL) ATS 19 VZ t1 (by decide)
      (by decide) (by decide) (by decide) (by rw [t1_19]; positivity)
    set t2 := (t1.setArr ATS (t1.loc 19).toNat (t1.loc VZ)).tick with ht2
    have b3 := Exec.astore (Φ := Φ) (W := W) (procs := procsHL) ARS 19 VZ t2 (by decide)
      (by decide) (by decide) (by decide) (by rw [ht2]; simp only [tick_loc, setArr_loc]; rw [t1_19]; positivity)
    set t3 := (t2.setArr ARS (t2.loc 19).toNat (t2.loc VZ)).tick with ht3
    have t3_18 : t3.loc 18 = k := by
      rw [ht3, ht2, ht1]; simp [h18']
    have t3O : t3.loc VO = 1 := by
      rw [ht3, ht2, ht1]; simp only [tick_loc, setArr_loc, setLoc_loc]
      rw [Function.update_of_ne (by decide)]; exact tO
    have b4 := Exec.add (Φ := Φ) (W := W) (procs := procsHL) 18 18 VO t3 (by decide) (by decide)
      (by decide) (by
        rw [t3_18, t3O]; exact rh_bl_le Φ hW (by positivity) (by
          have : k + 1 ≤ idxB Φ Lt := by have : (lev + 1) * Φ.m = lev * Φ.m + Φ.m := (by ring); clear * - this hidx hk; omega
          exact_mod_cast this))
    refine ⟨_, Exec.seq _ _ _ _ _ (Exec.seq _ _ _ _ _ b1 (Exec.seq _ _ _ _ _ b2 b3)) b4, ?_⟩
    have tZ' : t1.loc VZ = 0 := by rw [ht1]; simp only [tick_loc, setLoc_loc]; rw [Function.update_of_ne (by decide)]; exact tZ
    have t2_19 : t2.loc 19 = ((lev * Φ.m + k : ℕ) : ℤ) := by rw [ht2]; simp only [tick_loc, setArr_loc]; exact t1_19
    have t2Z : t2.loc VZ = 0 := by rw [ht2]; simp only [tick_loc, setArr_loc]; exact tZ'
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [tick_loc, setLoc_loc, Function.update_self]; rw [t3_18, t3O]; push_cast; ring
    · intro i hi1 hi2
      simp only [tick_loc, setLoc_loc, Function.update_of_ne hi1, ht3, ht2, ht1, setArr_loc,
        Function.update_of_ne hi2]
      exact hloc i hi1 hi2
    · simp only [tick_raw, setLoc_raw, ht3, ht2, ht1, setArr_raw]; exact hraw
    · simp only [tick_depth, setLoc_depth, ht3, ht2, ht1, setArr_depth]; exact hdep
    · simp only [tick_oracle, setLoc_oracle, ht3, ht2, ht1, setArr_oracle]; exact hor
    · simp only [tick_ops, setLoc_ops, ht3, ht2, ht1, setArr_ops]; rw [hops]; ring
    · intro j i
      have e3 : t3.arr j i = (if j = ARS ∧ i = lev * Φ.m + k then 0 else
          if j = ATS ∧ i = lev * Φ.m + k then 0 else t.arr j i) := by
        rw [ht3]
        simp only [tick_arr, setArr_arr, t2_19, t2Z, Int.toNat_natCast]
        rw [ht2]
        simp only [tick_arr, setArr_arr, t1_19, tZ', Int.toNat_natCast]
        rw [ht1]
        simp only [tick_arr, setLoc_arr]
        by_cases hj : j = ARS
        · subst hj
          simp only [Function.update_self, Function.update_of_ne (show ARS ≠ ATS by decide)]
          by_cases hi : i = lev * Φ.m + k
          · simp [hi]
          · simp [hi]
        · rw [Function.update_of_ne hj]
          by_cases hj' : j = ATS
          · subst hj'
            simp only [Function.update_self]
            by_cases hi : i = lev * Φ.m + k
            · simp [hi]
            · simp [hi]
          · rw [Function.update_of_ne hj']; simp [hj, hj']
      simp only [tick_arr, setLoc_arr]
      rw [e3, harr j i]
      by_cases hj : j = ATS ∨ j = ARS
      · rcases hj with hj | hj <;> subst hj <;> simp <;> split_ifs <;> omega
      · push Not at hj
        simp [hj.1, hj.2]
  have hP0 : P 0 s2 := by
    refine ⟨by rw [h18]; rfl, fun i _ _ => rfl, rfl, rfl, rfl, by ring, ?_⟩
    intro j i; split_ifs with h
    · omega
    · rfl
  obtain ⟨sF, hPF, eL⟩ := loop_inv (Φ := Φ) (W := W) (procs := procsHL) (a := 18) (b := VM)
    (by decide) (by decide) Φ.m P hcond hbody 0 s2 (Nat.zero_le _) hP0
  obtain ⟨_, hloc, hraw, hdep, hor, hops, harr⟩ := hPF
  refine ⟨_, eL, hloc, hraw, hdep, hor, ?_, harr⟩
  simp only [hops]; omega
theorem rhat_spec_zero (W Lt : ℕ) : RhatSpec Φ W Lt 0 := by
  intro s E c₀ lev hLay hE hc₀ hlev hc hL hLt hW hdep
  have hcap := rh_costMax_le_capBits Φ Lt
  have hW1 : 1 ≤ W := by omega
  have hbl0 : bl 0 ≤ W := by simp [bl]
  have hbl1 : bl 1 ≤ W := by simp [bl]; omega
  set s0 : St := { s with depth := s.depth + 1 }
  have hz := hLay.toLayS.z
  have ho := hLay.toLayS.o
  have hc0 : s0.loc VL < s0.loc VO := by simp only [s0]; rw [hL, ho]; norm_num
  have e1 := Exec.lit (Φ := Φ) (W := W) (procs := procsHL) R0 0 s0 (by decide) hbl0
  have e2 := Exec.lit (Φ := Φ) (W := W) (procs := procsHL) R1 1 ((s0.setLoc R0 0).tick)
    (by decide) hbl1
  have eb := Exec.seq _ _ _ _ _ e1 e2
  have ei : Exec Φ W procsHL rhatHL s0 _ := Exec.iteT VL VO _ _ s0 _ (by decide) (by decide) hc0 eb
  have hdep1 : s.depth + 1 < 2 ^ W := by
    have : 0 < 3 * DP Φ := by unfold DP; omega
    omega
  have ec := Exec.call (Φ := Φ) (W := W) (procs := procsHL) PRHAT rhatHL s _ rfl hdep1 ei
  refine ⟨_, ec, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [retSt, NR, R1, R0]
  · simp [retSt, NR, R1, R0, rh_rhat_zero]
  · simp [retSt, NR, R0, R1]
  · simp only [retSt, NR, R1, R0]; simp
    exact one_le_pow₀ (by norm_num)
  · exact rh_lay Φ hLay (by simp [retSt, VM, NR]) (by simp [retSt, VN, NR])
      (by simp [retSt, VZ, NR]) (by simp [retSt, VO, NR]) rfl rfl rfl rfl rfl
  · intro i _; rfl
  · intro i _; exact ⟨rfl, rfl⟩
  · intro i hi; simp [retSt]; intro h; omega
  · rfl
  · simp only [retSt_ops, St.tick, St.setLoc, s0]; rw [costR]; omega
  · simp only [retSt_oracle, St.tick, St.setLoc, s0]; omega
set_option maxHeartbeats 2000000 in
theorem rhat_spec_succ (W Lt L : ℕ) (hEnum : EnumSpec Φ W Lt (L + 1)) :
    RhatSpec Φ W Lt (L + 1) := by
  intro s E c₀ lev hLay hE hc₀ hlev hc hL hLt hW hdep
  have hcap := rh_costMax_le_capBits Φ Lt
  have hW1 : 1 ≤ W := by omega
  have hbl0 : bl 0 ≤ W := by simp [bl]
  have hbl1 : bl 1 ≤ W := by simp [bl]; omega
  have hm := hLay.toLayS.m
  have hz := hLay.toLayS.z
  have ho := hLay.toLayS.o
  have hidx := rh_idx Φ (Lt := Lt) (lev := lev) (by omega)
  have hc0m := c₀.isLt
  set s0 : St := { s with depth := s.depth + 1 } with hs0
  have hcF : ¬ s0.loc VL < s0.loc VO := by simp only [s0]; rw [hL, ho]; push_cast; omega
  have hv1 : s0.loc VLEV * s0.loc VM = ((lev * Φ.m : ℕ) : ℤ) := by
    simp only [s0]; rw [hlev, hm]; push_cast; ring
  have e1 := Exec.mul (Φ := Φ) (W := W) (procs := procsHL) 17 VLEV VM s0 (by decide) (by decide)
    (by decide) (by rw [hv1]; exact rh_bl_le Φ hW (by positivity) (by
      have : lev * Φ.m ≤ idxB Φ Lt := by have : (lev + 1) * Φ.m = lev * Φ.m + Φ.m := (by ring); clear * - this hidx; omega
      exact_mod_cast this))
  set s1 := (s0.setLoc 17 (s0.loc VLEV * s0.loc VM)).tick with hs1
  have e2 := Exec.lit (Φ := Φ) (W := W) (procs := procsHL) 18 0 s1 (by decide) hbl0
  set s2 := (s1.setLoc 18 0).tick with hs2
  have s2loc : ∀ i, i ≠ 17 → i ≠ 18 → s2.loc i = s.loc i := by
    intro i h1 h2; simp only [hs2, hs1, tick_loc, setLoc_loc, Function.update_of_ne h1,
      Function.update_of_ne h2]; rfl
  have s2_17 : s2.loc 17 = ((lev * Φ.m : ℕ) : ℤ) := by
    simp only [hs2, hs1, tick_loc, setLoc_loc, Function.update_of_ne (show (17:ℕ) ≠ 18 by decide),
      Function.update_self]; exact hv1
  have s2_18 : s2.loc 18 = 0 := by simp [hs2]
  obtain ⟨sF, eL, fl, fraw, fdep, foracle, fops, farr⟩ := rh_clear Φ hW lev (by omega) s2 s2_17
    s2_18 (by rw [s2loc VM (by decide) (by decide), hm]) (by rw [s2loc VZ (by decide) (by decide), hz])
    (by rw [s2loc VO (by decide) (by decide), ho])
  have sFloc : ∀ i, i ≠ 17 → i ≠ 18 → i ≠ 19 → sF.loc i = s.loc i := by
    intro i h1 h2 h3; rw [fl i h2 h3, s2loc i h1 h2]
  have sF17 : sF.loc 17 = ((lev * Φ.m : ℕ) : ℤ) := by rw [fl 17 (by decide) (by decide), s2_17]
  have s2arr : s2.arr = s.arr := rfl
  have hv2 : sF.loc 17 + sF.loc VC0 = ((lev * Φ.m + c₀.val : ℕ) : ℤ) := by
    rw [sF17, sFloc VC0 (by decide) (by decide) (by decide), hc]; push_cast; ring
  have c1 := Exec.add (Φ := Φ) (W := W) (procs := procsHL) 19 17 VC0 sF (by decide) (by decide)
    (by decide) (by rw [hv2]; exact rh_bl_le Φ hW (by positivity) (by
      have : lev * Φ.m + c₀.val ≤ idxB Φ Lt := by have : (lev + 1) * Φ.m = lev * Φ.m + Φ.m := (by ring); clear * - this hidx hc0m; omega
      exact_mod_cast this))
  set u1 := (sF.setLoc 19 (sF.loc 17 + sF.loc VC0)).tick with hu1
  have u1_19 : u1.loc 19 = ((lev * Φ.m + c₀.val : ℕ) : ℤ) := by rw [hu1]; simp [hv2]
  have u1O : u1.loc VO = 1 := by
    rw [hu1]; simp only [tick_loc, setLoc_loc]; rw [Function.update_of_ne (by decide),
      sFloc VO (by decide) (by decide) (by decide), ho]
  have c2 := Exec.astore (Φ := Φ) (W := W) (procs := procsHL) ATS 19 VO u1 (by decide)
    (by decide) (by decide) (by decide) (by rw [u1_19]; positivity)
  set u2 := (u1.setArr ATS (u1.loc 19).toNat (u1.loc VO)).tick with hu2
  have c3 := Exec.lit (Φ := Φ) (W := W) (procs := procsHL) VT 1 u2 (by decide) hbl1
  have c4 := Exec.lit (Φ := Φ) (W := W) (procs := procsHL) R0 0 ((u2.setLoc VT 1).tick)
    (by decide) hbl0
  have c5 := Exec.lit (Φ := Φ) (W := W) (procs := procsHL) R1 1
    ((((u2.setLoc VT 1).tick).setLoc R0 0).tick) (by decide) hbl1
  set u5 := (((((u2.setLoc VT 1).tick).setLoc R0 0).tick).setLoc R1 1).tick with hu5
  have u5loc : ∀ i, i ≠ 17 → i ≠ 18 → i ≠ 19 → i ≠ VT → i ≠ R0 → i ≠ R1 → u5.loc i = s.loc i := by
    intro i h1 h2 h3 h4 h5 h6
    simp only [hu5, hu2, hu1, tick_loc, setLoc_loc, setArr_loc, Function.update_of_ne h3,
      Function.update_of_ne h4, Function.update_of_ne h5, Function.update_of_ne h6]
    exact sFloc i h1 h2 h3
  have u5arr : ∀ j i, u5.arr j i = if j = ATS ∧ i = lev * Φ.m + c₀.val then 1 else sF.arr j i := by
    intro j i
    simp only [hu5, hu2, tick_arr, setLoc_arr, setArr_arr, u1_19, u1O, Int.toNat_natCast]
    by_cases hj : j = ATS
    · subst hj; simp only [Function.update_self]
      by_cases hi : i = lev * Φ.m + c₀.val
      · simp [hi]
      · simp [hi]; rw [hu1]; rfl
    · rw [Function.update_of_ne hj]; simp [hj]; rw [hu1]; rfl
  have u5R0 : u5.loc R0 = 0 := by simp [hu5, R0, R1]
  have u5R1 : u5.loc R1 = 1 := by simp [hu5]
  have hBelow := below_init Φ E c₀ (L + 1)
  have hsumC : ∑ T' ∈ Below Φ E c₀ (L + 1) {c₀} ∅, leafCost Φ (L + 1) E c₀ T' + 256 * (Φ.m + 1) =
      costR Φ (L + 1) E c₀ := by rw [hBelow, rh_costR_succ]; ring
  have hcm := rh_costR_le_costMax Φ (L := L + 1) (Lt := Lt) (by omega) E c₀
  have hDP : (L + 1 + 3) * DP Φ = (L + 1 + 2) * DP Φ + DP Φ := by ring
  have hDP' : DP Φ = Φ.m + Φ.n + 4 := rfl
  have hpre : EnumPre Φ W Lt (L + 1) E {c₀} ∅ c₀ lev 0 u5 := by
    refine ⟨?_, ?_, ?_, ?_, Reach.init, hc₀, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, hW,
      by omega, ?_⟩
    · refine rh_lay Φ hLay (u5loc _ (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)) (u5loc _ (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)) (u5loc _ (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)) (u5loc _ (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)) ?_ ?_ ?_ ?_ ?_ <;>
      · funext i; rw [u5arr, farr]; simp [ATS, ARS, AQ, ASLEN, ASOFF, ASV, AADJ]; rfl
    · intro c; rw [u5arr, farr]; simp [ATS, ARS, AFAM]; exact hE c
    · intro c; rw [u5arr, farr]
      by_cases hcc : c = c₀
      · subst hcc; simp
      · have : c.val ≠ c₀.val := fun h => hcc (Fin.ext h)
        have hcm' := c.isLt
        simp [hcc, this] <;> omega
    · intro c; rw [u5arr, farr]; have hcm' := c.isLt; simp [ATS, ARS] <;> omega
    · rw [u5loc VLEV (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlev]
    · rw [u5loc VC0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hc]
    · rw [u5loc VL (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hL]
    · simp [hu5, VT, R0, R1]
    · rw [u5R1]; norm_num
    · rw [u5R0]; norm_num
    · rw [u5R1]; norm_num
    · simp only [hu5, hu2, hu1, tick_depth, setLoc_depth, setArr_depth, fdep, hs2, hs1, hs0]
      simp only [Finset.card_singleton, Finset.card_empty]
      omega
  obtain ⟨s', ecall, hpos, hval, hb0, hb1, hLay', hpres, hlocs, hdep', hops', hor'⟩ :=
    hEnum E {c₀} ∅ c₀ lev 0 u5 hpre
  have eBody := Exec.seq _ _ _ _ _ e1 (Exec.seq _ _ _ _ _ (Exec.seq _ _ _ _ _ e2 eL)
    (Exec.seq _ _ _ _ _ c1 (Exec.seq _ _ _ _ _ c2 (Exec.seq _ _ _ _ _ c3
      (Exec.seq _ _ _ _ _ c4 (Exec.seq _ _ _ _ _ c5 ecall))))))
  have ei : Exec Φ W procsHL rhatHL s0 s'.tick :=
    Exec.iteF VL VO _ _ s0 _ (by decide) (by decide) hcF eBody
  have hdep1 : s.depth + 1 < 2 ^ W := by
    have : 0 < DP Φ := by unfold DP; omega
    have h2 : 0 < (L + 1 + 3) * DP Φ := Nat.mul_pos (by omega) this
    clear * - h2 hdep; omega
  have ec := Exec.call (Φ := Φ) (W := W) (procs := procsHL) PRHAT rhatHL s _ rfl hdep1 ei
  have hsumle : ∑ T' ∈ Below Φ E c₀ (L + 1) {c₀} ∅, leafCost Φ (L + 1) E c₀ T' ≤
      costR Φ (L + 1) E c₀ := by omega
  refine ⟨_, ec, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [retSt, NR, R1] using hpos
  · have : (retSt s s'.tick).loc R0 = s'.loc R0 := by simp [retSt, NR, R0]
    have h2 : (retSt s s'.tick).loc R1 = s'.loc R1 := by simp [retSt, NR, R1]
    rw [this, h2, hval, u5R0, u5R1, hBelow, rh_rhat_succ]; simp
  · have : (retSt s s'.tick).loc R0 = s'.loc R0 := by simp [retSt, NR, R0]
    rw [this]; refine le_trans hb0 (pow_le_pow_right₀ (by norm_num) (by omega))
  · have h2 : (retSt s s'.tick).loc R1 = s'.loc R1 := by simp [retSt, NR, R1]
    rw [h2]; refine le_trans hb1 (pow_le_pow_right₀ (by norm_num) (by omega))
  · refine rh_lay Φ hLay' ?_ ?_ ?_ ?_ rfl rfl rfl rfl rfl
    · simp only [retSt, NR, VM, tick_loc]; simp; rw [← VM, hm, hLay'.toLayS.m]
    · simp only [retSt, NR, VN, tick_loc]; simp; rw [← VN, hLay.toLayS.n, hLay'.toLayS.n]
    · simp only [retSt, NR, VZ, tick_loc]; simp; rw [← VZ, hz, hLay'.toLayS.z]
    · simp only [retSt, NR, VO, tick_loc]; simp; rw [← VO, ho, hLay'.toLayS.o]
  · intro i hi
    simp only [retSt_arr, tick_arr]
    rw [(hpres i hi).1, u5arr, farr]; simp [ATS, ARS, AFAM]; rfl
  · intro i hi
    have hi' : i < (lev + 1) * Φ.m := by have : (lev + 1) * Φ.m = lev * Φ.m + Φ.m := (by ring); clear * - this hi; omega
    simp only [retSt_arr, tick_arr]
    rw [(hpres i hi').2.1, (hpres i hi').2.2, u5arr, u5arr, farr, farr]
    have h1 : i ≠ lev * Φ.m + c₀.val := by omega
    have h2 : ¬ (lev * Φ.m ≤ i) := by omega
    constructor
    · simp [h1, h2, s2arr]
    · simp [h2, s2arr, ATS, ARS]
  · intro i hi; simp [retSt]; intro h; omega
  · rfl
  · simp only [retSt_ops, tick_ops]
    have : u5.ops = s.ops + 5 * Φ.m + 8 := by
      simp only [hu5, hu2, hu1, tick_ops, setLoc_ops, setArr_ops, fops, hs2, hs1, hs0]; ring
    omega
  · simp only [retSt_oracle, tick_oracle]
    have : u5.oracle = s.oracle := by
      simp only [hu5, hu2, hu1, tick_oracle, setLoc_oracle, setArr_oracle, foracle, hs2, hs1, hs0]
    omega
theorem rhat_spec (hΦ : Φ.Condition11) (W Lt : ℕ) : ∀ L, RhatSpec Φ W Lt L := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    cases L with
    | zero => exact rhat_spec_zero Φ W Lt
    | succ L =>
      exact rhat_spec_succ Φ W Lt L
        (enum_of_leaf Φ W Lt (L + 1) (leaf_of_rhat Φ hΦ W Lt (L + 1) ih))
end CountingLLL.DetCount.HL
end

section
set_option autoImplicit false
namespace CountingLLL.DetCount.HL
open CountingLLL.DetCount CSP
variable (Φ : CSP)
theorem gl_size_mono {a b : ℕ} (h : a ≤ b) : Nat.size a ≤ Nat.size b := Nat.size_le_size h
theorem gl_idxB_mono {a b : ℕ} (h : a ≤ b) : idxB Φ a ≤ idxB Φ b := by
  unfold idxB; exact Nat.mul_le_mul (by omega) le_rfl
theorem gl_size_idxB_le (Lt : ℕ) : Nat.size (idxB Φ Lt) ≤ capBits Φ Lt := by
  unfold capBits; omega
theorem gl_le_topBudget (s₀ : ℕ) : s₀ ≤ topBudget Φ s₀ := by unfold topBudget; omega
theorem gl_bl_le_self (w : ℤ) (h : 0 ≤ w) : bl w ≤ w.toNat := by
  unfold bl
  have : w.natAbs = w.toNat := by omega
  rw [this]
  exact Nat.size_le.2 (Nat.lt_two_pow_self)
theorem gl_q_le (v : Fin Φ.n) : Φ.q v ≤ Φ.qmax :=
  Finset.le_sup (f := Φ.q) (Finset.mem_univ v)
theorem gl_incidence_len (v : Fin Φ.n) : (incidence Φ v).length ≤ Φ.m := by
  unfold incidence
  simp only [Finset.length_sort]
  exact le_trans (Finset.card_le_univ _) (by simp)
theorem gl_scopeList_mem (c : Fin Φ.m) (x : Fin Φ.n) : (x.val : ℤ) ≤ Φ.n := by
  have := x.isLt; omega
theorem gl_cspWords (w : ℤ) (hw : w ∈ cspWords Φ) : 0 ≤ w ∧ w ≤ Φ.n + Φ.m + Φ.qmax := by
  unfold cspWords at hw
  simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_flatten,
    List.mem_finRange, true_and] at hw
  rcases hw with ((((h | h | h) | ⟨v, rfl⟩) | ⟨l, ⟨c, rfl⟩, hl⟩) | ⟨l, ⟨v, rfl⟩, hl⟩)
  · subst h; constructor <;> omega
  · subst h; constructor <;> omega
  · simp at h
  · have := gl_q_le Φ v; constructor <;> omega
  · simp only [List.mem_cons, List.mem_map] at hl
    rcases hl with rfl | ⟨x, _, rfl⟩
    · have : (Φ.scope c).card ≤ Φ.n := le_trans (Finset.card_le_univ _) (by simp)
      constructor <;> omega
    · have := x.isLt; constructor <;> omega
  · simp only [List.mem_cons, List.mem_map] at hl
    rcases hl with rfl | ⟨x, _, rfl⟩
    · have := gl_incidence_len Φ v; constructor <;> omega
    · have := x.isLt; constructor <;> omega
theorem gl_input_bits (s₀ : ℕ) (z : ℤ) (hz : 0 ≤ z) :
    bl (countingInput Φ s₀ z) ≤ capBits Φ (topBudget Φ s₀) := by
  unfold countingInput listMem
  simp only [hz, if_true]
  rw [List.getD_eq_getElem?_getD]
  rcases h : ((s₀ : ℤ) :: cspWords Φ)[z.toNat]? with _ | w
  · simp [bl]
  · simp only [Option.getD_some]
    have hw : w ∈ (s₀ : ℤ) :: cspWords Φ := List.mem_of_getElem? h
    rcases List.mem_cons.1 hw with rfl | hw
    · unfold bl
      have h1 : Nat.size (s₀ : ℤ).natAbs ≤ Nat.size (idxB Φ (topBudget Φ s₀)) := by
        apply Nat.size_le_size
        have := gl_le_topBudget Φ s₀
        have : topBudget Φ s₀ ≤ idxB Φ (topBudget Φ s₀) := by
          unfold idxB; exact le_trans (by omega) (Nat.le_mul_of_pos_right _ (by positivity))
        simp; omega
      exact le_trans h1 (gl_size_idxB_le Φ _)
    · obtain ⟨h0, h1⟩ := gl_cspWords Φ w hw
      refine le_trans (gl_bl_le_self w h0) ?_
      unfold capBits
      have : Φ.n + Φ.m + Φ.qmax ≤ (Φ.m + Φ.n + 1) * (costMax Φ (topBudget Φ s₀) + Φ.qmax + 2) := by
        nlinarith
      omega
theorem gl_raw (s₀ : ℕ) :
    (fun z => if 0 ≤ z then countingInput Φ s₀ z else 0) = countingInput Φ s₀ := by
  funext z
  split_ifs with h
  · rfl
  · unfold countingInput listMem; simp [h]
theorem gl_enum_valid : Φ.ValidEnum Φ.enumRest := by
  intro E c₀ T _
  refine ⟨(Finset.orderEmbOfFin _ _).injective, fun j => ?_⟩
  exact Finset.orderEmbOfFin_mem _ _ j
theorem gl_precision (ε : ℝ) (hε0 : 0 < ε) : ((1 : ℝ) / 2) ^ precisionCode ε ≤ ε := by
  set s₀ := precisionCode ε
  have h1 : Real.logb 2 (1 / ε) ≤ (s₀ : ℝ) := by
    refine le_trans (Nat.le_ceil _) ?_
    exact_mod_cast le_max_right _ _
  have h2 : (1 / ε) ≤ (2 : ℝ) ^ (s₀ : ℝ) := by
    rw [← Real.rpow_logb (by norm_num : (0:ℝ) < 2) (by norm_num) (show 0 < 1 / ε by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
  rw [Real.rpow_natCast] at h2
  have h3 : (0 : ℝ) < 2 ^ s₀ := by positivity
  rw [div_pow, one_pow, div_le_iff₀ h3]
  rw [div_le_iff₀ hε0] at h2
  linarith
theorem gl_main (hΦ : Φ.Condition11) (s₀ : ℕ) :
    ∃ s4, Exec Φ (capBits Φ (topBudget Φ s₀)) procsHL mainHL (initSt (countingInput Φ s₀)) s4 ∧
      0 < s4.loc OUTB ∧
      (s4.loc OUTA : ℝ) / (s4.loc OUTB : ℝ) = Zhat Φ (topBudget Φ s₀) ∧
      s4.ops ≤ mainOps Φ (topBudget Φ s₀) ∧ s4.oracle ≤ mainOps Φ (topBudget Φ s₀) := by
  set Lt := topBudget Φ s₀ with hLt
  set W := capBits Φ Lt with hW
  have hsz : Nat.size (idxB Φ s₀) ≤ W :=
    le_trans (gl_size_mono (gl_idxB_mono Φ (gl_le_topBudget Φ s₀))) (gl_size_idxB_le Φ Lt)
  have hsz0 : Nat.size (idxB Φ 0) ≤ W :=
    le_trans (gl_size_mono (gl_idxB_mono Φ (Nat.zero_le _))) (gl_size_idxB_le Φ Lt)
  obtain ⟨s1, e1, hL1, hm1, hr1, hd1, ho1, hops1⟩ := parse_spec Φ W s₀ hsz
  obtain ⟨s2, e2, hL2, hr2, hd2, ho2, hl2, hops2⟩ :=
    adj_spec Φ W s1 hL1 (fun i => le_of_eq (hm1 i)) hsz0
  have h0 : s2.raw 0 = s₀ := by
    rw [hr2, hr1]; unfold countingInput listMem; simp
  obtain ⟨s3, e3, hVLT, ha3, hr3, hd3, ho3, hl3, hops3⟩ :=
    budget_spec Φ W s₀ s2 hL2.toLayS.m hL2.toLayS.o h0 (gl_size_idxB_le Φ Lt)
  have hL3 : Lay Φ s3 := by
    refine rh_lay Φ hL2 (hl3 _ (by decide)) (hl3 _ (by decide)) (hl3 _ (by decide))
      (hl3 _ (by decide)) ?_ ?_ ?_ ?_ ?_ <;> rw [ha3]
  obtain ⟨s4, e4, hpos, hval, hops4, ho4⟩ :=
    product_spec Φ hΦ W Lt s3 hL3 hVLT le_rfl (by rw [hd3, hd2, hd1])
      (rhat_spec Φ hΦ W Lt Lt)
  refine ⟨s4, ?_, hpos, hval, ?_, ?_⟩
  · exact Exec.seq _ _ _ _ _ e1 (Exec.seq _ _ _ _ _ e2 (Exec.seq _ _ _ _ _ e3 e4))
  · unfold mainOps
    have ha : 1 ≤ Φ.m + Φ.n + 2 := by omega
    have hb : 1 ≤ Φ.kmax + 1 := by omega
    have hp : (Φ.m + Φ.n + 2) ^ 2 ≤ (Φ.m + Φ.n + 2) ^ 3 :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hp1 : Φ.m + Φ.n + 2 ≤ (Φ.m + Φ.n + 2) ^ 3 :=
      le_trans (le_of_eq (pow_one _).symm) (Nat.pow_le_pow_right (by omega) (by omega))
    have hq : (Φ.m + Φ.n + 2) ^ 3 ≤ (Φ.m + Φ.n + 2) ^ 3 * (Φ.kmax + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    have hq2 : (Φ.m + Φ.n + 2) ^ 2 * (Φ.kmax + 1) ≤ (Φ.m + Φ.n + 2) ^ 3 * (Φ.kmax + 1) :=
      Nat.mul_le_mul hp le_rfl
    nlinarith
  · unfold mainOps
    rw [ho3, ho2, ho1] at ho4
    nlinarith
end CountingLLL.DetCount.HL
open CountingLLL.DetCount CountingLLL.DetCount.HL CSP in
theorem solution :
    ∃ P : Program, ∃ C : ℝ, 0 < C ∧
      ∀ Φ : CSP, Φ.Standing → Φ.Condition11 →
        ∀ ε : ℝ, 0 < ε → ε < 1 →
          ∃ t : ℕ, ∃ a b : ℤ,
            let s := run Φ P (initState (countingInput Φ (precisionCode ε)) (fun _ => 0)) t
            s.out = some (a, b) ∧ 0 < b ∧
            (1 - ε) * (Φ.ZPhi : ℝ) ≤ (a : ℝ) / (b : ℝ) ∧
            (a : ℝ) / (b : ℝ) ≤ (1 + ε) * (Φ.ZPhi : ℝ) ∧
            (s.oracle : ℝ) ≤
              ((Φ.n : ℝ) * (Φ.Dmax : ℝ) / ε) ^ (C * Φ.kmax * Φ.Dmax * Real.log Φ.qmax) ∧
            (s.time : ℝ) ≤
              ((Φ.n : ℝ) * (Φ.Dmax : ℝ) / ε) ^ (C * Φ.kmax * Φ.Dmax * Real.log Φ.qmax) := by
  obtain ⟨P, K, hP⟩ := compilerOK mainHL procsHL OUTA OUTB (by decide) (by decide)
  obtain ⟨C, hC, hAr⟩ := arithOK costBound K
  refine ⟨P, C, hC, ?_⟩
  intro Φ hst h11 ε hε0 hε1
  obtain ⟨hA1, hA2⟩ := hAr Φ hst h11 ε hε0 hε1
  set s₀ := precisionCode ε with hs₀
  set Lt := topBudget Φ s₀ with hLt
  obtain ⟨s4, hE, hpos, hval, hops, horc⟩ := gl_main Φ h11 s₀
  have hscope : ∀ c, (Φ.scope c).card ≤ capBits Φ Lt := by
    intro c
    have h1 : (Φ.scope c).card ≤ Φ.n := le_trans (Finset.card_le_univ _) (by simp)
    unfold capBits; nlinarith
  obtain ⟨t, hout, horacle, htime⟩ := hP Φ (capBits Φ Lt) (countingInput Φ s₀) s4 hscope
    (gl_input_bits Φ s₀) hE
  rw [gl_raw Φ s₀] at hout horacle htime
  refine ⟨t, s4.loc OUTA, s4.loc OUTB, ?_⟩
  dsimp only
  have hacc := dyadic_truncation_accuracy Φ h11 Φ.enumRest (gl_enum_valid Φ) s₀
  dsimp only at hacc
  have hZ : (s4.loc OUTA : ℝ) / (s4.loc OUTB : ℝ) =
      (∏ v, (Φ.q v : ℝ)) * ∏ i : Fin Φ.m, (1 - Φ.rhatWith Φ.enumRest
        (10 * (s₀ + Nat.log2 (Φ.m + 1) + 6))
        (Finset.univ.filter (fun j : Fin Φ.m => j.val < i.val + 1)) i) := hval
  rw [← hZ] at hacc
  have hη := gl_precision ε hε0
  rw [← hs₀] at hη
  have hZ0 : (0 : ℝ) ≤ (Φ.ZPhi : ℝ) := Nat.cast_nonneg _
  refine ⟨hout, hpos, ?_, ?_, ?_, ?_⟩
  · refine le_trans ?_ hacc.1
    exact mul_le_mul_of_nonneg_right (by linarith) hZ0
  · refine le_trans hacc.2 ?_
    exact mul_le_mul_of_nonneg_right (by linarith) hZ0
  · rw [horacle]
    refine le_trans ?_ hA2
    exact_mod_cast le_trans horc le_rfl
  · refine le_trans ?_ hA1
    have : K * (s4.ops + 1) * (capBits Φ Lt + 1) ^ 2 ≤
        K * (mainOps Φ Lt + 1) * (capBits Φ Lt + 1) ^ 2 :=
      Nat.mul_le_mul (Nat.mul_le_mul le_rfl (Nat.add_le_add_right hops 1)) le_rfl
    exact_mod_cast le_trans htime this
end

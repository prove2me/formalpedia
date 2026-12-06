-- Prove2me | solution 1 for ssc_d1_total_trace_time
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:29:40.856047+00:00
-- url     : https://prove2.me/submissions/8700cb26-2ba5-4407-ac6e-25e357d4af05

import Definitions.hex_6e.hex_5d.Def_SscVisitDepth
import Theorems.hex_fb.hex_c6.Thm_ssc_d1_call_tree_time
import Theorems.hex_56.hex_3f.Thm_ssc_d1_leaf_exponent

open Ssc Ssc.D1

private theorem metered {N e n w W : ℕ} (big : 2≤N) (pos : 0<w) (calls : n≤3*w) :
    N^e*2^(W+Nat.clog 2 (n+1))≤w*N^(e+3)*2^W := by
  have pow := ModulusParameters.population n
  have overhead : 2^Nat.clog 2 (n+1)≤8*w := by omega
  have eighth : 8≤N^3 := (by decide : 8≤2^3).trans (Nat.pow_le_pow_left big 3)
  calc
    _ = N^e*2^W*2^Nat.clog 2 (n+1) := by rw [pow_add]; ring
    _ ≤ N^e*2^W*(8*w) := Nat.mul_le_mul_left _ overhead
    _ ≤ N^e*2^W*(N^3*w) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ eighth)
    _ = _ := by rw [pow_add]; ring

theorem solution (C A switch e : ℕ) : ∃c d : ℕ,0<c ∧ e≤d ∧ ∀s N E n t : ℕ,2≤s → 2≤N → E≤C*s →
    let depth := VisitCharges.limit C s
    let rt := ReachableLeaf.vertexWidth C A s+(if s≤switch then E else leafThreshold s (Nat.clog 2 s))
    let fee := VisitCharges.tariff C s (VisitCharges.coefficient C)
    n≤3*VisitCharges.expansion fee 0 depth → t≤N^e*2^(rt+Nat.clog 2 (n+1)) →
    (t:ℝ)≤(N:ℝ)^d*(2:ℝ)^((c:ℝ)*cspExponent s) := by
  obtain ⟨a,scale⟩ := VisitCharges.scalePower C
  let rate := ReachableLeaf.rate C A
  let coeff := VisitCharges.coefficient C
  let K := (rate:ℝ)+4*coeff+1000*((a:ℝ)+1)*((C:ℝ)+3)
  let d := e+3+C*switch
  refine ⟨⌈K⌉₊+1,d,Nat.succ_pos _,by dsimp [d]; omega,?_⟩
  intro s N E n t hs size edges depth rt fee calls runtime
  let width := VisitCharges.expansion fee 0
  have wpos := VisitCharges.positive (VisitCharges.tariffPos C s coeff) 0 depth
  have time := runtime.trans (metered (N:=N) (W:=rt) (e:=e) size wpos calls)
  have one := VisitCharges.realLog hs
  have base : (rt:ℝ)≤(rate:ℝ)*cspExponent s+(C*switch:ℕ) := by
    by_cases small : s≤switch
    · have root := ssc_d1_leaf_exponent C A s 0 hs (Nat.zero_le _)
      have exc : E≤C*switch := edges.trans (Nat.mul_le_mul_left _ small)
      simpa only [rt,if_pos small,Nat.cast_add,Nat.add_zero,rate] using
        add_le_add (show (ReachableLeaf.vertexWidth C A s:ℝ)≤(rate:ℝ)*cspExponent s by simpa only [Nat.add_zero,rate] using root)
          (show (E:ℝ)≤(C*switch:ℕ) by exact_mod_cast exc)
    · have root := ssc_d1_leaf_exponent C A s (leafThreshold s (Nat.clog 2 s)) hs le_rfl
      calc (rt:ℝ) = ((ReachableLeaf.vertexWidth C A s+leafThreshold s (Nat.clog 2 s):ℕ):ℝ) := by simp [rt,small]
           _ ≤ (rate:ℝ)*cspExponent s := root
           _ ≤ _ := le_add_of_nonneg_right (by positivity)
  have overhead : (2:ℝ)^rt≤(N:ℝ)^(C*switch)*(2:ℝ)^((rate:ℝ)*cspExponent s) := by
    rw [←Real.rpow_natCast (2:ℝ) rt]
    calc
      _ ≤ (2:ℝ)^((rate:ℝ)*cspExponent s+(C*switch:ℕ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) base
      _ = (2:ℝ)^(C*switch)*(2:ℝ)^((rate:ℝ)*cspExponent s) := by rw [Real.rpow_add (by norm_num),Real.rpow_natCast]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast size) _) (by positivity)
  have root : width 0=1 := rfl
  have level (j : ℕ) : (width (j+1):ℝ)≤(width j:ℝ)*(2:ℝ)^((a:ℝ)*Real.logb 2 s)*Real.exp ((coeff*cspExponent s)*(Real.sqrt 2/8)^j) := by
    rw [show width (j+1)=width j*fee j by simpa only [width,Nat.zero_add] using VisitCharges.append fee j 0,Nat.cast_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (VisitCharges.normalized C s hs (scale s hs) j) (by positivity)
  have last : width depth≤(Finset.range (depth+1)).sum width := Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self _))
  have tt : (t:ℝ)≤(width depth:ℝ)*(N:ℝ)^(e+3)*(2:ℝ)^rt := by exact_mod_cast time
  have met : (t:ℝ)≤(((Finset.range (depth+1)).sum width:ℕ):ℝ)*(N:ℝ)^d*(2:ℝ)^((rate:ℝ)*cspExponent s) := by
    calc
      _ ≤ (width depth:ℝ)*(N:ℝ)^(e+3)*((N:ℝ)^(C*switch)*(2:ℝ)^((rate:ℝ)*cspExponent s)) :=
        tt.trans (mul_le_mul_of_nonneg_left overhead (by positivity))
      _ = (width depth:ℝ)*(N:ℝ)^d*(2:ℝ)^((rate:ℝ)*cspExponent s) := by dsimp [d]; rw [pow_add _ (e+3)]; ring
      _ ≤ _ := by gcongr <;> exact_mod_cast last
  have work := ssc_d1_call_tree_time s N d depth hs (rate:ℝ) a coeff (C+3) (by positivity) (VisitCharges.coefficientPositive C)
    (by positivity) width root (VisitCharges.depthBound C s hs) level t met
  refine work.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) (by positivity))
  have round : K≤((⌈K⌉₊+1:ℕ):ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  exact mul_le_mul_of_nonneg_right round (by unfold cspExponent; positivity)

-- Prove2me | solution 1 for DynApproxIdx.Main.native_fifo_completed_trace_accounting
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T20:18:08.492324+00:00
-- url     : https://prove2.me/submissions/eb0387c5-10a0-4ebe-833b-8374d417bed0

import Definitions.hex_b1.hex_11.Def_DynApproxIdx_Main_PhaseOperationCharges
import Theorems.hex_74.hex_7f.Thm_DynApproxIdx_Main_native_fifo_prefix_tape_agreement
import Theorems.hex_45.hex_12.Thm_DynApproxIdx_Main_canonical_replay_scripts
import Theorems.hex_5c.hex_7b.Thm_DynApproxIdx_Main_phase_history_bounds
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO
set_option maxHeartbeats 1500000
private theorem edit_length (op : Op) (T : List ℕ) :
    (op.apply T).length ≤ T.length + 1 ∧ T.length ≤ (op.apply T).length + 1 := by
  cases op with
  | ins i x =>
    simp only [Op.apply, List.length_append, List.length_cons, List.length_take, List.length_drop]
    omega
  | del i =>
    simp only [Op.apply]
    exact ⟨(List.length_eraseIdx_le T i).trans (by omega),
      by have := List.le_length_eraseIdx T i; omega⟩
  | qry κ pat => simp [Op.apply]

private theorem prefix_step (k : ℕ) (σ : List Op) (i : ℕ) :
    prefixSize k σ (i+1) ≤ prefixSize k σ i + 1 ∧
    prefixSize k σ i ≤ prefixSize k σ (i+1) + 1 := by
  by_cases hi : i < σ.length
  · have htext : textAt σ (i+1) = σ[i].apply (textAt σ i) := by
      rw [textAt, List.take_succ_eq_append_getElem hi, List.foldl_append]
      rfl
    have h := edit_length σ[i] (textAt σ i)
    simp only [prefixSize, htext]; omega
  · have htext : textAt σ (i+1) = textAt σ i := by
      simp [textAt, List.take_of_length_le (show σ.length ≤ i by omega),
        List.take_of_length_le (show σ.length ≤ i+1 by omega)]
    simp [prefixSize, htext]

private theorem work_ge_one {c : ℝ} (hc : 1 < c) (e k s : ℕ) (hk : 1 ≤ k) (hs : 2^k ≤ s) :
    1 ≤ scaleWork c e k s := by
  have hp : (2:ℝ)^k ≤ s := by exact_mod_cast hs
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hp
  have hkl : (k : ℝ) ≤ Real.logb 2 s := by simpa [Real.logb_pow] using hlog
  have hL : 1 ≤ Real.logb 2 s := (show (1:ℝ) ≤ k by exact_mod_cast hk).trans hkl
  unfold scaleWork
  apply one_le_mul_of_one_le_of_one_le _ (one_le_pow₀ hL)
  apply (le_div_iff₀ (by positivity : 0 < (k.factorial : ℝ))).mpr
  rw [one_mul]
  calc
    (k.factorial : ℝ) ≤ (k:ℝ)^k := by exact_mod_cast Nat.factorial_le_pow k
    _ ≤ Real.logb 2 s ^ k := pow_le_pow_left₀ (by positivity) hkl k
    _ ≤ _ := le_mul_of_one_le_left (pow_nonneg (by linarith) _) (one_le_pow₀ hc.le)

private theorem before_switch {k u : ℕ} (hk : 1 ≤ k) (σ : List Op) (hv : ValidSeq σ) (hu : u ≤ σ.length) :
    retiringScale k σ u ≤ 3 * prefixSize k σ u := by
  obtain ⟨hl,_,_⟩ := canonical_replay_scripts k σ hv 0 0 u (by simp) hu
  have H := phase_history_bounds k hk σ _ _ _ _ hl.schedule hl.activeFrom hl.activeUntil
  have h : retiringScale k σ u ≤ 2 * prefixSize k σ (u-1) := H.2.2.2
  have step : prefixSize k σ (u-1) ≤ prefixSize k σ u + 1 := by
    cases u with
    | zero => simp
    | succ i => exact (prefix_step k σ i).2
  have ht : 2 ≤ prefixSize k σ u :=
    (show 2 ≤ 2^k from Nat.le_self_pow (by omega) _).trans (le_max_right ..)
  omega

private theorem scale_ratio {c : ℝ} (hc : 1 < c) (e k b t : ℕ) (hk : 1 ≤ k)
    (hb : 2^k ≤ b) (ht : 2^k ≤ t) (hbt : b ≤ 3*t) :
    scaleWork c e k b ≤ (Real.exp 2 * 3^e) * scaleWork c e k t := by
  let L := Real.logb 2 t
  let B := Real.logb 2 b
  have hpow : (2:ℝ)^k ≤ t := by exact_mod_cast ht
  have hkl : (k : ℝ) ≤ L := by
    simpa [L,Real.logb_pow] using (Real.logb_le_logb_of_le (b:=2) (by norm_num) (by positivity) hpow)
  have hL : 1 ≤ L := (show (1:ℝ) ≤ k by exact_mod_cast hk).trans hkl
  have hLp : 0 < L := by linarith
  have hb' : (0:ℝ) < b := by exact_mod_cast (show 0 < b from (Nat.two_pow_pos k).trans_le hb)
  have ht' : (0:ℝ) < t := by exact_mod_cast (show 0 < t from (Nat.two_pow_pos k).trans_le ht)
  have hB : 0 ≤ B := Real.logb_nonneg (by norm_num)
    (by exact_mod_cast (Nat.one_le_two_pow.trans hb))
  have hplus : B ≤ L+2 := by
    have H := Real.logb_le_logb_of_le (b:=2) (by norm_num) hb'
      (show (b:ℝ) ≤ (2:ℝ)^2*t by norm_num; exact_mod_cast (show b ≤ 4*t by omega))
    rw [Real.logb_mul (by norm_num) ht'.ne',Real.logb_pow] at H
    simpa [B,L,add_comm] using H
  have hkexp : (1+2/L)^k ≤ Real.exp 2 := by
    have hbase : 1+2/L ≤ Real.exp (2/L) := by linarith only [Real.add_one_le_exp (2/L)]
    calc
      _ ≤ Real.exp (2/L)^k := pow_le_pow_left₀ (by positivity) hbase _
      _ = Real.exp ((k:ℝ)*(2/L)) := (Real.exp_nat_mul ..).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by
        rw [show (k:ℝ)*(2/L) = (2*k)/L by ring]
        exact (div_le_iff₀ hLp).mpr (by linarith))
  have hfirst : B^k ≤ Real.exp 2 * L^k := by
    have hprod : B ≤ (1+2/L)*L := by
      rwa [add_mul,one_mul,div_mul_cancel₀ _ hLp.ne'] 
    calc
      _ ≤ ((1+2/L)*L)^k := pow_le_pow_left₀ hB hprod _
      _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hkexp (pow_nonneg hLp.le _)
  have hsecond : B^e ≤ (3:ℝ)^e * L^e := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hB (by linarith) _
  have hfac : 0 ≤ c^k / (k.factorial:ℝ) := by have := hc.le; positivity
  calc
    _ = (c^k / (k.factorial:ℝ)) * (B^k * B^e) := by unfold scaleWork; dsimp [B]; ring
    _ ≤ (c^k / (k.factorial:ℝ)) * ((Real.exp 2 * L^k) * (3^e * L^e)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hfirst hsecond (pow_nonneg hB _) (by positivity)) hfac
    _ = _ := by unfold scaleWork; dsimp [L]; ring


private theorem scaled {c : ℝ} (hc:1<c) (e k x y : ℕ) (hk:1≤k) (hx:2^k≤x) (hy:2^k≤y) (multiple:ℕ)
    (bound:x≤ multiple*y) (three:multiple≤3) :
    (x:ℝ)*scaleWork c e k x≤ multiple*(Real.exp 2*(3:ℝ)^e)*((y:ℝ)*scaleWork c e k y) :=by
  let A:=Real.exp 2*(3:ℝ)^e
  have sm:x≤3*y:=bound.trans (Nat.mul_le_mul_right _ three)
  have f:=scale_ratio hc e k x y hk hx hy sm
  have ux:(x:ℝ)≤ multiple*(y:ℝ):=by exact_mod_cast bound
  have both:=mul_le_mul ux f ((show 0≤ scaleWork c e k x by linarith [work_ge_one hc e k x hk hx])) (by positivity)
  exact both.trans (by ring_nf;exact le_rfl)
private theorem compSize (k : ℕ) (σ:List Op) (i:ℕ) : prefixSize k σ (i-1)=nAt k σ i:=by
  cases i with
  | zero=>simp [prefixSize,nAt,textAt]
  | succ i=>rfl

theorem solution (c:ℝ) (e cap:ℕ) (hc:1<c) (boot:ResidentChargeOn c e cap (fun j=>j=0))
    (localBound:∀ (K:ℝ) (d:ℕ) (R:Program),0<K → SourceLimit c e K d R → ∃ (D:ℝ) (cw:ℕ),0≤D ∧
      ∀ k:ℕ,1≤k → ∀ σ:List Op,ValidSeq σ → ∀ w,cw*widthReq k σ≤w → ∀ j≤σ.length,0<j →
      CurrentCopies k σ d w j → let A:=liveScript k σ j;let B:=backgroundScript k σ j
      let s:=prefixSize k σ A.start;let t:=prefixSize k σ B.start;let b:=retiringScale k σ B.start
      let L:=program R cap (initialSteps K);∀ ω v,DemandMatches (demand R cap (initialSteps K) k σ j w) ω v → lanesFinish R k d w v →
      let m:=retiredCells L ω k σ B.start
      (m:ℝ)≤K*b*scaleWork c e k b ∧
      ∀ S T:ℝ,SourceJobCells R (laneWords A.tag v) k s A.history S → SourceJobCells R (laneWords B.tag v) k t B.history T →
      ∀ st,bankStart L ω [k] (σ.map Op.words) j=some st → ∀ a,(∀ u<a,¬BankCompleted L (bankRun L ω st u)) →
        ((bankRun L ω st a).cells.support.card:ℝ)≤D*(1+(nAt k σ j:ℝ))+S+T+((m-sweptSlots m (phaseLength t) (j-1-B.start):ℕ):ℝ)) :
    ResidentChargeOn c e cap (fun j=>0<j) := by
  intro K d R hk limit
  obtain ⟨D,cw,hD,localR⟩:=localBound K d R hk limit
  obtain ⟨D0,H0,w0,_,hH0,bootR⟩:=boot K d R hk limit
  let W:=max cw (max w0 (2*d))
  let C:=Real.exp 2*(3:ℝ)^e
  let H:=max H0 (D+1+4*C+6*C*C)
  have cpos:0≤C:=by dsimp [C];positivity
  have c2:0≤C*C:=mul_nonneg cpos cpos
  have hD1:D+1+4*C+6*C*C≤H:=le_max_right _ _
  have oneH:1≤H:=by linarith
  refine ⟨D,H,W,hD,by linarith,?_⟩
  intro k hk1 σ valid w fit j hj pos copies A B s t b q r L ω v paired finish m
  have wC:cw*widthReq k σ≤w:=(Nat.mul_le_mul_right _ (le_max_left cw _)).trans fit
  have wb:w0*widthReq k σ≤w:=(Nat.mul_le_mul_right _ ((le_max_left w0 (2*d)).trans (le_max_right cw _))).trans fit
  have wd:(2*d)*widthReq k σ≤w:=(Nat.mul_le_mul_right _ ((le_max_right w0 (2*d)).trans (le_max_right cw _))).trans fit
  have endCase:=localR k hk1 σ valid w wC j hj pos copies ω v paired finish
  have retire (z:ℕ) (h:2^k≤z):0≤K*z*scaleWork c e k z:=by
    have :=work_ge_one hc e k z hk1 h
    exact mul_nonneg (mul_nonneg hk.le (by positivity)) (by linarith)
  refine ⟨?_,?_,endCase.2⟩
  · intro i ij st start a early
    have ci:=canonical_replay_scripts k σ valid d w i wd (ij.trans hj)
    have cp:CurrentCopies k σ d w i:=⟨ci.1,ci.2.1⟩
    have matched:DemandMatches (demand R cap (initialSteps K) k σ i w) ω v:=
      (native_fifo_prefix_tape_agreement R cap (initialSteps K) k σ i j w ij).2 ω v paired
    let N:=nAt k σ i
    have nlow:2^k≤N:=by dsimp only [N];rw [←compSize];exact le_max_right .. 
    have nw:=retire N nlow
    by_cases zero:i=0
    · have h:=(bootR k hk1 σ valid w wb i (ij.trans hj) zero cp ω v matched finish).1 i le_rfl st start a early
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by change 0≤1+(N:ℝ)+K*N*scaleWork c e k N;positivity))
    · let iA:=liveScript k σ i;let iB:=backgroundScript k σ i
      let sA:=prefixSize k σ iA.start;let sB:=prefixSize k σ iB.start;let old:=retiringScale k σ iB.start
      let M:=retiredCells L ω k σ iB.start
      have ac:=phase_history_bounds k hk1 σ iA.history iA.start iA.pivot (i-1) cp.1.schedule cp.1.activeFrom cp.1.activeUntil
      have bc:=phase_history_bounds k hk1 σ iB.history iB.start iB.pivot (i-1) cp.2.schedule cp.2.activeFrom cp.2.activeUntil
      have sl:sA≤2*N:=by simpa only [sA,N,compSize] using ac.2.2.2
      have tl:sB≤2*N:=by simpa only [sB,N,compSize] using bc.2.2.2
      have sa:=scaled hc e k sA N hk1 ac.2.1 nlow 2 sl (by decide)
      have sb:=scaled hc e k sB N hk1 bc.2.1 nlow 2 tl (by decide)
      have oldLim:old≤3*sB:=before_switch hk1 σ valid ((cp.2.activeFrom.trans (Nat.sub_le _ _)).trans (ij.trans hj))
      have oldScale:=scaled hc e k old sB hk1 (le_max_right ..) bc.2.1 3 oldLim (by decide)
      let X:=(N:ℝ)*scaleWork c e k N
      have oldBound:(old:ℝ)*scaleWork c e k old≤(3*C)*(2*C*X):=oldScale.trans (mul_le_mul_of_nonneg_left sb (by positivity : 0≤3*C))
      let S:=K*sA*scaleWork c e k sA;let T:=K*sB*scaleWork c e k sB
      have forA:SourceJobCells R (laneWords iA.tag v) k sA iA.history S:=limit k hk1 sA iA.history ac.1 w cp.1.width _
      have forB:SourceJobCells R (laneWords iB.tag v) k sB iB.history T:=limit k hk1 sB iB.history bc.1 w cp.2.width _
      obtain ⟨oldCharge,res⟩:=localR k hk1 σ valid w wC i (ij.trans hj) (Nat.pos_of_ne_zero zero) cp ω v matched finish
      have actual:=res S T forA forB st start a early
      have part:(M-sweptSlots M (phaseLength sB) (i-1-iB.start):ℕ)≤M:=Nat.sub_le _ _
      have part':((M-sweptSlots M (phaseLength sB) (i-1-iB.start):ℕ):ℝ)≤M:=by exact_mod_cast part
      change (M:ℝ)≤K*old*scaleWork c e k old at oldCharge
      change _≤D*(1+(N:ℝ))+S+T+_ at actual
      change _≤H*(1+(N:ℝ)+K*N*scaleWork c e k N)
      have hA:S≤2*C*(K*X):=by
        dsimp only [S,X]
        calc _=K*((sA:ℝ)*scaleWork c e k sA):=by ring
             _≤_:=mul_le_mul_of_nonneg_left sa hk.le
             _=_:=by ring
      have hB:T≤2*C*(K*X):=by
        dsimp only [T,X]
        calc _=K*((sB:ℝ)*scaleWork c e k sB):=by ring
             _≤_:=mul_le_mul_of_nonneg_left sb hk.le
             _=_:=by ring
      have hOld:(M:ℝ)≤6*C*C*(K*X):=calc
        _≤K*((old:ℝ)*scaleWork c e k old):=by simpa [mul_assoc] using oldCharge
        _≤_:=mul_le_mul_of_nonneg_left oldBound hk.le
        _=_:=by ring
      have fd:D≤H:=by linarith
      have fd2:4*C+6*C*C≤H:=by linarith
      have kx:0≤K*X:=by simpa [X,mul_assoc] using nw
      have ds:=mul_le_mul_of_nonneg_right fd (by positivity : 0≤1+(N:ℝ))
      have kg:=mul_le_mul_of_nonneg_right fd2 kx
      change _≤D*(1+(N:ℝ))+S+T+((M-sweptSlots M (phaseLength sB) (i-1-iB.start):ℕ):ℝ) at actual
      calc _ ≤ D*(1+(N:ℝ))+(4*C+6*C*C)*(K*X) := by linarith only [actual,part',hA,hB,hOld]
           _ ≤ H*(1+(N:ℝ))+H*(K*X) := add_le_add ds kg
           _ = _ := by dsimp [X];ring
  · have ob:=endCase.1
    change (m:ℝ)≤K*b*scaleWork c e k b at ob
    have nd:=retire b (le_max_right ..)
    exact ob.trans ((show K*b*scaleWork c e k b≤1+b+K*b*scaleWork c e k b by linarith [show 0≤(b:ℝ) by positivity]).trans (le_mul_of_one_le_left (by positivity) oneH))

-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.expanderLoop_chooseBudget
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-13T00:05:06.041229+00:00
-- url     : https://prove2.me/submissions/1fdd658a-cf45-4c75-a9c6-90429e0cfe6d

import Definitions.hex_8f.hex_da.Def_AdaptiveRefresh_Main_ExpanderLoopState
import Theorems.hex_48.hex_e0.Thm_AdaptiveRefresh_Main_Reduction_birthSampler_uniform_budgets

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main

theorem capacity_bits_le_log (m : ℕ) :
    (1 : ℝ) + ((max 2 m).log2 : ℝ) ≤ 2 * logCapacity m := by
  let M := max 2 m
  have hM : 2 ≤ M := le_max_left _ _
  have hpow : (2:ℝ)^M.log2 ≤ (M:ℝ) := by
    exact_mod_cast Nat.log2_self_le (show M ≠ 0 by omega)
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  have hhalf : (1/2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hx := mul_le_mul_of_nonneg_left hhalf (show 0 ≤ (M.log2 : ℝ) by positivity)
  change 1 + (M.log2 : ℝ) ≤ 2*(1+Real.log (M:ℝ))
  linarith

end AdaptiveRefresh.Main

namespace AdaptiveRefresh.Main.Reduction

theorem expanderCheckpointWork_log (m : ℕ) :
    ((capacityBits (max 2 m) : ℝ) + 2) ^ 2 ≤ 16 * logCapacity m ^ 2 := by
  have hBits := capacity_bits_le_log m
  have hM : (1 : ℝ) ≤ (max 2 m : ℕ) := by exact_mod_cast (show 1 ≤ max 2 m by omega)
  have hLog : 1 ≤ logCapacity m := by unfold logCapacity; linarith [Real.log_nonneg hM]
  have hScale : ((capacityBits (max 2 m) : ℝ) + 2) ≤ 4 * logCapacity m := by
    simp only [capacityBits, if_neg (show max 2 m ≠ 0 by omega), Nat.cast_add, Nat.cast_one]
    linarith
  calc
    _ ≤ (4 * logCapacity m) ^ 2 := pow_le_pow_left₀ (by positivity) hScale _
    _ = _ := by ring

end AdaptiveRefresh.Main.Reduction

namespace AdaptiveRefresh.Main.Reduction

/-- Charge compiled scanning, natural-row export, unit weights, and the
new child header to the deletions that expired this phase. The child
initialization itself is bounded separately by its own input-size budget. -/
theorem expanderRestartOverhead {before live bits scan copy weights headers : ℕ}
    (hBefore : 0 < before) (hHalf : 2 * live ≤ before)
    (hScan : scan ≤ (29 * before + 15) * (4 * bits + 18) + 2)
    (hCopy : copy ≤ 21 * live + 3) (hWeights : weights ≤ 5 * live + 1)
    (hHeaders : headers ≤ 15) :
    scan + copy + weights + headers ≤ (73 * (4 * bits + 18) + 47) * (before - live) := by
  let lost := before - live
  have hLost : 1 ≤ lost := by dsimp [lost]; omega
  have hLocal : 29 * before + 15 ≤ 73 * lost := by dsimp [lost]; omega
  have hLinear : copy + weights + headers + 2 ≤ 47 * lost := by
    dsimp [lost] at *
    omega
  calc
    _ ≤ ((29 * before + 15) * (4 * bits + 18)) + (copy + weights + headers + 2) := by omega
    _ ≤ (73 * lost) * (4 * bits + 18) + 47 * lost :=
      Nat.add_le_add (Nat.mul_le_mul_right _ hLocal) hLinear
    _ = _ := by
      change (73 * lost) * (4 * bits + 18) + 47 * lost = (73 * (4 * bits + 18) + 47) * lost
      rw [Nat.add_mul]
      congr 1
      ac_rfl

/-- The coordinator also pays for exporting addresses, clearing the
new output region, restoring the fresh registers, and launching the
next child. Those fixed and live-size costs fit in the same deletion
interval as the scan. -/
theorem expanderRestartCharge_with_setup {before live bits scan copy setup late : ℕ}
    (hBefore : 0 < before) (hHalf : 2 * live ≤ before)
    (hScan : scan ≤ (29 * before + 15) * (4 * bits + 18) + 2)
    (hCopy : copy ≤ 21 * live + 3) (hSetup : setup ≤ late + 15 * live) :
    scan + copy + setup ≤ (73 * (4 * bits + 18) + 47 + (late + 15)) * (before - live) := by
  let lost := before - live
  have hLost : 1 ≤ lost := by dsimp [lost]; omega
  have hLive : live ≤ lost := by dsimp [lost]; omega
  have hOld : scan + copy ≤ (73 * (4 * bits + 18) + 47) * lost := by
    simpa only [Nat.add_zero] using
      (expanderRestartOverhead (weights := 0) (headers := 0) hBefore hHalf hScan hCopy
        (Nat.zero_le _) (Nat.zero_le _))
  have hNew : setup ≤ (late + 15) * lost := by
    rw [Nat.add_mul]
    exact hSetup.trans (Nat.add_le_add
      (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left late hLost)
      (Nat.mul_le_mul_left 15 hLive))
  exact (Nat.add_le_add hOld hNew).trans_eq (Nat.add_mul ..).symm

end AdaptiveRefresh.Main.Reduction

namespace AdaptiveRefresh.Main.Reduction

/-- Bound all restart instructions by the number of deletions from the
retired birth, using that at least half of that birth has disappeared. -/
private theorem expanderLoop_restartRate (bits birth live count : ℕ) (pos : 0 < birth) (half : 2 * live < birth) :
    (29 * birth + 15) * (4 * bits + 18) + 2 +
      (21 * live + 8 * bits + 48) + (5 * (3 * live + 1) + 13) +
      count * (4 * bits + 11) + (2 * (4 * bits + 6) + 10) + 10 ≤
      (500 + 12 * count) * (bits + 2)^2 * (birth - live) := by
  let restore := count * (4*bits+11)
  let late := 16*bits + 95 + restore
  let scan := (29*birth+15)*(4*bits+18)+2
  let copy := 21*live+3
  let setup := late+15*live
  have charged := expanderRestartCharge_with_setup (bits := bits) (scan := scan)
    (copy := copy) (setup := setup) pos half.le le_rfl le_rfl le_rfl
  have hFixed : 73*(4*bits+18)+47+(16*bits+95+15) ≤ 500*(bits+2)^2 := by
    nlinarith
  have hRestore : 4*bits+11 ≤ 12*(bits+2)^2 := by nlinarith
  have coeff : 73*(4*bits+18)+47+(late+15) ≤
      (500+12*count)*(bits+2)^2 := by
    calc
      _ = (73*(4*bits+18)+47+(16*bits+95+15)) + count*(4*bits+11) := by
        dsimp only [late, restore]; ring
      _ ≤ 500*(bits+2)^2 + count*(12*(bits+2)^2) :=
        Nat.add_le_add hFixed (Nat.mul_le_mul_left count hRestore)
      _ = _ := by ring
  calc
    _ = scan+copy+setup := by dsimp only [scan, copy, setup, late, restore]; ring
    _ ≤ _ := charged.trans (Nat.mul_le_mul_right _ coeff)

/-- Coefficients selected before the input graph and the strategy. -/
noncomputable def expanderLoopScale (x : ExpanderLoopInput) : ℕ :=
  (103 + (2 * (expanderCoordinatorTargets x.D x.q x.strength).length + 3)) * (x.bits + 2)^2

theorem expanderLoop_ratesOfUniform (x : ExpanderLoopInput)
    (C : ℝ) (large : 1 ≤ C) (eps : 0 < x.eps) (hEta : 0 < x.eta)
    (small : x.eta ≤ 1) (log : 1 ≤ logCapacity x.m)
    (coverage : ∀ birth ≤ x.m, ∀ age,
      let growth := logCapacity x.m ^ 8 * x.eta⁻¹ ^ 4
      initBudget x.childBudget x.n birth x.eta ≤ C * growth * ((x.n + birth + 1 : ℕ) : ℝ) ∧
      updateBudget x.childBudget birth age x.eta ≤ C * growth * ((age : ℝ) + 1))
    (size : ∀ birth ≤ x.m, sizeBudget x.childBudget x.n birth x.eta ≤ sizeBudget x.budget x.n x.m x.eps)
    (exactSize : (x.n : ℝ) ≤ sizeBudget x.budget x.n x.m x.eps)
    (coverGlobal : ∀ age : ℕ, let l := logCapacity x.m
      let c := (512 : ℝ) * (106 + 2 * (expanderCoordinatorTargets x.D x.q x.strength).length) *
        (C + 500 + 12 * expanderRestartRegisters.length)
      c * (l ^ 10 * x.eta⁻¹ ^ 4) * ((age : ℝ) + 1) ≤ updateBudget x.budget x.m age x.eps) :
    ∃ rates : ExpanderLoopRates x,
      rates.init = (103 * ((x.bits : ℝ)+2)^2) * (2*C+33) * (logCapacity x.m^8*x.eta⁻¹^4) := by
  generalize registerCount : expanderRestartRegisters.length = registers at *
  generalize targetCount : (expanderCoordinatorTargets x.D x.q x.strength).length = targets at *
  let l := logCapacity x.m
  let g := l ^ 8 * x.eta⁻¹ ^ 4
  let A : ℝ := 106 + 2 * (targets : ℝ)
  let R : ℝ := 500 + 12 * (registers : ℝ)
  let Q : ℝ := ((x.bits : ℝ)+2)^2
  let s := expanderLoopScale x
  let u : ℝ := (s : ℝ) * (C+27) * g
  let i : ℝ := 103 * Q * (2*C+33) * g
  let r : ℝ := R * Q
  have gOne : 1 ≤ g := by
    have inv : 1 ≤ x.eta⁻¹ := (one_le_inv₀ hEta).mpr small
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ log) (one_le_pow₀ inv)
  have gp : 0 ≤ g := zero_le_one.trans gOne
  have cp : 0 ≤ C := zero_le_one.trans large
  have qp : 0 ≤ Q := sq_nonneg _
  have sp : 0 ≤ (s : ℝ) := Nat.cast_nonneg _
  have ap : 106 ≤ A := by dsimp only [A]; linarith only [Nat.cast_nonneg (α := ℝ) targets]
  have rp : 500 ≤ R := by dsimp only [R]; linarith only [Nat.cast_nonneg (α := ℝ) registers]
  have sf : (s : ℝ) = A*Q := by
    unfold s expanderLoopScale
    rw [targetCount]
    push_cast
    dsimp only [A, Q]
    ring
  have up : 0 ≤ u := mul_nonneg (mul_nonneg sp (by linarith only [cp])) gp
  have ip : 0 ≤ i := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) qp) (by linarith only [cp])) gp
  have rpos : 0 ≤ r := mul_nonneg (by linarith only [rp]) qp
  refine ⟨⟨s, u, i, r, up, ip, rpos, le_rfl, ?_, ?_, ?_, ?_, size, exactSize⟩, rfl⟩
  · intro b bound age
    have cap := (coverage b bound age).2
    change _ ≤ C * g * _ at cap
    have wp : 0 ≤ (age : ℝ)+1 := add_nonneg (Nat.cast_nonneg _) zero_le_one
    have cPlus : 27 ≤ (C+27)*g := by
      calc
        27 ≤ (C+27)*1 := by linarith only [cp]
        _ ≤ _ := mul_le_mul_of_nonneg_left gOne (by linarith only [cp])
    have init : ((27 * age : ℕ) : ℝ) ≤ (C+27)*g*((age : ℝ)+1) := by
      push_cast
      calc
        _ ≤ 27*((age : ℝ)+1) := by ring_nf; linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right cPlus wp
    have upd := cap.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show C ≤ C+27 by linarith) gp) wp)
    simpa only [u, mul_assoc] using mul_le_mul_of_nonneg_left (max_le init upd) sp
  · intro b bound
    obtain ⟨boot, zero⟩ := coverage b bound 0
    let dim : ℝ := (x.n+b+1 : ℕ)
    have dp : 1 ≤ dim := by dsimp only [dim]; exact_mod_cast (show 1 ≤ x.n+b+1 by omega)
    have dn : 0 ≤ dim := zero_le_one.trans dp
    change _ ≤ C * g * dim at boot
    change _ ≤ C * g * (((0 : ℕ) : ℝ) + 1) at zero
    simp only [Nat.cast_zero, zero_add, mul_one] at zero
    have c33 : 33 ≤ (C+33)*g := by
      calc
        33 ≤ (C+33)*1 := by linarith only [cp]
        _ ≤ _ := mul_le_mul_of_nonneg_left gOne (by linarith only [cp])
    have exactInit : ((11+22*b : ℕ) : ℝ) ≤ (C+33)*g*dim := by
      calc
        _ ≤ 33*dim := by
          dsimp only [dim]
          push_cast
          linarith only [Nat.cast_nonneg (α := ℝ) x.n, Nat.cast_nonneg (α := ℝ) b]
        _ ≤ _ := mul_le_mul_of_nonneg_right c33 dn
    have sampledInit := boot.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show C ≤ C+33 by linarith) gp) dn)
    have atZero : max 0 (updateBudget x.childBudget b 0 x.eta) ≤ C*g*dim := by
      refine max_le (mul_nonneg (mul_nonneg cp gp) dn) (zero.trans ?_)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left dp (mul_nonneg cp gp)
    have payment := add_le_add (max_le exactInit sampledInit) atZero
    rw [show (C+33)*g*dim + C*g*dim = (2*C+33)*g*dim by ring] at payment
    simpa only [i, Q, mul_assoc] using
      mul_le_mul_of_nonneg_left payment (mul_nonneg (show (0:ℝ) ≤ 103 by norm_num) qp)
  · intro b live pos half
    dsimp only [r, R, Q]
    rw [registerCount]
    have h := expanderLoop_restartRate x.bits b live registers pos half
    exact_mod_cast h
  · intro age
    apply le_trans _ (coverGlobal age)
    let wide : ℝ := l^10*x.eta⁻¹^4
    have fact : Q*g ≤ 16*wide := by
      dsimp only [Q, g, wide]
      calc
        _ ≤ 16*l^2*(l^8*x.eta⁻¹^4) :=
          mul_le_mul_of_nonneg_right (expanderCheckpointWork_log x.m) (by positivity)
        _ = _ := by ring
    have apr : 0 ≤ A := by linarith only [ap]
    have rpr : 0 ≤ R := by linarith only [rp]
    have net : 0 ≤ A*(C+R) := mul_nonneg apr (add_nonneg cp rpr)
    have cOne : 2*A*(C+27) ≤ 2*A*(C+R) :=
      mul_le_mul_of_nonneg_left (by linarith only [rp]) (by positivity)
    have cTwo : 412*(2*C+33) ≤ 8*A*(C+R) := by
      calc
        _ ≤ (4*A)*(2*(C+R)) := mul_le_mul (by linarith only [ap]) (by linarith only [rp])
          (by linarith only [cp]) (by positivity)
        _ = _ := by ring
    have cThree : R ≤ A*(C+R) := by
      calc
        R ≤ 1*(C+R) := by linarith only [cp]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [ap]) (add_nonneg cp rpr)
    have hCoeff : 2*A*(C+27)+412*(2*C+33)+R ≤ 32*A*(C+R) := by
      linarith only [cOne, cTwo, cThree, net]
    have restart : r ≤ R*Q*g := by
      simpa only [r, mul_one] using mul_le_mul_of_nonneg_left gOne (mul_nonneg rpr qp)
    have bounded : 2*u+4*i+r ≤ 512*A*(C+R)*wide := calc
      _ ≤ 2*u+4*i+R*Q*g := add_le_add le_rfl restart
      _ = (2*A*(C+27)+412*(2*C+33)+R)*(Q*g) := by dsimp only [u, i]; rw [sf]; ring
      _ ≤ (32*A*(C+R))*(Q*g) := mul_le_mul_of_nonneg_right hCoeff (mul_nonneg qp gp)
      _ ≤ (32*A*(C+R))*(16*wide) := mul_le_mul_of_nonneg_left fact (mul_nonneg (mul_nonneg (by norm_num) apr) (add_nonneg cp rpr))
      _ = _ := by ring
    have charged := mul_le_mul_of_nonneg_right bounded
      (show 0 ≤ (age : ℝ)+1 from add_nonneg (Nat.cast_nonneg _) zero_le_one)
    convert charged using 1 <;> dsimp only [A, R, wide, l] <;> ring

end AdaptiveRefresh.Main.Reduction

namespace AdaptiveRefresh.Main.Reduction

theorem expanderLogScale_bounds (m : ℕ) :
    logCapacity m ≤ 2 + ((max 2 m).log2 : ℝ) ∧
    2 + ((max 2 m).log2 : ℝ) ≤ 3 * logCapacity m := by
  let M := max 2 m
  have hM : 2 ≤ M := le_max_left _ _
  have hM₀ : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hM₁ : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have hPow : (M : ℝ) ≤ 2 ^ (M.log2 + 1) := by
    exact_mod_cast (show M ≤ 2 ^ (M.log2 + 1) by
      rw [Nat.log2_eq_log_two]
      exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) M).le)
  have hLog := Real.log_le_log hM₀ hPow
  rw [Real.log_pow] at hLog
  have hUpper := mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 1 by linarith [Real.log_two_lt_d9])
    (show 0 ≤ ((M.log2 + 1 : ℕ) : ℝ) by positivity)
  push_cast at hLog hUpper
  have hBits := capacity_bits_le_log m
  change 1 + Real.log (M : ℝ) ≤ 2 + (M.log2 : ℝ) ∧
    2 + (M.log2 : ℝ) ≤ 3 * (1 + Real.log (M : ℝ))
  change 1 + (M.log2 : ℝ) ≤ 2 * (1 + Real.log (M : ℝ)) at hBits
  constructor <;> linarith [Real.log_nonneg hM₁]

theorem phaseAccuracy_inv {D q : ℕ} (scale eps : ℝ) :
    (phaseAccuracy D q scale eps)⁻¹ = (D : ℝ) * scale ^ (8 + 2 * q) * eps⁻¹ := by
  rw [phaseAccuracy, inv_div, div_eq_mul_inv]

end AdaptiveRefresh.Main.Reduction

namespace AdaptiveRefresh.Main.Reduction

/-- Rewrite the child's inverse-accuracy factor into the outer logarithm
and the requested inverse relative accuracy. -/
theorem phaseAccuracy_inv_bound (D q m : ℕ) {eps : ℝ} (hEps : 0 < eps) :
    (phaseAccuracy D q (2 + ((max 2 m).log2 : ℝ)) eps)⁻¹ ≤
      ((D : ℝ) * 3 ^ (8 + 2 * q)) * logCapacity m ^ (8 + 2 * q) * eps⁻¹ := by
  rw [phaseAccuracy_inv]
  have hScale := (expanderLogScale_bounds m).2
  calc
    _ ≤ (D : ℝ) * (3 * logCapacity m) ^ (8 + 2 * q) * eps⁻¹ := by
      apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hEps.le)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hScale _) (by positivity)
    _ = _ := by rw [mul_pow]; ring

private theorem rescaledPhaseWork {C x l e etaInv a : ℝ} (p r j : ℕ)
    (hC : 0 ≤ C) (hx : 0 ≤ x) (hl : 0 ≤ l) (hEta : 0 ≤ etaInv)
    (hScale : etaInv ≤ a * l ^ j * e) :
    C * x * l ^ p * etaInv ^ r ≤ (C * a ^ r) * x * l ^ (p + j * r) * e ^ r := by
  calc
    _ ≤ C * x * l ^ p * (a * l ^ j * e) ^ r :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hEta hScale _) (by positivity)
    _ = _ := by rw [mul_pow, mul_pow, pow_add, pow_mul]; ring

noncomputable def expanderPhaseBounds (D q : ℕ) (B : ResourceBounds) : ResourceBounds :=
  let d := 8 + 2 * q
  let coeff : ℝ := (D : ℝ) * 3 ^ d
  { B with
    sizeConstant := B.sizeConstant * coeff ^ B.sizeAccuracyExponent
    initConstant := B.initConstant * coeff ^ B.initAccuracyExponent
    updateConstant := B.updateConstant * coeff ^ B.updateAccuracyExponent
    sizeLogExponent := B.sizeLogExponent + d * B.sizeAccuracyExponent
    initLogExponent := B.initLogExponent + d * B.initAccuracyExponent
    updateLogExponent := B.updateLogExponent + d * B.updateAccuracyExponent }

theorem expanderPhaseBounds_positive (D q : ℕ) (B : ResourceBounds)
    (hD : 0 < D) (hB : PositiveBounds B) : PositiveBounds (expanderPhaseBounds D q B) := by
  obtain ⟨hSize, hInit, hUpdate⟩ := hB
  have hCoeff : 0 < (D : ℝ) * 3 ^ (8 + 2 * q) := by positivity
  exact ⟨mul_pos hSize (pow_pos hCoeff _), mul_pos hInit (pow_pos hCoeff _),
    mul_pos hUpdate (pow_pos hCoeff _)⟩

theorem expanderPhaseBounds_cover (D q n m j : ℕ) (B : ResourceBounds) {eps : ℝ}
    (hD : 0 < D) (heps : 0 < eps) (hB : PositiveBounds B) :
    let eta := phaseAccuracy D q (2 + ((max 2 m).log2 : ℝ)) eps
    sizeBudget B n m eta ≤ sizeBudget (expanderPhaseBounds D q B) n m eps ∧
      initBudget B n m eta ≤ initBudget (expanderPhaseBounds D q B) n m eps ∧
      updateBudget B m j eta ≤ updateBudget (expanderPhaseBounds D q B) m j eps := by
  obtain ⟨hSize, hInit, hUpdate⟩ := hB
  have hEta : 0 ≤ (phaseAccuracy D q (2 + ((max 2 m).log2 : ℝ)) eps)⁻¹ := by
    rw [phaseAccuracy_inv]
    positivity
  have hl : 0 ≤ logCapacity m := by
    unfold logCapacity
    have hM : (1 : ℝ) ≤ (max 2 m : ℕ) := by exact_mod_cast (show 1 ≤ max 2 m by omega)
    linarith [Real.log_nonneg hM]
  have bound := phaseAccuracy_inv_bound D q m heps
  refine ⟨?_, ?_, ?_⟩
  · simpa only [sizeBudget, expanderPhaseBounds] using
      rescaledPhaseWork B.sizeLogExponent B.sizeAccuracyExponent (8 + 2 * q)
        hSize.le (Nat.cast_nonneg n) hl hEta bound
  · simpa only [initBudget, expanderPhaseBounds] using
      rescaledPhaseWork B.initLogExponent B.initAccuracyExponent (8 + 2 * q)
        hInit.le (show 0 ≤ (n : ℝ) + m + 1 by positivity) hl hEta bound
  · simpa only [updateBudget, expanderPhaseBounds] using
      rescaledPhaseWork B.updateLogExponent B.updateAccuracyExponent (8 + 2 * q)
        hUpdate.le (show 0 ≤ (j : ℝ) + 1 by positivity) hl hEta bound

end AdaptiveRefresh.Main.Reduction

namespace AdaptiveRefresh.Main.Reduction

/-- The two-sided phase assumptions make a single resource budget work
for every graph, every birth, and every strategy. The boot code's
finite length depends only on the chosen numerical parameters. -/
theorem expanderLoop_chooseBudget (D q K : ℕ) (confidence : ℝ) (hD : 0 < D) :
    ∃ B : ResourceBounds, PositiveBounds B ∧
      ∀ x : ExpanderLoopInput, x.D = D → x.q = q → x.strength = K → x.confidence = confidence →
        x.budget = B → (0 < x.eps) → x.eps < 1/2 → x.graph.length ≤ x.m →
        x.eta = phaseAccuracy D q (2 + ((max 2 x.m).log2 : ℝ)) x.eps →
        ∃ rates : ExpanderLoopRates x,
          let boot := 10 + (64 + 8 * x.bits + 26 * x.graph.length +
            (16 + ((expanderAccuracyForBootCode D q).length + (5*x.bits+10)))) + 11
          (boot : ℝ) + rates.init * ((x.n + x.graph.length + 1 : ℕ) : ℝ) ≤
            initBudget B x.n x.m x.eps := by
  obtain ⟨S, C, hS, hC, uniform⟩ := birthSampler_uniform_budgets K 1 confidence
  let c := max 1 C
  have cOne : 1 ≤ c := le_max_left _ _
  have cNonneg : 0 ≤ c := zero_le_one.trans cOne
  let routes := (expanderCoordinatorTargets D q K).length
  let registers := expanderRestartRegisters.length
  let bootWords := (expanderAccuracyForBootCode D q).length
  have routesNonneg : 0 ≤ (routes : ℝ) := Nat.cast_nonneg _
  have registersNonneg : 0 ≤ (registers : ℝ) := Nat.cast_nonneg _
  have bootNonneg : 0 ≤ (bootWords : ℝ) := Nat.cast_nonneg _
  let coeff : ℝ := 10^5 * (106+2*(routes : ℝ)) *
    (c+500+12*(registers : ℝ)+(bootWords : ℝ))
  let raw : ResourceBounds :=
    {sizeConstant := max 1 S, sizeLogExponent := 4, sizeAccuracyExponent := 2
     initConstant := coeff, initLogExponent := 10, initAccuracyExponent := 4
     updateConstant := coeff, updateLogExponent := 10, updateAccuracyExponent := 4}
  have coeffPos : 0 < coeff :=
    mul_pos (mul_pos (by norm_num) (by linarith only [routesNonneg]))
      (by linarith only [cNonneg, registersNonneg, bootNonneg])
  have rawPos : PositiveBounds raw := ⟨by dsimp [raw]; positivity, coeffPos, coeffPos⟩
  let B := expanderPhaseBounds D q raw
  refine ⟨B, expanderPhaseBounds_positive D q raw hD rawPos, ?_⟩
  intro x hXD hXq hK hConf budget hEps hSmall hCap hEta
  let l := logCapacity x.m
  have hn : (1 : ℝ) ≤ (max 2 x.m : ℕ) :=
    by exact_mod_cast (show 1 ≤ max 2 x.m by omega)
  have log : 1 ≤ l := by
    unfold l logCapacity
    linarith [Real.log_nonneg hn]
  have positiveD : (0 : ℝ) < D := by exact_mod_cast hD
  have eta : 0 < x.eta := by
    rw [hEta]
    unfold phaseAccuracy
    positivity
  have small : x.eta ≤ 1 := by
    rw [hEta]
    unfold phaseAccuracy
    have d : (1 : ℝ) ≤ D := by exact_mod_cast hD
    apply (div_le_one (by positivity)).2
    have base : (1 : ℝ) ≤ 2+((max 2 x.m).log2 : ℝ) := by
      linarith only [Nat.cast_nonneg (α:=ℝ) (max 2 x.m).log2]
    have scale : (1 : ℝ) ≤ (2+((max 2 x.m).log2 : ℝ)) ^ (8+2*q) := one_le_pow₀ base
    exact (show x.eps ≤ 1 by linarith).trans (one_le_mul_of_one_le_of_one_le d scale)
  have facts (birth : ℕ) (hb : birth ≤ x.m) (j : ℕ) :=
    uniform x.n x.m birth j (by simpa using max_le_max_left 2 hb) x.eta eta
  have logs := expanderCheckpointWork_log x.m
  have target (j : ℕ) := expanderPhaseBounds_cover D q x.n x.m j raw hD hEps rawPos
  have normalization : ∀ birth ≤ x.m, ∀ j,
      initBudget x.childBudget x.n birth x.eta ≤ c * (l^8*x.eta⁻¹^4)*((x.n+birth+1 : ℕ) : ℝ) ∧
      updateBudget x.childBudget birth j x.eta ≤ c * (l^8*x.eta⁻¹^4)*((j : ℝ)+1) := by
    intro b hb j
    obtain ⟨_, init, update⟩ := facts b hb j
    constructor
    · exact (by simpa only [ExpanderLoopInput.childBudget, ExpanderLoopInput.childStrength, ExpanderLoopInput.bits,
        hK, hConf, l, Nat.cast_add, Nat.cast_one,
        mul_assoc, mul_left_comm, mul_comm] using init :
          initBudget x.childBudget x.n b x.eta ≤ C * (l^8*x.eta⁻¹^4)*((x.n+b+1 : ℕ) : ℝ)).trans
        (by gcongr; exact le_max_right _ _)
    · exact (by simpa only [ExpanderLoopInput.childBudget, ExpanderLoopInput.childStrength, ExpanderLoopInput.bits,
        hK, hConf, l,
        mul_assoc, mul_left_comm, mul_comm] using update :
          updateBudget x.childBudget b j x.eta ≤ C * (l^8*x.eta⁻¹^4)*((j : ℝ)+1)).trans
        (by gcongr; exact le_max_right _ _)
  have global (j : ℕ) :
      coeff * (l^10 * x.eta⁻¹^4) * ((j : ℝ)+1) ≤ updateBudget B x.m j x.eps := by
    have cover := (target j).2.2
    change coeff * ((j : ℝ)+1) * l^10 *
      (phaseAccuracy D q (2 + ((max 2 x.m).log2 : ℝ)) x.eps)⁻¹^4 ≤ _ at cover
    rw [← hEta] at cover
    exact (show _ = coeff * ((j : ℝ)+1) * l^10 * x.eta⁻¹^4 by ring).le.trans cover
  have sizeSample : ∀ b ≤ x.m, sizeBudget x.childBudget x.n b x.eta ≤ sizeBudget x.budget x.n x.m x.eps := by
    intro b hb
    obtain ⟨size, _, _⟩ := facts b hb 0
    rw [budget]
    apply le_trans _ (target 0).1
    dsimp [sizeBudget, raw]
    apply le_trans _ (show S * (x.n : ℝ) * l^4*x.eta⁻¹^2 ≤ _ by rw [← hEta]; gcongr; exact le_max_right _ _)
    change sizeBudget x.childBudget x.n b x.eta ≤ S * (x.n : ℝ) * l^4*x.eta⁻¹^2
    simpa only [ExpanderLoopInput.childBudget, ExpanderLoopInput.childStrength, ExpanderLoopInput.bits, hK, hConf, l] using size
  have sizeExact : (x.n : ℝ) ≤ sizeBudget x.budget x.n x.m x.eps := by
    rw [budget]
    apply le_trans _ (target 0).1
    have inv : 1 ≤ x.eta⁻¹ := (one_le_inv₀ eta).mpr small
    dsimp [sizeBudget, raw]
    rw [← hEta]
    have growth : 1 ≤ l^4*x.eta⁻¹^2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ log) (one_le_pow₀ inv)
    have coeff : (1 : ℝ) ≤ max 1 S := le_max_left _ _
    calc
      (x.n : ℝ) = 1 * (x.n : ℝ) * 1 := by ring
      _ ≤ max 1 S * (x.n : ℝ) * (l^4*x.eta⁻¹^2) :=
        mul_le_mul (mul_le_mul_of_nonneg_right coeff (by positivity)) growth (by norm_num) (by positivity)
      _ = _ := by dsimp [l]; ring
  obtain ⟨rates, rate⟩ := expanderLoop_ratesOfUniform x c (le_max_left 1 C) hEps eta small log normalization
    sizeSample sizeExact (by
      intro j
      rw [budget]
      apply le_trans _ (global j)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [hXD, hXq, hK]
      dsimp only [coeff]
      have hHead : (0 : ℝ) ≤ 106+2*(expanderCoordinatorTargets D q K).length := by positivity
      have hn : (0 : ℝ) ≤ c+500+12*expanderRestartRegisters.length := by dsimp [c]; positivity
      calc
        _ = (106+2*(expanderCoordinatorTargets D q K).length) *
            (512*(c+500+12*expanderRestartRegisters.length)) := by ring
        _ ≤ (106+2*(expanderCoordinatorTargets D q K).length) *
            (10^5*(c+500+12*expanderRestartRegisters.length+(expanderAccuracyForBootCode D q).length)) := by
          apply mul_le_mul_of_nonneg_left _ hHead
          have len : 0 ≤ ((expanderAccuracyForBootCode D q).length : ℝ) := by positivity
          linarith
        _ = _ := by ring)
  refine ⟨rates, ?_⟩
  rw [rate]
  have init := (target 0).2.1
  have base : (x.graph.length : ℝ) ≤ x.m := by exact_mod_cast hCap
  let bootSteps := 10 + (64 + 8 * x.bits + 26 * x.graph.length +
      (16 + ((expanderAccuracyForBootCode D q).length + (5 * x.bits+10)))) + 11
  have boot : (bootSteps : ℝ) ≤
      (500+(expanderAccuracyForBootCode D q).length) * (((x.bits : ℝ)+2)^2) * ((x.n+x.m+1 : ℕ) : ℝ) := by
    let Q := ((x.bits : ℝ)+2)^2
    let dim : ℝ := (x.n : ℝ)+x.m+1
    have bNonneg : 0 ≤ (x.bits : ℝ) := Nat.cast_nonneg _
    have qOne : 1 ≤ Q := by dsimp only [Q]; nlinarith only [bNonneg, sq_nonneg (x.bits : ℝ)]
    have qBits : (x.bits : ℝ) ≤ Q := by dsimp only [Q]; nlinarith only [bNonneg, sq_nonneg (x.bits : ℝ)]
    have dimOne : 1 ≤ dim := by
      dsimp only [dim]
      linarith only [Nat.cast_nonneg (α:=ℝ) x.n, Nat.cast_nonneg (α:=ℝ) x.m]
    have dimLive : (x.graph.length : ℝ) ≤ dim := by
      dsimp only [dim]
      linarith only [base, Nat.cast_nonneg (α:=ℝ) x.n]
    have whenBits : Q ≤ Q*dim := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left dimOne (zero_le_one.trans qOne)
    have whenDim : dim ≤ Q*dim := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right qOne (zero_le_one.trans dimOne)
    have hOne : 1 ≤ Q*dim := qOne.trans whenBits
    have hBits := qBits.trans whenBits
    have hLive := dimLive.trans whenDim
    have words : (bootWords : ℝ) ≤ (bootWords : ℝ)*(Q*dim) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hOne bootNonneg
    have eq : (bootSteps : ℝ) = 111 + 13*(x.bits : ℝ) + 26*(x.graph.length : ℝ) + (bootWords : ℝ) := by
      dsimp only [bootSteps, bootWords]
      push_cast
      ring
    rw [eq]
    suffices 111 + 13*(x.bits : ℝ) + 26*(x.graph.length : ℝ) + (bootWords : ℝ) ≤
        (500+(bootWords : ℝ))*(Q*dim) by
      simpa only [bootWords, Q, dim, Nat.cast_add, Nat.cast_one, mul_assoc] using this
    linarith only [hOne, hBits, hLive, words]
  have globalInit : coeff * ((x.n : ℝ)+x.m+1) * l^10*x.eta⁻¹^4 ≤ initBudget B x.n x.m x.eps := by
    simpa only [B, raw, l, hEta, initBudget] using init
  have inv : 1 ≤ x.eta⁻¹ := (one_le_inv₀ eta).mpr small
  have growth : 1 ≤ l^8*x.eta⁻¹^4 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ log) (one_le_pow₀ inv)

  have growthBound : (((x.bits : ℝ)+2)^2) * (l^8*x.eta⁻¹^4) ≤ 16*(l^10*x.eta⁻¹^4) := by
    calc
      _ ≤ (16*l^2)*(l^8*x.eta⁻¹^4) := mul_le_mul_of_nonneg_right logs (by positivity)
      _ = _ := by ring
  let L : ℝ := (expanderAccuracyForBootCode D q).length
  let w : ℝ := l^10*x.eta⁻¹^4
  let size : ℝ := (x.n : ℝ)+x.m+1
  have wNonneg : 0 ≤ w := mul_nonneg (pow_nonneg (zero_le_one.trans log) _)
    (pow_nonneg (zero_le_one.trans inv) _)
  have sizeNonneg : 0 ≤ size := add_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) zero_le_one
  have LNonneg : 0 ≤ L := bootNonneg
  have bootLess : (bootSteps : ℝ) ≤ (500+L)*16*w*size := by
    have q : ((x.bits : ℝ)+2)^2 ≤ ((x.bits : ℝ)+2)^2*(l^8*x.eta⁻¹^4) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left growth (sq_nonneg ((x.bits : ℝ)+2))
    have b : ((x.bits : ℝ)+2)^2 ≤ 16*w := q.trans growthBound
    calc
      _ ≤ (500+L)*((x.bits : ℝ)+2)^2*size := by simpa only [size, L, Nat.cast_add, Nat.cast_one] using boot
      _ ≤ (500+L)*(16*w)*size := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left b (by linarith only [LNonneg])) sizeNonneg
      _ = _ := by ring
  have setupLess : (103*((x.bits : ℝ)+2)^2)*(2*c+33)*(l^8*x.eta⁻¹^4)*((x.n+x.graph.length+1 : ℕ) : ℝ) ≤
      103*(2*c+33)*16*w*size := by
    calc
      _ = (103*(2*c+33))*((((x.bits : ℝ)+2)^2)*(l^8*x.eta⁻¹^4))*((x.n+x.graph.length+1 : ℕ) : ℝ) := by ring
      _ ≤ (103*(2*c+33))*(16*w)*size := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left growthBound (by positivity)) _ (by positivity) (by positivity)
        dsimp only [size]
        push_cast
        linarith
      _ = _ := by ring
  apply le_trans (add_le_add bootLess setupLess)
  apply le_trans _ globalInit
  have coeffLarge : ((500+L)*16+103*(2*c+33)*16) ≤ coeff := by
    let d := c+500+12*(registers : ℝ)+(bootWords : ℝ)
    have hd : 0 ≤ d := by dsimp only [d]; linarith only [cNonneg, registersNonneg, bootNonneg]
    have head : (1 : ℝ) ≤ 106+2*(routes : ℝ) := by linarith only [routesNonneg]
    have core : (500+L)*16+103*(2*c+33)*16 ≤ 10^5*d := by
      change (500+(bootWords : ℝ))*16+103*(2*c+33)*16 ≤ 10^5*d
      dsimp only [d]
      linarith only [cNonneg, bootNonneg, registersNonneg]
    calc
      _ ≤ 10^5*d := core
      _ ≤ coeff := by
        dsimp only [coeff]
        exact mul_le_mul_of_nonneg_right
          (by simpa only [mul_one] using mul_le_mul_of_nonneg_left head (show (0:ℝ) ≤ 10^5 by norm_num)) hd
  calc
    _ = ((500+L)*16+103*(2*c+33)*16)*w*size := by ring
    _ ≤ coeff*w*size := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right coeffLarge wNonneg) sizeNonneg
    _ = _ := by dsimp [w, size]; ring

end AdaptiveRefresh.Main.Reduction

theorem solution : type_of% @AdaptiveRefresh.Main.Reduction.expanderLoop_chooseBudget :=
  @AdaptiveRefresh.Main.Reduction.expanderLoop_chooseBudget

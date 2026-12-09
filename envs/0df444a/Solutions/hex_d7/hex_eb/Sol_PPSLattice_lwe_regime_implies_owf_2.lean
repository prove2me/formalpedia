-- Prove2me | solution 2 for PPSLattice.lwe_regime_implies_owf
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T22:58:14.522408+00:00
-- url     : https://prove2.me/submissions/0e79ff02-19a2-4584-8766-1275c6deff93

import Theorems.hex_ce.hex_7b.Thm_PPADSIS_SubexpSIS_Sim_poly_of_polyTimeComputable
import Definitions.hex_8f.hex_25.Def_PPSLattice_lweSample
import Definitions.hex_8f.hex_96.Def_AvgPHETH_uniformDist
import Definitions.hex_3e.hex_33.Def_QAlgorithms_ClassicalStringComputability
import Mathlib
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_c3.hex_f7.Def_AvoidPlast_fixedBits
import Definitions.hex_58.hex_31.Def_PPSLattice_dGauss
import Definitions.hex_da.hex_69.Def_PPSLattice_iidVec
import Definitions.hex_0c.hex_a9.Def_PPSLattice_gadget
import Definitions.hex_92.hex_9f.Def_PPSLattice_gadgetInv
import Definitions.hex_c9.hex_42.Def_PPSLattice_HomEvalNand
import Definitions.hex_a4.hex_ba.Def_PPSLattice_encMat
import Definitions.hex_91.hex_1f.Def_BeyondDS_tup
import Definitions.hex_49.hex_6d.Def_PPSLattice_LWERegime
import Definitions.hex_91.hex_2f.Def_RestrictedDec_Adversary
import Definitions.hex_5d.hex_3f.Def_NoisyOWMPC_Negligible
import Definitions.hex_e0.hex_9c.Def_PPSLattice_OWFExists
import Definitions.hex_ab.hex_14.Def_PPSLattice_OWFInvProb
import Definitions.hex_3b.hex_11.Def_PPSLattice_LWEHard
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

section LWEPublicEntropy
set_option autoImplicit false

namespace PPSLattice

open scoped ENNReal

private theorem map_apply_at_of_injective {α β : Type} (f : α → β) (p : PMF α)
    (h : Function.Injective f) (a : α) :
    (p.map f) (f a) = p a := by
  classical
  rw [PMF.map_apply, tsum_eq_single a]
  · simp
  · intro b hb
    exact if_neg (fun he => hb (h he).symm)

theorem map_uniformOfFintype_equiv {α β : Type}
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (e : α ≃ β) :
    (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype β := by
  ext b
  obtain ⟨a, rfl⟩ := e.surjective b
  rw [map_apply_at_of_injective _ _ e.injective,
    PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply, Fintype.card_congr e]

theorem iidVec_uniformOfFintype {α : Type} [Fintype α] [Nonempty α] (n : ℕ) :
    iidVec (PMF.uniformOfFintype α) n = PMF.uniformOfFintype (Fin n → α) := by
  classical
  induction n with
  | zero =>
    ext w
    simp [iidVec, PMF.pure_apply, PMF.uniformOfFintype_apply, Subsingleton.elim w Fin.elim0]
  | succ n ih =>
    ext w
    rw [iidVec, PMF.bind_apply, tsum_eq_single (w 0)]
    · have hc : Function.Injective (Fin.cons (α := fun _ : Fin (n+1) => α) (w 0) : (Fin n → α) → Fin (n+1) → α) := by
        intro a b h
        simpa only [Fin.tail_cons] using congrArg Fin.tail h
      have hm :
          ((iidVec (PMF.uniformOfFintype α) n).map (Fin.cons (w 0))) w =
            iidVec (PMF.uniformOfFintype α) n (Fin.tail w) := by
        conv_lhs => rw [← Fin.cons_self_tail w]
        exact map_apply_at_of_injective _ _ hc _
      rw [hm, ih, PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply,
        PMF.uniformOfFintype_apply]
      simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, pow_succ]
      simp only [Nat.cast_mul, Nat.cast_pow]
      rw [ENNReal.mul_inv] <;> simp [mul_comm]
    · intro a ha
      have hz : ((iidVec (PMF.uniformOfFintype α) n).map (Fin.cons a)) w = 0 := by
        apply (PMF.apply_eq_zero_iff _ _).mpr
        intro hw
        obtain ⟨v, _, hv⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
        apply ha
        simpa only [Fin.cons_zero] using congrFun hv 0
      rw [hz, mul_zero]

theorem uniformZq_is_uniform (q : ℕ) [NeZero q] :
    uniformZq q = PMF.uniformOfFintype (ZMod q) := by
  classical
  have hn : (Finset.range q).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero (NeZero.ne q))⟩
  ext a
  rw [uniformZq, MinSumClust.unifOr, dif_pos hn, PMF.map_apply,
    tsum_eq_single a.val]
  · simp [PMF.uniformOfFinset_apply, ZMod.val_lt a,
      PMF.uniformOfFintype_apply, ZMod.card]
  · intro b hb
    by_cases h : b < q
    · apply if_neg
      intro he
      apply hb
      rw [he, ZMod.val_natCast_of_lt h]
    · simp [PMF.uniformOfFinset_apply, h]

theorem uniformMat_is_uniform (q n m : ℕ) [NeZero q] :
    uniformMat q n m = PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod q)) := by
  unfold uniformMat
  rw [uniformZq_is_uniform, iidVec_uniformOfFintype, iidVec_uniformOfFintype]
  exact map_uniformOfFintype_equiv Matrix.of

/-- Both LWE worlds have the independent uniform public-matrix marginal. -/
theorem lweSample_matrix_marginal (q n m : ℕ) (χ : ℝ) (real : Bool) :
    (lweSample q n m χ real).map Prod.fst = uniformMat q n m := by
  unfold lweSample
  rw [PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def]
  rw [show (fun A : Matrix (Fin n) (Fin m) (ZMod q) =>
      (if real then
        (iidVec (uniformZq q) n).bind (fun s =>
          (iidVec (dGaussZq q χ) m).map (fun e j => (∑ i, s i * A i j) + e j))
        else iidVec (uniformZq q) m).map (fun _ => A)) = PMF.pure by
    funext A
    exact PMF.map_const _ A]
  exact PMF.bind_pure _

/-- The image event for a deterministic $k$-coin sampler has probability
one under the sampler and probability at most $2^k/q^{nm}$ under the LWE
public-matrix marginal, in either world. -/
theorem lwe_public_matrix_coin_bound (q n m k : ℕ) [NeZero q]
    (χ : ℝ) (real : Bool) (f : (Fin k → Bool) → Matrix (Fin n) (Fin m) (ZMod q)) :
    ((PMF.uniformOfFintype (Fin k → Bool)).map f).toOuterMeasure (Set.range f) = 1 ∧
      ((lweSample q n m χ real).map Prod.fst).toOuterMeasure (Set.range f) ≤
        (2 ^ k : ℝ≥0∞) / (q : ℝ≥0∞) ^ (n*m) := by
  classical
  constructor
  · apply (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr
    rw [PMF.support_map]
    exact Set.image_subset_range _ _
  · rw [lweSample_matrix_marginal, uniformMat_is_uniform]
    rw [PMF.toOuterMeasure_uniformOfFintype_apply]
    have hMat :
        Fintype.card (Matrix (Fin n) (Fin m) (ZMod q)) = q^(n*m) := by
      rw [← Fintype.card_congr Matrix.of]
      simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
      rw [← pow_mul, Nat.mul_comm]
    rw [hMat, Nat.cast_pow]
    apply ENNReal.div_le_div_right
    have h := Fintype.card_range_le f
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
    exact_mod_cast h

end PPSLattice
end LWEPublicEntropy

section LWEFairCoinBlocks
set_option autoImplicit false

namespace PPSLattice

open QAlgorithms.Complexity

theorem uniformDist_support_length (n : ℕ) {xs : Str} (hx : xs ∈ (AvgPHETH.uniformDist n).support) :
    xs.length = n := by
  obtain ⟨a, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
  simp

theorem uniformDist_zero : AvgPHETH.uniformDist 0 = PMF.pure [] := by
  unfold AvgPHETH.uniformDist
  rw [← iidVec_uniformOfFintype, iidVec, PMF.pure_map]
  rfl

theorem uniformDist_succ (n : ℕ) :
    AvgPHETH.uniformDist (n+1) =
      (PMF.uniformOfFintype Bool).bind fun b => (AvgPHETH.uniformDist n).map (List.cons b) := by
  unfold AvgPHETH.uniformDist
  rw [← iidVec_uniformOfFintype (α:=Bool) (n+1), iidVec, PMF.map_bind]
  congr 1
  funext b
  rw [PMF.map_comp, PMF.map_comp, iidVec_uniformOfFintype]
  congr 1
  funext v
  simp [List.ofFn_succ]

/-- Concatenation of independent fair tapes is uniform on the sum of their lengths. -/
theorem uniformDist_append (m n : ℕ) :
    (AvgPHETH.uniformDist m).bind (fun a => (AvgPHETH.uniformDist n).map (a ++ ·)) =
      AvgPHETH.uniformDist (m+n) := by
  induction m with
  | zero =>
    simp only [uniformDist_zero, Nat.zero_add, PMF.pure_bind, List.nil_append]
    exact PMF.map_id _
  | succ m ih =>
    rw [uniformDist_succ, PMF.bind_bind, Nat.succ_add, uniformDist_succ]
    congr 1
    funext c
    rw [PMF.bind_map, ← ih, PMF.map_bind]
    congr 1
    funext xs
    rw [PMF.map_comp]
    rfl

/-- Taking a prefix of a longer fair tape gives exactly the shorter fair-tape law. -/
theorem uniformDist_take (m n : ℕ) (hm : m ≤ n) :
    (AvgPHETH.uniformDist n).map (List.take m) = AvgPHETH.uniformDist m := by
  induction m generalizing n with
  | zero =>
    change (AvgPHETH.uniformDist n).map (Function.const Str []) = AvgPHETH.uniformDist 0
    rw [PMF.map_const, uniformDist_zero]
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [uniformDist_succ, uniformDist_succ, PMF.map_bind]
      congr 1
      funext b
      rw [PMF.map_comp, ← ih n (by omega), PMF.map_comp]
      rfl

private theorem pmf_bind_congr_support {α β : Type}
    (p : PMF α) {f g : α → PMF β} (h : ∀ a ∈ p.support, f a = g a) :
    p.bind f = p.bind g := by
  ext b
  rw [PMF.bind_apply, PMF.bind_apply]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [(PMF.apply_eq_zero_iff _ _).mpr ha, zero_mul, zero_mul]

/-- Split a tape into fixed-size blocks and run one deterministic sampler on
each block, in increasing block order. -/
def sampleFairChunks {α : Type} (g : Str → α) (k : ℕ) : (m : ℕ) → Str → (Fin m → α)
  | 0, _ => Fin.elim0
  | m+1, bits => Fin.cons (g (bits.take k)) (sampleFairChunks g k m (bits.drop k))

/-- A single tape of k*m fair bits provides exactly m independent k-bit
inputs to the deterministic sampler. -/
theorem sampleFairChunks_law {α : Type} (g : Str → α) (k m : ℕ) :
    (AvgPHETH.uniformDist (k*m)).map (sampleFairChunks g k m) =
      iidVec ((AvgPHETH.uniformDist k).map g) m := by
  induction m with
  | zero => simp [sampleFairChunks,iidVec,uniformDist_zero,PMF.pure_map]
  | succ m ih =>
    rw [Nat.mul_succ, Nat.add_comm (k*m) k, ← uniformDist_append, PMF.map_bind, iidVec, PMF.bind_map]
    apply pmf_bind_congr_support
    intro a ha
    have hlen := uniformDist_support_length k ha
    rw [PMF.map_comp, ← ih]
    simp only [Function.comp_apply, PMF.map_comp]
    congr 1
    funext b
    change Fin.cons (α:=fun _ : Fin (m+1) => α) (g ((a++b).take k))
      (sampleFairChunks g k m ((a++b).drop k)) =
      Fin.cons (α:=fun _ : Fin (m+1) => α) (g a) (sampleFairChunks g k m b)
    rw [List.take_left' hlen, List.drop_left' hlen]

end PPSLattice
end LWEFairCoinBlocks

section LWEGaussianWeights
set_option autoImplicit false

namespace PPSLattice

open scoped BigOperators

/-- The exact rational Taylor approximation of the exponential. -/
def rationalTaylor (x : ℚ) (N : ℕ) : ℚ :=
  ∑ i ∈ Finset.range N, x^i / (i.factorial : ℚ)

private theorem two_pow_le_factorial_succ (n : ℕ) : 2^n ≤ (n+1).factorial := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ, Nat.factorial_succ]
    calc
      _ ≤ (n+1).factorial * 2 := Nat.mul_le_mul_right _ ih
      _ ≤ (n+1).factorial * (n+2) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := Nat.mul_comm _ _

private theorem rationalTaylor_error (x : ℚ) (r : ℕ) (hx : |(x : ℝ)| ≤ 1) :
    |Real.exp (x : ℝ) - (rationalTaylor x (r+2) : ℝ)| ≤ ((2 : ℝ)⁻¹)^r := by
  let n := r+2
  have hn : 0 < n := by omega
  have h2 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast h2
  have hfac : 0 < (n.factorial : ℝ) := by positivity
  have hmain := Real.exp_bound hx hn
  have hcast : (rationalTaylor x n : ℝ) =
      ∑ i ∈ Finset.range n, (x : ℝ)^i / (i.factorial : ℝ) := by
    unfold rationalTaylor
    push_cast
    rfl
  rw [hcast]
  refine hmain.trans ?_
  have hb : (↑(n+1) : ℝ) / ((n.factorial : ℝ)*n) ≤ 2 / (n.factorial : ℝ) := by
    apply (div_le_div_iff₀ (by positivity) hfac).mpr
    have hn' := mul_le_mul_of_nonneg_right (show (n : ℝ)+1 ≤ 2*n by linarith) hfac.le
    push_cast
    linarith [hn', show 2 * ((n.factorial : ℝ) * n) = (2*n)*(n.factorial : ℝ) by ring]
  have hfac2 : (2 : ℝ)^(r+1) ≤ (n.factorial : ℝ) := by
    exact_mod_cast two_pow_le_factorial_succ (r+1)
  calc
    _ ≤ ((n.succ : ℕ) : ℝ) / ((n.factorial : ℝ)*n) :=
      mul_le_of_le_one_left (by positivity) (pow_le_one₀ (abs_nonneg _) hx)
    _ ≤ 2 / (n.factorial : ℝ) := hb
    _ ≤ 2 / (2 : ℝ)^(r+1) := div_le_div_of_nonneg_left (by positivity) (by positivity) hfac2
    _ = ((2 : ℝ)⁻¹)^r := by
      rw [pow_succ, inv_pow]
      field_simp

def ratClamp (x : ℚ) : ℚ := max 0 (min 1 x)

private theorem ratClamp_cast (x : ℚ) :
    (ratClamp x : ℝ) = max 0 (min 1 (x : ℝ)) := by
  have hc : Monotone (fun y : ℚ => (y : ℝ)) := fun a b h => by change (a : ℝ) ≤ (b : ℝ); exact_mod_cast h
  simp [ratClamp, hc.map_max, hc.map_min]

private theorem clamp_distance {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |u - max 0 (min 1 v)| ≤ |u - v| := by
  by_cases h0 : v < 0
  · have h1 : v ≤ 1 := by linarith
    simp only [min_eq_right h1, max_eq_left h0.le, sub_zero,
      abs_of_nonneg hu0, abs_of_nonneg (sub_nonneg.mpr (h0.le.trans hu0))]
    linarith
  · by_cases h1 : 1 < v
    · simp only [min_eq_left h1.le, max_eq_right (by norm_num : (0:ℝ) ≤ 1),
        abs_of_nonpos (sub_nonpos.mpr hu1), abs_of_nonpos (sub_nonpos.mpr (hu1.trans h1.le))]
      linarith
    · simp [min_eq_right (le_of_not_gt h1), max_eq_right (le_of_not_gt h0)]

/-- Evaluate a rational approximation to $\exp(-x)$ by Taylor approximation
on $[-1,0]$, clamping to $[0,1]$, and a positive integer power. The scale
$L$ is a public upper bound on $x$. -/
def rationalExpNegative (x : ℚ) (L r : ℕ) : ℚ :=
  (ratClamp (rationalTaylor (-x / (L : ℚ)) (r+L+2)))^L

theorem rationalExpNegative_unit (x : ℚ) (L r : ℕ) :
    0 ≤ rationalExpNegative x L r ∧ rationalExpNegative x L r ≤ 1 := by
  unfold rationalExpNegative
  refine ⟨pow_nonneg (le_max_left _ _) _, pow_le_one₀ (le_max_left _ _) ?_⟩
  exact max_le (by norm_num) (min_le_left _ _)

/-- The rational approximation has the requested absolute dyadic error. -/
theorem rationalExpNegative_error (x : ℚ) (L r : ℕ) (hL : 0 < L)
    (hx0 : 0 ≤ x) (hxL : x ≤ (L : ℚ)) :
    |Real.exp (-(x : ℝ)) - (rationalExpNegative x L r : ℝ)| ≤ ((2 : ℝ)⁻¹)^r := by
  let y := -x / (L : ℚ)
  let a := Real.exp (y : ℝ)
  let b := (ratClamp (rationalTaylor y (r+L+2)) : ℝ)
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hx0R : (0 : ℝ) ≤ x := by exact_mod_cast hx0
  have hy : (y : ℝ) = -(x : ℝ)/(L : ℝ) := by simp [y]
  have hy0 : (y : ℝ) ≤ 0 := by rw [hy]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hLR.le
  have hy1 : -(1 : ℝ) ≤ (y : ℝ) := by
    rw [hy]
    apply (le_div_iff₀ hLR).mpr
    have hxLR : (x : ℝ) ≤ L := by exact_mod_cast hxL
    linarith
  have ha0 : 0 ≤ a := (Real.exp_pos _).le
  have ha1 : a ≤ 1 := Real.exp_le_one_iff.mpr hy0
  have hbCast : b = max 0 (min 1 (rationalTaylor y (r+L+2) : ℝ)) := ratClamp_cast _
  have hb0 : 0 ≤ b := hbCast ▸ le_max_left _ _
  have hb1 : b ≤ 1 := hbCast ▸ max_le (by norm_num) (min_le_left _ _)
  have hbase : |a-b| ≤ ((2 : ℝ)⁻¹)^(r+L) := by
    rw [hbCast]
    exact (clamp_distance ha0 ha1).trans (rationalTaylor_error y (r+L) (abs_le.mpr ⟨hy1,by linarith⟩))
  have haPow : Real.exp (-(x : ℝ)) = a^L := by
    dsimp [a]
    rw [← Real.exp_nat_mul, hy]
    congr 1
    field_simp
  have hbPow : (rationalExpNegative x L r : ℝ) = b^L := by
    simp [rationalExpNegative, b, y]
  rw [haPow, hbPow]
  have hmax : max |a| |b| ≤ 1 := by simpa [abs_of_nonneg ha0, abs_of_nonneg hb0] using max_le ha1 hb1
  have hmaxPow : (max |a| |b|)^(L-1) ≤ 1 := pow_le_one₀ ((abs_nonneg a).trans (le_max_left _ _)) hmax
  have hLPow : (L : ℝ) ≤ (2 : ℝ)^L := by exact_mod_cast (Nat.lt_two_pow_self (n := L)).le
  have hRatio : ((2 : ℝ)⁻¹)^L*(L : ℝ) ≤ 1 := by
    rw [inv_pow, inv_mul_eq_div]
    exact (div_le_one₀ (by positivity)).mpr hLPow
  calc
    _ ≤ |a-b| * (L : ℝ) * (max |a| |b|)^(L-1) := abs_pow_sub_pow_le ..
    _ ≤ |a-b| * (L : ℝ) := mul_le_of_le_one_right (by positivity) hmaxPow
    _ ≤ ((2 : ℝ)⁻¹)^(r+L) * (L : ℝ) := mul_le_mul_of_nonneg_right hbase (by positivity)
    _ = ((2 : ℝ)⁻¹)^r * (((2 : ℝ)⁻¹)^L * L) := by rw [pow_add, mul_assoc]
    _ ≤ ((2 : ℝ)⁻¹)^r := mul_le_of_le_one_right (by positivity) hRatio

end PPSLattice
end LWEGaussianWeights

section ResidueBitCodec
set_option autoImplicit false

namespace PPSLattice

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

theorem clog_two_eq_size_pred (q : ℕ) : Nat.clog 2 q = (q - 1).size := by
  by_cases hq : q = 0
  · simp [hq]
  · apply le_antisymm
    · apply (Nat.clog_le_iff_le_pow (by decide)).mpr
      have h := Nat.lt_size_self (q - 1)
      omega
    · apply Nat.size_le.mpr
      have h := Nat.le_pow_clog (show 1 < 2 by decide) q
      omega

theorem poly_binaryDigits : Poly (Nat.bits : ℕ → List Bool) :=
  ⟨PolyProgram.natAsList⟩

theorem poly_wordValue : Poly (Word.value : List Bool → ℕ) :=
  ⟨BooleanLists.valueProgram⟩

theorem poly_testBit : Poly (fun x : ℕ × ℕ => x.1.testBit x.2) := by
  have h : Poly (fun x : ℕ × ℕ => (x.1.bits[x.2]?).getD false) := by
    exact Poly.list_getD_comp false (Poly.comp poly_binaryDigits Poly.fst) Poly.snd
  exact ⟨h.program.congr _ (fun x => by rw [Nat.testBit_eq_inth, List.getI_eq_getElem?_getD]; rfl)⟩

/-- The fixed-width little-endian encoding of residues has a uniform
polynomial-time binary-machine implementation. -/
theorem poly_residueBits : Poly (fun x : ℕ × ℕ => AvoidPlast.fixedBits (Nat.clog 2 x.1) x.2) := by
  let code : ℕ × ℕ → List Bool := fun x =>
    (List.range (x.1 - 1).bits.length).map (x.2.testBit)
  have h : Poly code := by
    unfold code
    have hbit : Poly (fun x : (ℕ × ℕ) × ℕ => x.1.2.testBit x.2) :=
      Poly.comp (f := fun a : ℕ × ℕ => a.1.testBit a.2)
        (g := fun x : (ℕ × ℕ) × ℕ => (x.1.2, x.2)) poly_testBit (by fun_prop)
    have hbs : Poly (fun x : ℕ × ℕ => (x.1 - 1).bits) :=
      Poly.comp (f := Nat.bits) (g := fun x : ℕ × ℕ => x.1 - 1)
        poly_binaryDigits (by fun_prop)
    have hi : Poly (fun x : ℕ × ℕ => List.range (x.1 - 1).bits.length) :=
      Poly.comp (f := fun xs : List Bool => List.range xs.length) Poly.list_indices hbs
    exact Poly.list_map hbit hi
  exact ⟨h.program.congr _ (fun x => by simp [code, AvoidPlast.fixedBits, clog_two_eq_size_pred,
    Nat.size_eq_bits_len])⟩

theorem wordValue_testBit (xs : List Bool) (i : ℕ) :
    (Word.value xs).testBit i = xs[i]?.getD false := by
  induction xs generalizing i with
  | nil => simp
  | cons b xs ih =>
    have hvalue : Word.value (b :: xs) = Nat.bit b (Word.value xs) := by
      rw [Word.value_cons, Nat.bit_val]
      omega
    rw [hvalue]
    cases i with
    | zero => simp
    | succ i => simp [Nat.testBit_bit_succ, ih]

/-- Decoding a fixed-width bit string recovers the original number whenever
it fits in the encoded width. -/
theorem wordValue_fixedBits (w v : ℕ) (hfit : v < 2 ^ w) :
    Word.value (AvoidPlast.fixedBits w v) = v := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [wordValue_testBit]
  by_cases hi : i < w
  · simp [AvoidPlast.fixedBits, hi]
  · have hlt : v < 2 ^ i := hfit.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    simp [AvoidPlast.fixedBits, hi, Nat.testBit_eq_false_of_lt hlt]

end PPSLattice
end ResidueBitCodec

section LWEGaussianWeightMachine
set_option autoImplicit false

namespace PPSLattice

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

abbrev Clock := List Bool

private theorem poly_rationalProd : Poly (List.prod : List ℚ → ℚ) := ⟨PolyProgram.ratProd⟩

private theorem poly_rationalSum : Poly (List.sum : List ℚ → ℚ) := ⟨PolyProgram.ratSum⟩

private theorem poly_clockTake : Poly (fun p : Clock × ℕ => p.1.take p.2) :=
  ⟨PolyProgram.listTake encodeBool false⟩

private theorem poly_ratPowClock : Poly (fun p : ℚ × Clock => p.1 ^ p.2.length) := by
  have hMap : Poly (fun p : ℚ × Clock => p.2.map fun _ => p.1) :=
    Poly.list_map (show Poly (fun p : (ℚ × Clock) × Bool => p.1.1) by fun_prop) Poly.snd
  refine ⟨(Poly.comp (f := List.prod) poly_rationalProd hMap).program.congr _ ?_⟩
  intro p
  induction p.2 with
  | nil => simp
  | cons _ bs ih => simpa [List.prod_cons, pow_succ', List.length_cons] using congrArg (p.1 * ·) ih

private theorem map_range_eq_ofFn {α : Type} (n : ℕ) (f : ℕ → α) :
    (List.range n).map f = List.ofFn fun i : Fin n => f i := by
  apply List.ext_getElem <;> simp

private theorem poly_ratFactorialClock : Poly (fun p : Clock => (p.length.factorial : ℚ)) := by
  have hFactors : Poly (fun p : Clock => (List.range p.length).map fun i => ((i+1 : ℕ) : ℚ)) := by
    apply Poly.list_map _ (show Poly (fun p : Clock => List.range p.length) from Poly.list_indices)
    fun_prop
  refine ⟨(Poly.comp (f := List.prod) poly_rationalProd hFactors).program.congr _ ?_⟩
  intro p
  rw [map_range_eq_ofFn, Fin.prod_ofFn]
  have h := Fin.prod_univ_eq_prod_range (fun i : ℕ => ((i+1 : ℕ) : ℚ)) p.length
  rw [h, ← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]

private def rationalTaylorTerm (p : (ℚ × Clock) × ℕ) : ℚ :=
  let pre :=  p.1.2.take p.2
  p.1.1 ^ pre.length / (pre.length.factorial : ℚ)

private theorem poly_rationalTaylorTerm : Poly rationalTaylorTerm := by
  have hPre : Poly (fun p : (ℚ × Clock) × ℕ => p.1.2.take p.2) :=
    Poly.comp (f := fun p : Clock × ℕ => p.1.take p.2)
      (g := fun p : (ℚ × Clock) × ℕ => (p.1.2, p.2)) poly_clockTake (by fun_prop)
  have hFact : Poly (fun p : (ℚ × Clock) × ℕ => ((p.1.2.take p.2).length.factorial : ℚ)) :=
    Poly.comp (f := fun p : Clock => (p.length.factorial : ℚ)) poly_ratFactorialClock hPre
  have hPow : Poly (fun p : (ℚ × Clock) × ℕ => p.1.1 ^ (p.1.2.take p.2).length) :=
    Poly.comp (f := fun p : ℚ × Clock => p.1 ^ p.2.length) poly_ratPowClock
      (Poly.pair (by fun_prop) hPre)
  exact Poly.comp (f := fun p : ℚ × ℚ => p.1 / p.2) Poly.rat_div (Poly.pair hPow hFact)

private theorem poly_rationalTaylorClock : Poly (fun p : ℚ × Clock => rationalTaylor p.1 p.2.length) := by
  have hi : Poly (fun p : ℚ × Clock => List.range p.2.length) :=
    Poly.comp (f := fun p : Clock => List.range p.length) Poly.list_indices Poly.snd
  have hw : Poly (fun p : ℚ × Clock =>
      (List.range p.2.length).map (fun i => rationalTaylorTerm (p,i))) :=
    Poly.list_map poly_rationalTaylorTerm hi
  refine ⟨(Poly.comp (f := List.sum) poly_rationalSum hw).program.congr _ ?_⟩
  intro p
  rw [map_range_eq_ofFn, Fin.sum_ofFn]
  unfold rationalTaylor
  rw [← Fin.sum_univ_eq_sum_range
    (fun i : ℕ => p.1 ^ i / (i.factorial : ℚ)) p.2.length]
  apply Finset.sum_congr rfl
  intro i _
  have hi : (p.2.take i.val).length = i.val := by
    simp
  change p.1 ^ (p.2.take i.val).length / ((p.2.take i.val).length.factorial : ℚ) = _
  rw [hi]

private theorem poly_ratClamp : Poly ratClamp := by
  unfold ratClamp
  have hlo : Poly (fun x : ℚ => min 1 x) := by
    have he : (fun x : ℚ => min 1 x) = (fun x : ℚ => if x ≤ 1 then x else 1) := by
      funext x
      by_cases h : x ≤ 1
      · simp [min_eq_right h, h]
      · simp [min_eq_left (le_of_not_ge h), h]
    rw [he]
    exact Poly.ite_prop (by fun_prop) Poly.identity (Automatic.Poly.const (1 : ℚ))
  have hhi : Poly (fun x : ℚ => max 0 x) := by
    have he : (fun x : ℚ => max 0 x) = (fun x : ℚ => if 0 ≤ x then x else 0) := by
      funext x
      by_cases h : 0 ≤ x
      · simp [max_eq_right h, h]
      · simp [max_eq_left (le_of_not_ge h), h]
    rw [he]
    exact Poly.ite_prop (by fun_prop) Poly.identity (Automatic.Poly.const (0 : ℚ))
  exact Poly.comp (f := fun x : ℚ => max 0 x) hhi hlo

/-- The rational approximation, with scale and precision supplied as lengths
of unary clocks, has a stock Boolean-stack polynomial-time implementation. -/
theorem rationalExpNegative_clock_poly :
    Poly (fun p : ℚ × Clock × Clock => rationalExpNegative p.1 p.2.1.length p.2.2.length) := by
  let fullClock : ℚ × Clock × Clock → Clock := fun p => p.2.2 ++ p.2.1 ++ [false,false]
  have hc : Poly fullClock := by unfold fullClock; fun_prop
  have harg : Poly (fun p : ℚ × Clock × Clock => -p.1 / (p.2.1.length : ℚ)) := by fun_prop
  have ht := Poly.comp (f := fun p : ℚ × Clock => rationalTaylor p.1 p.2.length)
    poly_rationalTaylorClock (Poly.pair harg hc)
  have hcl := Poly.comp (f := ratClamp) poly_ratClamp ht
  have hp := Poly.comp (f := fun p : ℚ × Clock => p.1 ^ p.2.length)
    poly_ratPowClock (Poly.pair hcl (show Poly (fun p : ℚ × Clock × Clock => p.2.1) by fun_prop))
  exact ⟨hp.program.congr _ (fun p => by simp [rationalExpNegative, fullClock, Nat.add_assoc])⟩

end PPSLattice
end LWEGaussianWeightMachine

section BinaryModularArithmetic
set_option autoImplicit false

open OAI.MetricKMedian.Binary.Automatic
open OAI.MetricKMedian.Binary

namespace PPSLattice

/-- Binary modular reduction has a uniform polynomial-time implementation. -/
@[fun_prop] theorem poly_mod : Poly (fun x : ℕ × ℕ => x.1 % x.2) :=
  ⟨PolyProgram.natMod⟩

/-- Binary modular addition in the order modulus, left operand, right operand. -/
theorem poly_mod_add : Poly (fun x : ℕ × ℕ × ℕ => (x.2.1 + x.2.2) % x.1) := by
  fun_prop

/-- Binary modular multiplication in the order modulus, left operand, right operand. -/
theorem poly_mod_mul : Poly (fun x : ℕ × ℕ × ℕ => (x.2.1 * x.2.2) % x.1) := by
  fun_prop

/-- Binary modular subtraction for residue inputs smaller than the modulus. -/
theorem poly_mod_sub : Poly (fun x : ℕ × ℕ × ℕ => (x.2.1 + x.1 - x.2.2) % x.1) := by
  fun_prop

end PPSLattice
end BinaryModularArithmetic

section LWEIntegerWeightMachine
set_option autoImplicit false

namespace PPSLattice

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

private def floorMagnitude (x : ℚ) : ℕ := x.num.natAbs / x.den

private theorem poly_floorMagnitude : Poly floorMagnitude := by
  have hnum : Poly (fun x : ℚ => x.num.natAbs) :=
    ⟨PolyProgram.ratNum.comp PolyProgram.intAbs⟩
  have hden : Poly (fun x : ℚ => x.den) := ⟨PolyProgram.ratDen⟩
  exact Poly.comp (f := fun p : ℕ × ℕ => p.1 / p.2)
    ⟨PolyProgram.natDiv⟩ (Poly.pair hnum hden)

private theorem floorMagnitude_nonnegative_spec (x : ℚ) (hx : 0 ≤ x) :
    (floorMagnitude x : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) < (floorMagnitude x : ℝ)+1 := by
  have hnum : 0 ≤ x.num := Rat.num_nonneg.mpr hx
  have hden : (0 : ℝ) < x.den := by positivity
  have heq : (x : ℝ) = (x.num.natAbs : ℝ)/(x.den : ℝ) := by
    have hq : x = (x.num.natAbs : ℚ)/(x.den : ℚ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum, Rat.num_div_den]
    have hqR := congrArg (fun y : ℚ => (y : ℝ)) hq
    push_cast at hqR
    exact hqR
  rw [heq]
  constructor
  · apply (le_div_iff₀ hden).mpr
    exact_mod_cast Nat.div_mul_le_self x.num.natAbs x.den
  · apply (div_lt_iff₀ hden).mpr
    have hl : x.num.natAbs < (x.num.natAbs / x.den + 1) * x.den := by
      exact (Nat.div_lt_iff_lt_mul (Rat.den_pos _)).1 (by omega)
    exact_mod_cast hl

private theorem poly_powTwoClock : Poly (fun xs : Clock => 2^xs.length) := by
  have hMap : Poly (fun xs : Clock => xs.map fun _ => false) := by
    apply Poly.list_map _ Poly.identity
    fun_prop
  have hAppend : Poly (fun xs : Clock => (xs.map fun _ => false) ++ [true]) :=
    Poly.comp (f := fun p : Clock × Clock => p.1 ++ p.2) Poly.list_append
      (Poly.pair hMap (Automatic.Poly.const ([true] : Clock)))
  refine ⟨(Poly.comp (f := Word.value) poly_wordValue hAppend).program.congr _ ?_⟩
  intro xs
  have hz : Word.value (xs.map fun _ => false) = 0 := (Word.value_zero _).2 (by simp)
  rw [Word.value_append, hz]
  simp

/-- A nonnegative integer weight obtained by rounding the rational approximation
to $\exp(-x)$ at the requested dyadic precision. -/
def integerExpNegative (x : ℚ) (L r : ℕ) : ℕ :=
  floorMagnitude ((2 : ℚ)^r * rationalExpNegative x L r)

theorem integerExpNegative_clock_poly :
    Poly (fun p : ℚ × Clock × Clock => integerExpNegative p.1 p.2.1.length p.2.2.length) := by
  have hscaleN : Poly (fun p : ℚ × Clock × Clock => 2^p.2.2.length) :=
    Poly.comp (f := fun xs : Clock => 2^xs.length) poly_powTwoClock (by fun_prop)
  have hscale := Poly.comp (f := fun n : ℕ => (n : ℚ)) Poly.rat_ofNat hscaleN
  have ht := Poly.comp (f := fun p : ℚ × ℚ => p.1 * p.2) Poly.rat_mul
    (Poly.pair hscale rationalExpNegative_clock_poly)
  exact ⟨(Poly.comp (f := floorMagnitude) poly_floorMagnitude ht).program.congr _ (by
    intro p
    simp [integerExpNegative])⟩

theorem integerExpNegative_scaled_error (x : ℚ) (L r : ℕ) (hL : 0 < L)
    (hx0 : 0 ≤ x) (hxL : x ≤ (L : ℚ)) :
    |Real.exp (-(x : ℝ)) - (integerExpNegative x L r : ℝ)/(2 : ℝ)^r| ≤
      2 * ((2 : ℝ)⁻¹)^r := by
  let b := rationalExpNegative x L r
  have h0 := (rationalExpNegative_unit x L r).1
  have hp : 0 < (2 : ℝ)^r := by positivity
  obtain ⟨hl, hu⟩ := floorMagnitude_nonnegative_spec ((2 : ℚ)^r * b) (by
    exact mul_nonneg (by positivity) h0)
  change (integerExpNegative x L r : ℝ) ≤ (_ : ℚ) at hl
  change (_ : ℚ) < (integerExpNegative x L r : ℝ) + 1 at hu
  push_cast at hl hu
  have hf1 : (integerExpNegative x L r : ℝ)/(2 : ℝ)^r ≤ (b : ℝ) := by
    apply (div_le_iff₀ hp).mpr
    simpa [mul_comm] using hl
  have hf2 : |(b : ℝ) - (integerExpNegative x L r : ℝ)/(2 : ℝ)^r| ≤ ((2 : ℝ)⁻¹)^r := by
    rw [abs_of_nonneg (sub_nonneg.mpr hf1), inv_pow, ← one_div]
    apply (le_div_iff₀ hp).mpr
    have h := div_mul_cancel₀ (integerExpNegative x L r : ℝ) hp.ne'
    rw [sub_mul, h]
    linarith [show (b : ℝ)*(2 : ℝ)^r < (integerExpNegative x L r : ℝ)+1 by simpa [mul_comm] using hu]
  calc
    _ ≤ |Real.exp (-(x : ℝ)) - (b : ℝ)| +
        |(b : ℝ) - (integerExpNegative x L r : ℝ)/(2 : ℝ)^r| := by
      let t := (integerExpNegative x L r : ℝ)/(2 : ℝ)^r
      have ht : Real.exp (-(x : ℝ)) - t =
        (Real.exp (-(x : ℝ)) - (b : ℝ)) + ((b : ℝ) - t) := by ring
      change |Real.exp (-(x : ℝ)) - t| ≤ |Real.exp (-(x : ℝ)) - (b : ℝ)| + |(b : ℝ) - t|
      rw [ht]
      exact abs_add_le ..
    _ ≤ _ := by
      have h1 := rationalExpNegative_error x L r hL hx0 hxL
      linarith

theorem integerExpNegative_zero (L r : ℕ) :
    integerExpNegative 0 L r = 2^r := by
  have hTaylor : rationalTaylor 0 (r+L+2) = 1 := by
    unfold rationalTaylor
    rw [Finset.sum_eq_single (0 : ℕ)]
    · norm_num
    · intro b _ hb
      simp [zero_pow hb]
    · intro hz
      exact False.elim (hz (Finset.mem_range.mpr (by omega)))
  have hRat : rationalExpNegative 0 L r = 1 := by
    simp [rationalExpNegative, hTaylor, ratClamp]
  simp [integerExpNegative, floorMagnitude, hRat, ← Nat.cast_pow]

theorem integerExpNegative_le_pow (x : ℚ) (L r : ℕ) : integerExpNegative x L r ≤ 2^r := by
  let y := rationalExpNegative x L r
  have hu := rationalExpNegative_unit x L r
  obtain ⟨hb,ht⟩ := floorMagnitude_nonnegative_spec ((2 : ℚ)^r*y) (by
    exact mul_nonneg (by positivity) hu.1)
  suffices hh : (integerExpNegative x L r : ℝ) ≤ (2 : ℝ)^r by exact_mod_cast hh
  calc
    _ ≤ (((2 : ℚ)^r*y : ℚ) : ℝ) := hb
    _ ≤ (2 : ℝ)^r := by
      push_cast
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (show ((y : ℚ) : ℝ) ≤ 1 by exact_mod_cast hu.2)
          (show 0 ≤ (2 : ℝ)^r by positivity)

end PPSLattice
end LWEIntegerWeightMachine

section LWEWeightedChoice
set_option autoImplicit false

namespace PPSLattice

open scoped ENNReal

/-- Select the interval of cumulative integer weights that contains the ticket.
Tickets beyond the total mass return the list length. -/
def weightedChoice : List ℕ → ℕ → ℕ
  | [], _ => 0
  | w :: ws, r => if r < w then 0 else 1 + weightedChoice ws (r-w)

theorem weightedChoice_interval (ws : List ℕ) (r i : ℕ) (hi : i < ws.length) :
    weightedChoice ws r = i ↔ (ws.take i).sum ≤ r ∧ r < (ws.take (i+1)).sum := by
  induction ws generalizing r i with
  | nil => simp at hi
  | cons w ws ih =>
    cases i with
    | zero => by_cases h : r < w <;> simp [weightedChoice,h]
    | succ i =>
      have hil : i < ws.length := by simp at hi; omega
      by_cases h : r < w
      · simp [weightedChoice, h, List.take_succ_cons, Nat.not_le_of_gt
          (show r < w + (ws.take i).sum by omega)]
      · simp only [weightedChoice,h,if_false,List.take_succ_cons,List.sum_cons]
        rw [show 1 + weightedChoice ws (r-w) = i+1 ↔ weightedChoice ws (r-w) = i by omega, ih _ _ hil]
        omega

private theorem take_succ_sum_eq (ws : List ℕ) (i : ℕ) (hi : i < ws.length) :
    (ws.take (i+1)).sum = (ws.take i).sum + ws[i] := by
  rw [List.take_succ_eq_append_getElem hi, List.sum_append]
  simp

private theorem take_sum_le_total (ws : List ℕ) (n : ℕ) :
    (ws.take n).sum ≤ ws.sum := by
  calc
    _ ≤ (ws.take n).sum + (ws.drop n).sum := by omega
    _ = _ := by rw [← List.sum_append, List.take_append_drop]

/-- Tickets in an output's fiber are in bijection with the locations in its
cumulative interval. -/
def weightedChoice_fiberEquiv (ws : List ℕ) (i : ℕ) (hi : i < ws.length) :
    {r : Fin ws.sum // weightedChoice ws r.val = i} ≃ Fin ws[i] where
  toFun r :=
    ⟨r.val.val - (ws.take i).sum, by
      have hi' := (weightedChoice_interval ws r.val.val i hi).mp r.property
      rw [take_succ_sum_eq ws i hi] at hi'
      omega⟩
  invFun x :=
    let r := (ws.take i).sum + x.val
    have hr : r < (ws.take (i+1)).sum := by
      dsimp [r]
      rw [take_succ_sum_eq ws i hi]
      exact Nat.add_lt_add_left x.isLt _
    ⟨⟨r, hr.trans_le (take_sum_le_total ws _)⟩,
      (weightedChoice_interval ws r i hi).mpr ⟨by dsimp [r]; omega, hr⟩⟩
  left_inv r := by
    apply Subtype.ext
    apply Fin.ext
    have hl := ((weightedChoice_interval ws r.val.val i hi).mp r.property).1
    change (ws.take i).sum + (r.val.val - (ws.take i).sum) = r.val.val
    omega
  right_inv x := by
    apply Fin.ext
    change (ws.take i).sum + x.val - (ws.take i).sum = x.val
    omega

/-- Uniform tickets produce exactly the normalized integer weights. -/
theorem weightedChoice_uniform_apply (ws : List ℕ) [NeZero ws.sum]
    (i : ℕ) (hi : i < ws.length) :
    ((PMF.uniformOfFintype (Fin ws.sum)).map (fun r => weightedChoice ws r.val)).toOuterMeasure {i}
      = (ws[i] : ℝ≥0∞) / (ws.sum : ℝ≥0∞) := by
  classical
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_uniformOfFintype_apply]
  let E : (↑((fun r : Fin ws.sum => weightedChoice ws r.val) ⁻¹' {i} : Set (Fin ws.sum))) ≃ Fin ws[i] :=
    weightedChoice_fiberEquiv ws i hi
  rw [Fintype.card_congr E, Fintype.card_fin, Fintype.card_fin]

end PPSLattice
end LWEWeightedChoice

section LWEWeightedChoiceMachine
set_option autoImplicit false

namespace PPSLattice

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

private abbrev ChoiceState := ℕ × ℕ × Bool

private def choiceStep (p : ChoiceState × ℕ) : ChoiceState :=
  if p.1.2.2 then p.1 else
    if p.1.2.1 < p.2 then (p.1.1,p.1.2.1,true)
    else (p.1.1+1,p.1.2.1-p.2,false)

private theorem poly_choiceStep : Poly choiceStep := by
  unfold choiceStep
  fun_prop

private theorem bits_length_add_one_le (n : ℕ) :
    (n+1).bits.length ≤ n.bits.length+1 := by
  simp only [Nat.size_eq_bits_len]
  apply Nat.size_le.mpr
  rw [pow_succ]
  have h := Nat.lt_size_self n
  have hpos : 0 < 2^n.size := by positivity
  omega

private theorem choiceStep_length (s : ChoiceState) (w : ℕ) :
    (enc (choiceStep (s,w))).length ≤ (enc s).length + 2 := by
  have h (a : ChoiceState) : (enc a).length =
      2*a.1.bits.length + 2*a.2.1.bits.length + 3 := by
    change (encodePair Nat.bits (encodePair Nat.bits encodeBool) a).length = _
    simp only [encodePair_length, encodeBool, List.length_cons, List.length_nil]
    omega
  rw [h,h]
  unfold choiceStep
  split
  · dsimp; omega
  · split
    · dsimp; omega
    · dsimp
      have h1 := bits_length_add_one_le s.1
      have h2 : (s.2.1-w).bits.length ≤ s.2.1.bits.length := by
        simpa only [Nat.size_eq_bits_len] using Nat.size_le_size (Nat.sub_le s.2.1 w)
      omega

private theorem choiceFold_done (ws : List ℕ) (i r : ℕ) :
    ws.foldl (fun s w => choiceStep (s,w)) (i,r,true) = (i,r,true) := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simpa [choiceStep] using ih

private theorem choiceFold_index (ws : List ℕ) (i r : ℕ) :
    (ws.foldl (fun s w => choiceStep (s,w)) (i,r,false)).1 = i + weightedChoice ws r := by
  induction ws generalizing i r with
  | nil => simp [weightedChoice]
  | cons w ws ih =>
    by_cases h : r < w
    · have hs : choiceStep ((i,r,false),w) = (i,r,true) := by simp [choiceStep,h]
      rw [List.foldl_cons, hs, choiceFold_done]
      simp [weightedChoice,h]
    · have hs : choiceStep ((i,r,false),w) = (i+1,r-w,false) := by simp [choiceStep,h]
      rw [List.foldl_cons, hs, ih]
      simp [weightedChoice,h,Nat.add_assoc]

/-- The unranking function for cumulative integer weights is realized by a
uniform polynomial-time Boolean-stack program with binary tickets and weights. -/
theorem weightedChoice_poly : Poly (fun p : List ℕ × ℕ => weightedChoice p.1 p.2) := by
  have hFold : Poly (fun p : List ℕ × ChoiceState => p.1.foldl (fun s w => choiceStep (s,w)) p.2) :=
    ⟨poly_choiceStep.program.listFoldLinear 0 2 (fun s w => by
      have h := choiceStep_length s w
      change (enc (choiceStep (s,w))).length ≤ (enc s).length + 2*(2*w.bits.length+1)
      omega)⟩
  let prepare : List ℕ × ℕ → List ℕ × ChoiceState := fun p => (p.1,0,p.2,false)
  have hprepare : Poly prepare := by unfold prepare; fun_prop
  have hP := Poly.comp (f := fun x : ChoiceState => x.1) Poly.fst (Poly.comp hFold hprepare)
  exact ⟨hP.program.congr _ (fun p => by
    change (p.1.foldl (fun s w => choiceStep (s,w)) (0,p.2,false)).1 = _
    simpa only [zero_add] using choiceFold_index p.1 0 p.2)⟩

end PPSLattice
end LWEWeightedChoiceMachine

section LWEModCoinApproximation
set_option autoImplicit false

namespace PPSLattice

open scoped ENNReal

/-- Deterministic modular reduction of a uniformly chosen finite integer. -/
def residueOfFin {R q : ℕ} (hq : 0 < q) (x : Fin R) : Fin q :=
  ⟨x.val % q, Nat.mod_lt _ hq⟩

private theorem residue_preimage_card_bounds {R q : ℕ} (hq : 0 < q)
    (S : Set (Fin q)) [Fintype S] [Fintype ((residueOfFin (R := R) hq) ⁻¹' S : Set (Fin R))] :
    Fintype.card S * (R / q) ≤ Fintype.card ((residueOfFin (R := R) hq) ⁻¹' S : Set (Fin R)) ∧
      Fintype.card ((residueOfFin (R := R) hq) ⁻¹' S : Set (Fin R)) ≤
        Fintype.card S * (R / q + 1) := by
  classical
  let L : S × Fin (R/q) → ((residueOfFin (R:=R) hq) ⁻¹' S : Set (Fin R)) := fun x =>
    let b := x.2.val
    let r := x.1.val.val
    have hr : r < q := x.1.val.isLt
    have hb : b*q+r < R := by
      calc
        _ < (b+1)*q := by rw [Nat.add_mul, one_mul]; omega
        _ ≤ (R/q)*q := Nat.mul_le_mul_right _ x.2.isLt
        _ ≤ R := Nat.div_mul_le_self _ _
    ⟨⟨b*q+r,hb⟩, by
      change residueOfFin hq ⟨b*q+r,hb⟩ ∈ S
      have hEq : residueOfFin hq ⟨b*q+r,hb⟩ = x.1.val := by
        apply Fin.ext
        change (b*q+r)%q = r
        rw [Nat.mul_comm b q, Nat.mul_add_mod, Nat.mod_eq_of_lt x.1.val.isLt]
      rw [hEq]
      exact x.1.property⟩
  let U : ((residueOfFin (R:=R) hq) ⁻¹' S : Set (Fin R)) → S × Fin (R/q+1) := fun x =>
    (⟨residueOfFin hq x.val, x.property⟩,
      ⟨x.val.val/q, Nat.lt_succ_of_le (Nat.div_le_div_right x.val.isLt.le)⟩)
  have hL : Function.Injective L := by
    intro a b hab
    have hnum :
        a.2.val*q+a.1.val.val = b.2.val*q+b.1.val.val := congrArg (fun x => x.val.val) hab
    apply Prod.ext
    · apply Subtype.ext
      apply Fin.ext
      have he := congrArg (fun x : ℕ => x % q) hnum
      simpa only [Nat.mul_comm _ q, Nat.mul_add_mod, Nat.mod_eq_of_lt a.1.val.isLt,
        Nat.mod_eq_of_lt b.1.val.isLt] using he
    · apply Fin.ext
      have he := congrArg (fun x : ℕ => x / q) hnum
      simpa only [Nat.mul_comm _ q, Nat.mul_add_div hq, Nat.div_eq_of_lt a.1.val.isLt,
        Nat.div_eq_of_lt b.1.val.isLt, Nat.add_zero] using he
  have hU : Function.Injective U := by
    intro a b hab
    have hm : a.val.val % q = b.val.val % q := congrArg (fun x => x.1.val.val) hab
    have hd : a.val.val / q = b.val.val / q := congrArg (fun x => x.2.val) hab
    apply Subtype.ext
    apply Fin.ext
    rw [← Nat.mod_add_div a.val.val q, ← Nat.mod_add_div b.val.val q, hm, hd]
  constructor
  · have h := Fintype.card_le_of_injective L hL
    simpa only [Fintype.card_prod, Fintype.card_fin] using h
  · have h := Fintype.card_le_of_injective U hU
    simpa only [Fintype.card_prod, Fintype.card_fin] using h

/-- Reducing an integer uniformly sampled below a positive cap $R$ modulo
$q$ changes the probability of any event by at most $q/R$. With $R=2^b$,
this is an explicit finite-coin bound and does not assume a power-of-two modulus. -/
theorem uniform_mod_event_error {R q : ℕ} [NeZero R] [NeZero q] (S : Set (Fin q)) :
    |(((PMF.uniformOfFintype (Fin R)).map
      (residueOfFin (Nat.pos_of_ne_zero (NeZero.ne q)))).toOuterMeasure S).toReal -
      ((PMF.uniformOfFintype (Fin q)).toOuterMeasure S).toReal| ≤ (q : ℝ) / R := by
  classical
  have hR : 0 < R := Nat.pos_of_ne_zero (NeZero.ne R)
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  let A : Set (Fin R) := (residueOfFin hq) ⁻¹' S
  let a : ℕ := Fintype.card S
  let c : ℕ := Fintype.card A
  let ℓ := R/q
  let u := R%q
  obtain ⟨hl,hu⟩ := residue_preimage_card_bounds (R:=R) hq S
  change a*ℓ ≤ c at hl
  change c ≤ a*(ℓ+1) at hu
  have ha : a ≤ q := by
    have h := Fintype.card_le_of_injective ((↑) : S → Fin q) Subtype.val_injective
    rw [Fintype.card_fin] at h
    exact h
  have hC : (0 : ℝ) < R := by exact_mod_cast hR
  have hQ : (0 : ℝ) < q := by exact_mod_cast hq
  have hu' : (u : ℝ) ≤ q := by exact_mod_cast (Nat.mod_lt R hq).le
  have hℓ : (R : ℝ) = (q : ℝ)*ℓ + u := by exact_mod_cast (Nat.div_add_mod R q).symm
  have ha' : (a : ℝ) ≤ q := by exact_mod_cast ha
  have hlow : (a : ℝ) * ℓ ≤ c := by exact_mod_cast hl
  have hhigh : (c : ℝ) ≤ (a : ℝ) * ((ℓ : ℝ)+1) := by exact_mod_cast hu
  have hmulL := mul_le_mul_of_nonneg_right hlow hQ.le
  have hmulU := mul_le_mul_of_nonneg_right hhigh hQ.le
  have haQ := mul_le_mul_of_nonneg_right ha' hQ.le
  have hau := mul_le_mul_of_nonneg_left hu' (by positivity : (0 : ℝ) ≤ a)
  have hau0 : (0 : ℝ) ≤ (a : ℝ)*u := by positivity
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_uniformOfFintype_apply,
    PMF.toOuterMeasure_uniformOfFintype_apply]
  simp only [Fintype.card_fin, ENNReal.toReal_div, ENNReal.toReal_natCast]
  change |(c : ℝ) / R - (a : ℝ) / q| ≤ (q : ℝ)/R
  have hnum : |(c : ℝ) * q - (a : ℝ) * R| ≤ (q : ℝ)*q := by
    rw [abs_le, hℓ]
    constructor <;> nlinarith
  have hdiv : (c : ℝ)/R - (a : ℝ)/q = ((c : ℝ)*q - (a : ℝ)*R)/((R : ℝ)*q) := by
    field_simp
  rw [hdiv, abs_div, abs_of_pos (mul_pos hC hQ)]
  exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq (by field_simp)

end PPSLattice
end LWEModCoinApproximation

section LWEWeightedChoiceEvents
set_option autoImplicit false

namespace PPSLattice

open scoped ENNReal BigOperators

theorem weightedChoice_lt_length (ws : List ℕ) (r : ℕ) (hr : r < ws.sum) :
    weightedChoice ws r < ws.length := by
  induction ws generalizing r with
  | nil => simp at hr
  | cons w ws ih =>
    rw [List.sum_cons] at hr
    by_cases h : r < w
    · simp [weightedChoice,h]
    · have h' := ih (r-w) (by omega)
      simp only [weightedChoice, h, if_false, List.length_cons]
      omega

/-- The weighted output for a ticket strictly below the total mass. -/
def weightedOutput (ws : List ℕ) (r : Fin ws.sum) : Fin ws.length :=
  ⟨weightedChoice ws r.val, weightedChoice_lt_length ws r.val r.isLt⟩

private theorem weightedOutput_apply (ws : List ℕ) [NeZero ws.sum] (i : Fin ws.length) :
    ((PMF.uniformOfFintype (Fin ws.sum)).map (weightedOutput ws)) i =
      (ws[i.val] : ℝ≥0∞)/(ws.sum : ℝ≥0∞) := by
  have hK :
      (weightedOutput ws) ⁻¹' {i} =
        (fun r : Fin ws.sum => weightedChoice ws r.val) ⁻¹' ({i.val} : Set ℕ) := by
    ext r
    simp [weightedOutput, Fin.ext_iff]
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
    hK, ← PMF.toOuterMeasure_map_apply]
  exact weightedChoice_uniform_apply ws i.val i.isLt

/-- With a uniform ticket in range, an event has its normalized sum of weights. -/
theorem weightedOutput_event (ws : List ℕ) [NeZero ws.sum] (S : Finset (Fin ws.length)) :
    (((PMF.uniformOfFintype (Fin ws.sum)).map (weightedOutput ws)).toOuterMeasure (S : Set (Fin ws.length))).toReal =
      (∑ i ∈ S, (ws[i.val] : ℝ))/(ws.sum : ℝ) := by
  classical
  rw [PMF.toOuterMeasure_apply, tsum_fintype]
  simp only [Set.indicator_apply, Finset.mem_coe]
  simp_rw [weightedOutput_apply]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.natCast_ne_top _)]
  simp

/-- A uniform finite random seed can be used for the weighted sampler by a
single modular reduction, adding at most total weight divided by seed count
to the error of any event. -/
theorem weightedOutput_seed_error {R : ℕ} [NeZero R] (ws : List ℕ) [NeZero ws.sum]
    (S : Finset (Fin ws.length)) :
    |(((PMF.uniformOfFintype (Fin R)).map
      ((weightedOutput ws) ∘ (residueOfFin (R:=R) (Nat.pos_of_ne_zero (NeZero.ne ws.sum))))).toOuterMeasure
        (S : Set (Fin ws.length))).toReal -
      (∑ i ∈ S, (ws[i.val] : ℝ))/(ws.sum : ℝ)| ≤ (ws.sum : ℝ)/R := by
  rw [← weightedOutput_event ws S, ← PMF.map_comp, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_map_apply (p := PMF.uniformOfFintype (Fin ws.sum))]
  exact uniform_mod_event_error ((weightedOutput ws) ⁻¹' (S : Set (Fin ws.length)))

end PPSLattice
end LWEWeightedChoiceEvents

section LWEWeightNormalization
set_option autoImplicit false

namespace PPSLattice

open scoped BigOperators

private theorem abs_sum_weights_sub_le {α : Type} (S : Finset α) (w v : α → ℝ) (δ : ℝ)
    (h : ∀ i ∈ S, |w i-v i| ≤ δ) :
    |(∑ i ∈ S, w i) - (∑ i ∈ S, v i)| ≤ (S.card : ℝ) * δ := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ S, |w i-v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ S, δ := Finset.sum_le_sum h
    _ = _ := by simp

/-- Perturbing every weight by at most δ perturbs every event probability by
at most twice the alphabet size times δ, when both weight sums are at least one. -/
theorem normalized_weights_event_error {α : Type} (K S : Finset α) (hS : S ⊆ K)
    (w v : α → ℝ) (δ : ℝ) (hδ : 0 ≤ δ) (hv : ∀ i ∈ K, 0 ≤ v i)
    (hW : 1 ≤ ∑ i ∈ K, w i) (hV : 1 ≤ ∑ i ∈ K, v i)
    (h : ∀ i ∈ K, |w i-v i| ≤ δ) :
    |(∑ i ∈ S, w i) / (∑ i ∈ K, w i) - (∑ i ∈ S, v i) / (∑ i ∈ K, v i)| ≤
      2 * (K.card : ℝ) * δ := by
  let A := ∑ i ∈ K, w i
  let B := ∑ i ∈ K, v i
  let a := ∑ i ∈ S, w i
  let b := ∑ i ∈ S, v i
  let C := (K.card : ℝ)*δ
  change 1 ≤ A at hW
  change 1 ≤ B at hV
  have hA : 0 < A := by linarith
  have hB : 0 < B := by linarith
  have hC : 0 ≤ C := by positivity
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun i hi => hv i (hS hi)
  have hbB : b ≤ B := Finset.sum_le_sum_of_subset_of_nonneg hS (fun i hi _ => hv i hi)
  have hab : |a-b| ≤ C :=
    (abs_sum_weights_sub_le S w v δ (fun x hx => h x (hS hx))).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hS) hδ)
  have hBA : |B-A| ≤ C := by
    rw [abs_sub_comm]
    exact abs_sum_weights_sub_le K w v δ h
  have heq : a/A-b/B = (a-b)/A + (b/B)*((B-A)/A) := by field_simp; ring
  have ht : b/B ≤ 1 := (div_le_one₀ hB).mpr hbB
  have ht' : 0 ≤ b/B := div_nonneg hb0 hB.le
  change |a/A-b/B| ≤ 2 * (K.card : ℝ) * δ
  rw [heq]
  calc
    _ ≤ |(a-b)/A| + |(b/B)*((B-A)/A)| := abs_add_le ..
    _ ≤ C + C := by
      apply add_le_add
      · rw [abs_div, abs_of_pos hA]
        exact (div_le_div_of_nonneg_right hab hA.le).trans (div_le_self hC hW)
      · rw [abs_mul, abs_of_nonneg ht', abs_div, abs_of_pos hA]
        refine (mul_le_of_le_one_left (div_nonneg (abs_nonneg _) hA.le) ht).trans ?_
        exact (div_le_div_of_nonneg_right hBA hA.le).trans (div_le_self hC hW)
    _ = _ := by dsimp [C]; ring

end PPSLattice
end LWEWeightNormalization

section LWEDiscreteTail
set_option autoImplicit false

namespace PPSLattice

open scoped ENNReal

private theorem gaussW_le_dyadic_tail (σ : ℝ) (hσ : 0 < σ) (z : ℤ)
    (h : 2 * σ^2 ≤ (z.natAbs : ℝ)) :
    gaussW σ z ≤ ((2 : ℝ)⁻¹)^z.natAbs := by
  have h_abs : (z.natAbs : ℝ) = |(z : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hden : 0 < 2 * σ^2 := by positivity
  have hfrac : (z.natAbs : ℝ) ≤ (z : ℝ)^2 / (2 * σ^2) := by
    apply (le_div_iff₀ hden).mpr
    calc
      _ ≤ (z.natAbs : ℝ) * (z.natAbs : ℝ) :=
        mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ z.natAbs by positivity)
      _ = (z : ℝ)^2 := by rw [← pow_two, h_abs, sq_abs]
  calc
    gaussW σ z ≤ Real.exp (-(z.natAbs : ℝ)) := by
      unfold gaussW
      apply Real.exp_le_exp.mpr
      exact (by simpa only [neg_div] using neg_le_neg hfrac)
    _ = (Real.exp (-1)) ^ z.natAbs := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ ((2 : ℝ)⁻¹)^z.natAbs := by
      rw [Real.exp_neg]
      exact pow_le_pow_left₀ (by positivity)
        ((inv_le_inv₀ (by positivity) (by positivity)).mpr Real.exp_one_gt_two.le) _

private theorem summable_dyadic_nat_tail (T : ℕ) :
    Summable (fun n : ℕ => if T ≤ n then ((2 : ℝ)⁻¹)^n else 0) := by
  have hf : (fun n : ℕ => if T ≤ n then ((2 : ℝ)⁻¹)^n else 0) =
      {n : ℕ | T ≤ n}.indicator (fun n => ((2 : ℝ)⁻¹)^n) := by
    funext n
    by_cases hn : T ≤ n <;> simp [Set.indicator, hn]
  rw [hf]
  exact (summable_geometric_of_lt_one (by norm_num : 0 ≤ (2 : ℝ)⁻¹)
    (by norm_num : (2 : ℝ)⁻¹ < 1)).indicator _

private theorem sum_dyadic_int_tail (T : ℕ) (hT : 0 < T) :
    (∑' z : ℤ, if T ≤ z.natAbs then ((2 : ℝ)⁻¹)^z.natAbs else 0) =
      4 * ((2 : ℝ)⁻¹)^T := by
  let f : ℕ → ℝ := fun n => if T ≤ n then ((2 : ℝ)⁻¹)^n else 0
  have hS : Summable f := summable_dyadic_nat_tail T
  have h0 : f 0 = 0 := by simp [f, hT.not_ge]
  have hZ : Summable (fun z : ℤ => f z.natAbs) := by
    apply Summable.of_nat_of_neg
    · simpa using hS
    · simpa using hS
  change (∑' z : ℤ, f z.natAbs) = _
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat (fun z => by simp) hZ]
  simp only [Int.natAbs_zero, Int.natAbs_natCast, h0, zero_add]
  rw [tsum_pnat_eq_tsum_of_eq_zero h0, show (∑' n : ℕ, f n) = 2 * ((2 : ℝ)⁻¹)^T from
    tsum_geometric_inv_two_ge T]
  ring

/-- A polynomial cutoff suffices for the exact discrete Gaussian used by
the mission. At any integer threshold $T\ge 2\sigma^2$, the mass of
$|z|\ge T$ is bounded by $4\cdot 2^{-T}$. -/
theorem discrete_gaussian_dyadic_tail (σ : ℝ) (hσ : 0 < σ)
    (T : ℕ) (hT : 2*σ^2 ≤ (T : ℝ)) :
    (dGauss σ).toOuterMeasure {z | T ≤ z.natAbs} ≤
      ENNReal.ofReal (4 * ((2 : ℝ)⁻¹)^T) := by
  classical
  have hT' : 0 < T := by
    by_contra h
    have ht : T = 0 := by omega
    have hpos : 0 < 2 * σ^2 := by positivity
    simp [ht] at hT
    linarith
  let f : ℤ → ℝ := fun z => if T ≤ z.natAbs then ((2 : ℝ)⁻¹)^z.natAbs else 0
  have hfN : Summable (fun n : ℕ => if T ≤ n then ((2 : ℝ)⁻¹)^n else 0) :=
    summable_dyadic_nat_tail T
  have hfZ : Summable f := by
    apply Summable.of_nat_of_neg
    · simpa [f] using hfN
    · simpa [f] using hfN
  have hf0 : ∀ z, 0 ≤ f z := by intro z; unfold f; split <;> positivity
  have hz1 : (1 : ℝ≥0∞) ≤ ∑' z : ℤ, ENNReal.ofReal (gaussW σ z) := by
    have h0 := ENNReal.le_tsum (f := fun z : ℤ => ENNReal.ofReal (gaussW σ z)) 0
    simpa [gaussW] using h0
  have hdinv : (∑' z : ℤ, ENNReal.ofReal (gaussW σ z))⁻¹ ≤ 1 := by
    simpa using ENNReal.inv_le_inv.mpr hz1
  rw [PMF.toOuterMeasure_apply]
  calc
    _ ≤ ∑' z : ℤ, ENNReal.ofReal (f z) := by
      apply ENNReal.tsum_le_tsum
      intro z
      by_cases htz : T ≤ z.natAbs
      · rw [Set.indicator_of_mem (show z ∈ {z : ℤ | T ≤ z.natAbs} from htz)]
        simp only [dGauss, dif_pos hσ, PMF.normalize_apply, f, if_pos htz]
        calc
          _ ≤ ENNReal.ofReal (gaussW σ z) * 1 := by gcongr
          _ ≤ _ := by
            rw [mul_one]
            exact ENNReal.ofReal_le_ofReal
              (gaussW_le_dyadic_tail σ hσ z (hT.trans (by exact_mod_cast htz)))
      · simp [Set.indicator, htz, f]
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg hf0 hfZ]
      exact congrArg ENNReal.ofReal (sum_dyadic_int_tail T hT')

end PPSLattice
end LWEDiscreteTail

section LWEConditioning
set_option autoImplicit false

namespace PPSLattice

open scoped ENNReal

private theorem pmf_mass_univ {α : Type} (p : PMF α) :
    p.toOuterMeasure Set.univ = 1 :=
  (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)

private theorem pmf_mass_le_one {α : Type} (p : PMF α) (S : Set α) :
    p.toOuterMeasure S ≤ 1 := by
  calc
    _ ≤ p.toOuterMeasure Set.univ := p.toOuterMeasure.mono (Set.subset_univ S)
    _ = 1 := pmf_mass_univ p

private theorem pmf_mass_split {α : Type} (p : PMF α) (S U : Set α) :
    p.toOuterMeasure S = p.toOuterMeasure (S ∩ U) + p.toOuterMeasure (S ∩ Uᶜ) := by
  classical
  simp only [PMF.toOuterMeasure_apply, ← ENNReal.tsum_add]
  apply tsum_congr
  intro a
  by_cases hS : a ∈ S <;> by_cases hU : a ∈ U <;> simp [Set.indicator, hS, hU]

theorem pmf_filter_event {α : Type} (p : PMF α) (S U : Set α)
    (h : ∃ a ∈ U, a ∈ p.support) :
    (p.filter U h).toOuterMeasure S = p.toOuterMeasure (S∩U) / p.toOuterMeasure U := by
  classical
  simp only [PMF.toOuterMeasure_apply, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro a
  by_cases hS : a ∈ S <;> by_cases hU : a ∈ U <;> simp [PMF.filter_apply, Set.indicator, hS, hU]

/-- Conditioning a discrete distribution on a nonempty-in-support event changes
every event's probability by at most the probability of the excluded set. -/
theorem pmf_filter_event_error {α : Type} (p : PMF α) (S U : Set α)
    (h : ∃ a ∈ U, a ∈ p.support) :
    |(p.toOuterMeasure S).toReal - ((p.filter U h).toOuterMeasure S).toReal| ≤
      (p.toOuterMeasure Uᶜ).toReal := by
  let a := (p.toOuterMeasure (S∩U)).toReal
  let b := (p.toOuterMeasure (S∩Uᶜ)).toReal
  let t := (p.toOuterMeasure Uᶜ).toReal
  let z := (p.toOuterMeasure U).toReal
  have hz : 0 < z := by
    obtain ⟨u,hu,hp⟩ := h
    have hp' : 0 < p u := pos_iff_ne_zero.2 hp
    have hl : p u ≤ p.toOuterMeasure U := by
      rw [PMF.toOuterMeasure_apply]
      simpa [Set.indicator_of_mem hu] using ENNReal.le_tsum (f := U.indicator p) u
    exact ENNReal.toReal_pos (ne_of_gt (hp'.trans_le hl))
      (ne_of_lt ((pmf_mass_le_one p U).trans_lt ENNReal.one_lt_top))
  have hz1 : z ≤ 1 := by
    exact (ENNReal.toReal_le_toReal (by
      exact ne_of_lt ((pmf_mass_le_one p U).trans_lt ENNReal.one_lt_top)) (by simp)).2
      (pmf_mass_le_one p U)
  have hfin (T : Set α) : p.toOuterMeasure T ≠ ⊤ :=
    ne_of_lt ((pmf_mass_le_one p T).trans_lt ENNReal.one_lt_top)
  have hsum : (p.toOuterMeasure S).toReal = a+b := by
    rw [pmf_mass_split p S U, ENNReal.toReal_add (hfin _) (hfin _)]
  have hzT : z+t = 1 := by
    have hu := pmf_mass_split p Set.univ U
    simp only [Set.univ_inter] at hu
    have huR := congrArg ENNReal.toReal hu
    rw [ENNReal.toReal_add (hfin _) (hfin _)] at huR
    simpa only [pmf_mass_univ, ENNReal.toReal_one] using huR.symm
  have haZ : a ≤ z :=
    (ENNReal.toReal_le_toReal (hfin _) (hfin _)).2 (p.toOuterMeasure.mono Set.inter_subset_right)
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  have hbT : b ≤ t :=
    (ENNReal.toReal_le_toReal (hfin _) (hfin _)).2 (p.toOuterMeasure.mono Set.inter_subset_right)
  have hcond : ((p.filter U h).toOuterMeasure S).toReal = a/z := by
    rw [pmf_filter_event p S U h, ENNReal.toReal_div]
  rw [hsum, hcond, abs_le]
  have hq1 : a/z ≤ 1 := (div_le_one₀ hz).2 haZ
  have hq0 : 0 ≤ a/z := div_nonneg ha0 hz.le
  have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
  have hqa : a/z - a = (a/z)*t := by
    have h := div_mul_cancel₀ a hz.ne'
    calc
      _ = (a/z)-(a/z)*z := by rw [h]
      _ = (a/z)*(1-z) := by ring
      _ = _ := by rw [show 1-z=t by linarith]
  have hd0 : 0 ≤ a/z-a := hqa.symm ▸ mul_nonneg hq0 ht0
  have hdT : a/z-a ≤ t := hqa.symm ▸ mul_le_of_le_one_left ht0 hq1
  constructor <;> linarith

end PPSLattice
end LWEConditioning

section LWEGaussianFiniteSampler
set_option autoImplicit false

namespace PPSLattice

open scoped ENNReal BigOperators

private theorem gauss_point_toReal (σ : ℝ) (hσ : 0 < σ) (z : ℤ) :
    (dGauss σ z).toReal = gaussW σ z / (∑' x : ℤ, gaussW σ x) := by
  have hn : ∀ z, 0 ≤ gaussW σ z := fun _ => (Real.exp_pos _).le
  have hsum : 0 ≤ ∑' x : ℤ, gaussW σ x := tsum_nonneg hn
  simp only [dGauss, dif_pos hσ, PMF.normalize_apply, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← ENNReal.ofReal_tsum_of_nonneg hn (gaussW_summable σ hσ),
    ENNReal.toReal_ofReal (hn _), ENNReal.toReal_ofReal hsum, div_eq_mul_inv]

private theorem pmf_event_range_sum {ι α : Type} [Fintype ι] (p : PMF α)
    (e : ι → α) (he : Function.Injective e) (S : Set α) [DecidablePred (fun i => e i ∈ S)] :
    (p.toOuterMeasure (S ∩ Set.range e)).toReal =
      ∑ i ∈ Finset.univ.filter (fun i : ι => e i ∈ S), (p (e i)).toReal := by
  classical
  let g : α → ℝ≥0∞ := (S ∩ Set.range e).indicator p
  have hg : Function.support g ⊆ Set.range e := by
    intro x hx
    by_contra h
    exact hx (by simp [g, h])
  rw [PMF.toOuterMeasure_apply, ← he.tsum_eq hg, tsum_fintype]
  rw [ENNReal.toReal_sum]
  · rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : e i ∈ S <;> simp [g, h]
  · intro i _
    by_cases h : e i ∈ S <;> simp [g, h, PMF.apply_ne_top]

private theorem gauss_filtered_event_weights {ι : Type} [Fintype ι]
    (σ : ℝ) (hσ : 0 < σ) (e : ι → ℤ) (he : Function.Injective e)
    (S : Set ℤ) [DecidablePred (fun i => e i ∈ S)]
    (hU : ∃ z ∈ Set.range e, z ∈ (dGauss σ).support) :
    (((dGauss σ).filter (Set.range e) hU).toOuterMeasure S).toReal =
      (∑ i ∈ Finset.univ.filter (fun i : ι => e i ∈ S), gaussW σ (e i)) /
        (∑ i : ι, gaussW σ (e i)) := by
  rw [pmf_filter_event, ENNReal.toReal_div, pmf_event_range_sum (dGauss σ) e he S]
  have hu := pmf_event_range_sum (dGauss σ) e he Set.univ
  simp at hu
  rw [hu]
  simp_rw [gauss_point_toReal σ hσ, ← Finset.sum_div]
  have hsum : 0 < ∑' x : ℤ, gaussW σ x :=
    (gaussW_summable σ hσ).tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _)
  rw [div_div_div_cancel_right₀ hsum.ne']

/-- Quantitative finite-coin realization of a scalar discrete Gaussian from a
bounded alphabet and dyadically rounded integer weights. The three terms cover
Gaussian tails, normalization of the rounded weights, and the uniform ticket
generated from finitely many fair coins. -/
theorem discreteGaussian_finite_seed_event_error {R : ℕ} [NeZero R] (σ : ℝ) (hσ : 0 < σ)
    (T : ℕ) (hT : 2*σ^2 ≤ (T : ℝ))
    (ws : List ℕ) [NeZero ws.sum] (e : Fin ws.length → ℤ)
    (he : Function.Injective e) (hRange : Set.range e = {z : ℤ | z.natAbs ≤ T})
    (C δ : ℝ) (hC : 0 < C) (hδ : 0 ≤ δ) (hSum : C ≤ (ws.sum : ℝ))
    (hApprox : ∀ i : Fin ws.length, |gaussW σ (e i) - (ws[i.val] : ℝ)/C| ≤ δ)
    (S : Set ℤ) :
    |(((PMF.uniformOfFintype (Fin R)).map
        (e ∘ weightedOutput ws ∘ residueOfFin (R:=R) (Nat.pos_of_ne_zero (NeZero.ne ws.sum)))).toOuterMeasure S).toReal -
      ((dGauss σ).toOuterMeasure S).toReal| ≤
        (ws.sum : ℝ)/R + 2 * (ws.length : ℝ) * δ + 4 * ((2 : ℝ)⁻¹)^T := by
  classical
  let U := Set.range e
  have hzU : (0 : ℤ) ∈ U := by simp [U, hRange]
  have hU : ∃ z ∈ U, z ∈ (dGauss σ).support := by
    refine ⟨0, hzU, ?_⟩
    have hr := gauss_point_toReal σ hσ 0
    have hsum : 0 < ∑' x : ℤ, gaussW σ x :=
      (gaussW_summable σ hσ).tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _)
    have hr' : 0 < (dGauss σ 0).toReal := by
      rw [hr]
      exact div_pos (Real.exp_pos _) hsum
    exact (PMF.mem_support_iff _ _).2 (fun h => by rw [h, ENNReal.toReal_zero] at hr'; exact (lt_irrefl _) hr')
  let A : Finset (Fin ws.length) := Finset.univ.filter (fun i => e i ∈ S)
  have hseed := weightedOutput_seed_error (R:=R) ws A
  have hS : (A : Set (Fin ws.length)) = e ⁻¹' S := by ext i; simp [A]
  rw [hS] at hseed
  rw [show e ∘ weightedOutput ws ∘ residueOfFin (Nat.pos_of_ne_zero (NeZero.ne ws.sum)) =
      e ∘ (weightedOutput ws ∘ residueOfFin (Nat.pos_of_ne_zero (NeZero.ne ws.sum))) by rfl,
    ← PMF.map_comp, PMF.toOuterMeasure_map_apply]
  have hfiltered := gauss_filtered_event_weights σ hσ e he S hU
  have hweightsSum : (∑ i : Fin ws.length, (ws[i.val] : ℝ)) = (ws.sum : ℝ) := by
    have hh := List.sum_ofFn (f := fun i : Fin ws.length => ws[i.val])
    rw [List.ofFn_getElem] at hh
    exact_mod_cast hh.symm
  have hw0 : 1 ≤ ∑ i : Fin ws.length, gaussW σ (e i) := by
    obtain ⟨i0,hi0⟩ := hzU
    have h0 : gaussW σ (e i0) = 1 := by simp [hi0,gaussW]
    rw [← h0]
    exact Finset.single_le_sum (f := fun i : Fin ws.length => gaussW σ (e i))
      (fun i _ => (Real.exp_pos _).le) (Finset.mem_univ i0)
  have hw1 : 1 ≤ ∑ i : Fin ws.length, (ws[i.val] : ℝ)/C := by
    rw [← Finset.sum_div, hweightsSum]
    exact (le_div_iff₀ hC).2 (by simpa using hSum)
  have hweights := normalized_weights_event_error Finset.univ A (Finset.subset_univ A)
    (fun i => gaussW σ (e i)) (fun i => (ws[i.val] : ℝ)/C) δ hδ
      (fun i _ => div_nonneg (by positivity) hC.le) hw0 hw1 (fun i _ => hApprox i)
  rw [← Finset.sum_div, ← Finset.sum_div, hweightsSum,
    div_div_div_cancel_right₀ hC.ne'] at hweights
  change |(∑ i ∈ A, gaussW σ (e i)) / (∑ i, gaussW σ (e i)) -
    (∑ i ∈ A, (ws[i.val] : ℝ))/(ws.sum : ℝ)| ≤ _ at hweights
  have hGE := pmf_filter_event_error (dGauss σ) S U hU
  have hTail := discrete_gaussian_dyadic_tail σ hσ T hT
  have hIncl : Uᶜ ⊆ {z : ℤ | T ≤ z.natAbs} := by
    intro z hz
    have hz' : ¬ z.natAbs ≤ T := by simpa [U,hRange] using hz
    exact (lt_of_not_ge hz').le
  have hvalTail := (dGauss σ).toOuterMeasure.mono hIncl
  have hTotalTail : ((dGauss σ).toOuterMeasure Uᶜ).toReal ≤ 4 * ((2 : ℝ)⁻¹)^T := by
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hvalTail.trans hTail)
  rw [hfiltered] at hGE
  rw [Finset.card_univ, Fintype.card_fin] at hweights
  let P := (((PMF.uniformOfFintype (Fin R)).map
    ((weightedOutput ws) ∘ (residueOfFin (R:=R) (Nat.pos_of_ne_zero (NeZero.ne ws.sum))))).toOuterMeasure
      (e ⁻¹' S)).toReal
  let W := (∑ i ∈ A, (ws[i.val] : ℝ))/(ws.sum : ℝ)
  let G := (∑ i ∈ A, gaussW σ (e i)) / (∑ i, gaussW σ (e i))
  let O := ((dGauss σ).toOuterMeasure S).toReal
  change |P-W| ≤ (ws.sum : ℝ)/R at hseed
  change |G-W| ≤ 2 * (ws.length : ℝ) * δ at hweights
  change |O-G| ≤ ((dGauss σ).toOuterMeasure Uᶜ).toReal at hGE
  change |P-O| ≤ _
  have h1 := abs_sub_le P W O
  have h2 := abs_sub_le W G O
  rw [abs_sub_comm W G, abs_sub_comm G O] at h2
  linarith

end PPSLattice
end LWEGaussianFiniteSampler

section BinarySumMachine
set_option autoImplicit false

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

namespace PPSLattice

private theorem add_bits_length_le (a b : ℕ) :
    (a + b).bits.length ≤ max a.bits.length b.bits.length + 1 := by
  simp only [Nat.size_eq_bits_len]
  apply Nat.size_le.mpr
  let k := max a.size b.size
  have ha : a < 2 ^ k :=
    (Nat.lt_size_self a).trans_le (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have hb : b < 2 ^ k :=
    (Nat.lt_size_self b).trans_le (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  change a + b < 2 ^ (k + 1)
  rw [pow_succ]
  omega

/-- Summing a binary-encoded list of natural numbers has a uniform
polynomial-time Boolean-stack implementation. -/
theorem poly_nat_sum : Poly (List.sum : List ℕ → ℕ) := by
  let F := PolyProgram.natAdd.listFoldLinear 0 1 (fun b a => by
    change (b + a).bits.length ≤ b.bits.length + 1 * (2 * a.bits.length + 1)
    have h := add_bits_length_le b a
    omega)
  let Z : PolyProgram (encodeList Nat.bits) Nat.bits (fun _ : List ℕ => 0) :=
    PolyProgram.constant (encodeList Nat.bits) Nat.bits 0
  let I := PolyProgram.identity (encodeList Nat.bits)
  exact ⟨((I.fanout Z).comp F).congr _ (fun _ => List.sum_eq_foldl_nat.symm)⟩

end PPSLattice
end BinarySumMachine

section LWEGaussianScalarMachine
set_option autoImplicit false

namespace PPSLattice

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open scoped ENNReal BigOperators

/-- The Gaussian exponent as a rational number for one offset in [-T,T]. -/
def gaussianMagnitude (σ T i : ℕ) : ℚ :=
  ((i : ℚ)-(T : ℚ))^2 / (2 * (σ : ℚ)^2)

/-- A nonnegative integer approximation to each unnormalized Gaussian weight. -/
def gaussianWeights (σ T r : ℕ) : List ℕ :=
  (List.range (2*T+1)).map (fun i => integerExpNegative (gaussianMagnitude σ T i) (T^2+1) r)

private def tableClock (xs : Clock) : Clock := xs ++ xs ++ [false]

private def scaleClock (xs : Clock) : Clock := (xs.flatMap fun _ => xs) ++ [false]

private theorem tableClock_length (xs : Clock) : (tableClock xs).length = 2 * xs.length + 1 := by
  simp [tableClock, two_mul, Nat.add_assoc]

private theorem scaleClock_length (xs : Clock) : (scaleClock xs).length = xs.length^2+1 := by
  have h : ∀ ys : Clock, (ys.flatMap fun _ => xs).length = ys.length * xs.length := by
    intro ys
    induction ys with
    | nil => simp
    | cons _ ys ih => simp [ih,Nat.add_mul,Nat.add_comm]
  simp [scaleClock,h,pow_two]

private theorem poly_tableClock : Poly tableClock := by unfold tableClock; fun_prop

private theorem poly_scaleClock : Poly scaleClock := by
  have hflat : Poly (fun xs : Clock => xs.flatMap fun _ => xs) :=
    Poly.list_flatMap (show Poly (fun p : Clock × Bool => p.1) from Poly.fst) Poly.identity
  exact Poly.comp (f := fun p : Clock × Clock => p.1 ++ p.2) Poly.list_append
    (Poly.pair hflat (Automatic.Poly.const ([false] : Clock)))

private abbrev WeightRequest := ℕ × Clock × Clock

private theorem poly_gaussianMagnitude :
    Poly (fun p : WeightRequest × ℕ => gaussianMagnitude p.1.1 p.1.2.1.length p.2) := by
  unfold gaussianMagnitude
  simp only [pow_two]
  fun_prop

theorem gaussianWeights_clock_poly :
    Poly (fun p : WeightRequest => gaussianWeights p.1 p.2.1.length p.2.2.length) := by
  have htab : Poly (fun p : WeightRequest => tableClock p.2.1) :=
    Poly.comp (f := tableClock) poly_tableClock (by fun_prop)
  have hpos := Poly.comp (f := fun xs : Clock => List.range xs.length) Poly.list_indices htab
  have hscale : Poly (fun p : WeightRequest × ℕ => scaleClock p.1.2.1) :=
    Poly.comp (f := scaleClock) poly_scaleClock (by fun_prop)
  have hwgt := Poly.comp (f := fun p : ℚ × Clock × Clock =>
      integerExpNegative p.1 p.2.1.length p.2.2.length) integerExpNegative_clock_poly
      (Poly.pair poly_gaussianMagnitude
        (Poly.pair hscale (show Poly (fun p : WeightRequest × ℕ => p.1.2.2) by fun_prop)))
  let w (p : WeightRequest) (i : ℕ) :=
    integerExpNegative (gaussianMagnitude p.1 p.2.1.length i)
      (scaleClock p.2.1).length p.2.2.length
  have hn : Poly (fun p : WeightRequest × ℕ => w p.1 p.2) := hwgt
  exact ⟨(Poly.list_map (f := w) hn hpos).program.congr _ (fun p => by
    simp [w,gaussianWeights,tableClock_length,scaleClock_length])⟩

/-- Sample from dyadically approximated Gaussian weights using a binary
ticket. The resulting integer is recovered by subtracting T from the offset. -/
def scalarGaussianOffset (σ T r ticket : ℕ) : ℕ :=
  let ws := gaussianWeights σ T r
  weightedChoice ws (ticket % ws.sum)

theorem scalarGaussianOffset_clock_poly :
    Poly (fun p : WeightRequest × Clock =>
      scalarGaussianOffset p.1.1 p.1.2.1.length p.1.2.2.length (Word.value p.2)) := by
  have hw := Poly.comp (f := fun p : WeightRequest => gaussianWeights p.1 p.2.1.length p.2.2.length)
    gaussianWeights_clock_poly (Poly.fst (α:=WeightRequest) (β:=Clock))
  have ht := Poly.comp (f := Word.value) poly_wordValue (Poly.snd (α:=WeightRequest) (β:=Clock))
  have hsum := Poly.comp (f := List.sum) poly_nat_sum hw
  have hrem := Poly.comp (f := fun p : ℕ × ℕ => p.1 % p.2) poly_mod (Poly.pair ht hsum)
  exact Poly.comp weightedChoice_poly (Poly.pair hw hrem)

private theorem gaussianWeights_len (σ T r : ℕ) : (gaussianWeights σ T r).length = 2*T+1 := by
  simp [gaussianWeights]

private theorem gaussianWeights_mid (σ T r : ℕ) :
    (gaussianWeights σ T r)[T]'(by rw [gaussianWeights_len]; omega) = 2^r := by
  simp [gaussianWeights, gaussianMagnitude, integerExpNegative_zero]

private theorem gaussianWeights_sum_ge (σ T r : ℕ) : 2^r ≤ (gaussianWeights σ T r).sum := by
  let ws := gaussianWeights σ T r
  have hws := gaussianWeights_len σ T r
  let i : Fin ws.length := ⟨T, by change T < (gaussianWeights σ T r).length; rw [hws]; omega⟩
  have hi : ws[i.val] = 2^r := gaussianWeights_mid σ T r
  change 2^r ≤ ws.sum
  rw [← hi]
  have hf := List.sum_ofFn (f := fun j : Fin ws.length => ws[j.val])
  rw [List.ofFn_getElem] at hf
  rw [hf]
  exact Finset.single_le_sum (f := fun j : Fin ws.length => ws[j.val])
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

private theorem gaussianIndex_range (σ T r : ℕ) :
    Set.range (fun i : Fin (gaussianWeights σ T r).length => (i.val : ℤ)-T) =
      {z | z.natAbs ≤ T} := by
  have hf := gaussianWeights_len σ T r
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    have hi : i.val < 2*T+1 := i.isLt.trans_eq hf
    change ((i.val : ℤ)-T).natAbs ≤ T
    have h : |(i.val : ℤ)-T| ≤ (T : ℤ) := abs_le.mpr ⟨by omega,by omega⟩
    exact_mod_cast (show ((((i.val : ℤ)-T).natAbs : ℕ) : ℤ) ≤ (T : ℤ) by
      rw [Int.natCast_natAbs]; exact h)
  · intro hz
    have hz' : |z| ≤ (T : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hz
    obtain ⟨hlo,hhi⟩ := abs_le.mp hz'
    have hi : (z+T).toNat < (gaussianWeights σ T r).length := by rw [hf]; omega
    refine ⟨⟨(z+T).toNat, hi⟩, ?_⟩
    change ((z+T).toNat : ℤ)-(T : ℤ) = z
    omega

/-- Explicit scalar Gaussian sampler guarantee: each output event differs from
the exact mission Gaussian by at most the sum of the ticket, rounding and tail
errors. The seed count can be any positive power of two. -/
theorem scalarGaussianOffset_event_error {R : ℕ} [NeZero R]
    (σ T r : ℕ) (hσ : 1 ≤ σ) (hT : 2*σ^2 ≤ T) (S : Set ℤ) :
    |(((PMF.uniformOfFintype (Fin R)).map
        (fun seed => (scalarGaussianOffset σ T r seed.val : ℤ)-T)).toOuterMeasure S).toReal -
      ((dGauss (σ : ℝ)).toOuterMeasure S).toReal| ≤
        ((gaussianWeights σ T r).sum : ℝ)/R + 4*(2*(T : ℝ)+1)*((2 : ℝ)⁻¹)^r +
          4*((2 : ℝ)⁻¹)^T := by
  let ws := gaussianWeights σ T r
  let e : Fin ws.length → ℤ := fun i => (i.val : ℤ)-T
  have hw : 2^r ≤ ws.sum := gaussianWeights_sum_ge σ T r
  let : NeZero ws.sum := ⟨by
    have hpos : 0 < 2^r := by positivity
    omega⟩
  have he : Function.Injective e := by
    intro x y h
    apply Fin.ext
    change (x.val : ℤ)-T = (y.val : ℤ)-T at h
    omega
  have hs : (1 : ℝ) ≤ σ := by exact_mod_cast hσ
  have hTR : 2*(σ : ℝ)^2 ≤ (T : ℝ) := by exact_mod_cast hT
  have hC : (0 : ℝ) < 2^r := by positivity
  have hApp (i : Fin ws.length) :
      |gaussW (σ : ℝ) (e i) - (ws[i.val] : ℝ)/(2 : ℝ)^r| ≤ 2 * ((2 : ℝ)⁻¹)^r := by
    let x := gaussianMagnitude σ T i.val
    have hReal : (x : ℝ) = ((e i : ℤ) : ℝ)^2 / (2*(σ : ℝ)^2) := by
      norm_num [x, gaussianMagnitude, e]
    have h0 : 0 ≤ x := by
      unfold x gaussianMagnitude
      positivity
    have hDom : (e i).natAbs ≤ T := by
      have h := Set.mem_range_self (f := e) i
      change e i ∈ Set.range (fun i : Fin (gaussianWeights σ T r).length => (i.val : ℤ)-T) at h
      simpa [gaussianIndex_range] using h
    have hDomR : |((e i : ℤ) : ℝ)| ≤ (T : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast hDom
    have hLT : (x : ℝ) ≤ ((T^2+1 : ℕ) : ℝ) := by
      rw [hReal]
      have hσ' : (0 : ℝ) < σ := by linarith
      have hden : 1 ≤ 2*(σ : ℝ)^2 := by nlinarith
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hDomR 2
      rw [sq_abs] at hsq
      exact (div_le_self (sq_nonneg _) hden).trans (by push_cast; linarith)
    have hx : x ≤ ((T^2+1 : ℕ) : ℚ) := by exact_mod_cast hLT
    have hweight : ws[i.val] = integerExpNegative x (T^2+1) r := by
      simp [ws, gaussianWeights, x]
    rw [hweight]
    unfold gaussW
    rw [show -(((e i : ℤ) : ℝ)^2) / (2*(σ : ℝ)^2) = -(x : ℝ) by rw [hReal]; ring]
    exact integerExpNegative_scaled_error x (T^2+1) r (by omega) h0 hx
  have hCore := discreteGaussian_finite_seed_event_error (R:=R) (σ : ℝ) (by linarith)
    T hTR ws e he (gaussianIndex_range σ T r) ((2 : ℝ)^r) (2 * ((2 : ℝ)⁻¹)^r)
    hC (by positivity) (by exact_mod_cast hw) hApp S
  change |(((PMF.uniformOfFintype (Fin R)).map
    (fun seed => (scalarGaussianOffset σ T r seed.val : ℤ)-T)).toOuterMeasure S).toReal -
    ((dGauss (σ : ℝ)).toOuterMeasure S).toReal| ≤ _ at hCore
  refine hCore.trans_eq ?_
  change ((gaussianWeights σ T r).sum : ℝ)/R + 2*((gaussianWeights σ T r).length : ℝ)*
    (2*((2 : ℝ)⁻¹)^r) + 4*((2 : ℝ)⁻¹)^T = _
  rw [gaussianWeights_len]
  push_cast
  ring

private theorem wordValue_lt_pow (w : List Bool) : Word.value w < 2^w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    cases b <;>
      simp only [Word.value_cons, Bool.toNat_false, Bool.toNat_true, List.length_cons, pow_succ] <;>
      omega

private def wordSeedToFin (b : ℕ) (x : Fin b → Bool) : Fin (2^b) :=
  ⟨Word.value (List.ofFn x), by simpa using wordValue_lt_pow (List.ofFn x)⟩

noncomputable def wordSeedEquiv (b : ℕ) : (Fin b → Bool) ≃ Fin (2^b) :=
  Equiv.ofBijective (wordSeedToFin b) <| (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨by
      intro x y h
      have hval : Word.value (List.ofFn x) = Word.value (List.ofFn y) := congrArg Fin.val h
      funext i
      have hi := congrArg (fun q : ℕ => q.testBit i.val) hval
      simpa [wordValue_testBit,i.isLt] using hi,
    by simp⟩

/-- The finite-seed Gaussian error for the mission's exact distribution of b
independent fair bits. The implementation is the one verified above. -/
theorem scalarGaussianOffset_uniformDist_error
    (σ T r b : ℕ) (hσ : 1 ≤ σ) (hT : 2*σ^2 ≤ T) (S : Set ℤ) :
    |(((AvgPHETH.uniformDist b).map
        (fun bits => (scalarGaussianOffset σ T r (Word.value bits) : ℤ)-T)).toOuterMeasure S).toReal -
      ((dGauss (σ : ℝ)).toOuterMeasure S).toReal| ≤
        ((gaussianWeights σ T r).sum : ℝ)/(2 : ℝ)^b +
          4*(2*(T : ℝ)+1)*((2 : ℝ)⁻¹)^r + 4*((2 : ℝ)⁻¹)^T := by
  let : NeZero (2^b) := ⟨by positivity⟩
  let f : Fin (2^b) → ℤ := fun seed => (scalarGaussianOffset σ T r seed.val : ℤ)-T
  have hUniform := map_uniformOfFintype_equiv (wordSeedEquiv b)
  have hmap : (AvgPHETH.uniformDist b).map
      (fun bits => (scalarGaussianOffset σ T r (Word.value bits) : ℤ)-T) =
        (PMF.uniformOfFintype (Fin (2^b))).map f := by
    unfold AvgPHETH.uniformDist
    rw [PMF.map_comp, ← hUniform, PMF.map_comp]
    rfl
  rw [hmap]
  simpa [f] using scalarGaussianOffset_event_error (R:=2^b) σ T r hσ hT S

theorem gaussianWeights_sum_le (σ T r : ℕ) :
    (gaussianWeights σ T r).sum ≤ (2*T+1)*2^r := by
  have h : ∀ l : List ℕ, (∀ k ∈ l, k ≤ 2^r) → l.sum ≤ l.length*2^r := by
    intro l hl
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
      have ha := hl a (List.mem_cons_self ..)
      have hs := ih (fun k hk => hl k (List.mem_cons_of_mem _ hk))
      omega
  rw [← gaussianWeights_len σ T r]
  apply h
  intro k hk
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hk
  exact integerExpNegative_le_pow _ _ _

/-- Every ticket gives an integer within the selected finite Gaussian alphabet. -/
theorem scalarGaussianOffset_short (σ T r ticket : ℕ) :
    ((scalarGaussianOffset σ T r ticket : ℤ) - (T : ℤ)).natAbs ≤ T := by
  have hp : 0 < (gaussianWeights σ T r).sum :=
    (by positivity : 0 < (2 : ℕ)^r).trans_le (gaussianWeights_sum_ge σ T r)
  have hlt : scalarGaussianOffset σ T r ticket < (gaussianWeights σ T r).length :=
    weightedChoice_lt_length _ _ (Nat.mod_lt _ hp)
  have hh : (scalarGaussianOffset σ T r ticket : ℤ) - (T : ℤ) ∈
      Set.range (fun i : Fin (gaussianWeights σ T r).length => (i.val : ℤ)-T) :=
    ⟨⟨_, hlt⟩,rfl⟩
  rwa [gaussianIndex_range] at hh

end PPSLattice
end LWEGaussianScalarMachine

section PMFEventComposition
set_option autoImplicit false

namespace PPSLattice

open scoped ENNReal BigOperators

/-- Event probabilities under either law are at most the corresponding
probabilities under the other law plus the stated additive error. -/
def EventApprox {α : Type} (p q : PMF α) (ε : ℝ≥0∞) : Prop :=
  ∀ S : Set α, p.toOuterMeasure S ≤ q.toOuterMeasure S + ε ∧
    q.toOuterMeasure S ≤ p.toOuterMeasure S + ε

namespace EventApprox

theorem refl {α : Type} (p : PMF α) (ε : ℝ≥0∞) : EventApprox p p ε :=
  fun _ => ⟨le_self_add,le_self_add⟩

theorem symm {α : Type} {p q : PMF α} {ε : ℝ≥0∞} (h : EventApprox p q ε) :
    EventApprox q p ε := fun S => (h S).symm

theorem trans {α : Type} {p q r : PMF α} {ε δ : ℝ≥0∞}
    (h₁ : EventApprox p q ε) (h₂ : EventApprox q r δ) :
    EventApprox p r (ε+δ) := by
  intro S
  constructor
  · calc
      _ ≤ q.toOuterMeasure S+ε := (h₁ S).1
      _ ≤ r.toOuterMeasure S+δ+ε := add_le_add (h₂ S).1 le_rfl
      _ = _ := by ac_rfl
  · calc
      _ ≤ q.toOuterMeasure S+δ := (h₂ S).2
      _ ≤ p.toOuterMeasure S+ε+δ := add_le_add (h₁ S).2 le_rfl
      _ = _ := by rw [add_assoc]

theorem map {α β : Type} {p q : PMF α} {ε : ℝ≥0∞} (h : EventApprox p q ε)
    (f : α → β) : EventApprox (p.map f) (q.map f) ε := by
  intro S
  simpa only [PMF.toOuterMeasure_map_apply] using h (f ⁻¹' S)

private theorem pmf_event_finite {α : Type} (p : PMF α) (S : Set α) :
    p.toOuterMeasure S ≠ ⊤ := by
  rw [PMF.toOuterMeasure_apply]
  exact p.tsum_coe_indicator_ne_top S

/-- Convert an absolute error bound on real event probabilities to an additive
bound on the mission's ENNReal-valued events. -/
theorem ofReal_error {α : Type} {p q : PMF α} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ S, |(p.toOuterMeasure S).toReal - (q.toOuterMeasure S).toReal| ≤ ε) :
    EventApprox p q (ENNReal.ofReal ε) := by
  intro S
  have hp := pmf_event_finite p S
  have hq := pmf_event_finite q S
  obtain ⟨h₁,h₂⟩ := abs_le.mp (h S)
  constructor
  · apply (ENNReal.toReal_le_toReal hp (ENNReal.add_ne_top.mpr ⟨hq,ENNReal.ofReal_ne_top⟩)).1
    rw [ENNReal.toReal_add hq ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε]
    linarith
  · apply (ENNReal.toReal_le_toReal hq (ENNReal.add_ne_top.mpr ⟨hp,ENNReal.ofReal_ne_top⟩)).1
    rw [ENNReal.toReal_add hp ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε]
    linarith

private theorem positive_mass_le {α : Type} {p q : PMF α} {ε : ℝ≥0∞}
    (h : ∀ S : Set α, p.toOuterMeasure S ≤ q.toOuterMeasure S + ε) :
    (∑' x, (p x-q x)) ≤ ε := by
  classical
  let A : Set α := {x | q x < p x}
  have he : q.toOuterMeasure A + (∑' x, (p x-q x)) = p.toOuterMeasure A := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add]
    apply tsum_congr
    intro x
    by_cases hx : q x < p x
    · simp [A, hx, add_comm (q x), tsub_add_cancel_of_le hx.le]
    · have hle : p x ≤ q x := le_of_not_gt hx
      simp [A, hx, tsub_eq_zero_of_le hle]
  exact (ENNReal.add_le_add_iff_left (pmf_event_finite q A)).1 (by rw [he]; exact h A)

private theorem bind_input_le {α β : Type} {p q : PMF α} {ε : ℝ≥0∞}
    (h : ∀ S : Set α, p.toOuterMeasure S ≤ q.toOuterMeasure S + ε)
    (k : α → PMF β) (S : Set β) :
    (p.bind k).toOuterMeasure S ≤ (q.bind k).toOuterMeasure S + ε := by
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  calc
    _ ≤ ∑' x, (q x + (p x-q x)) * (k x).toOuterMeasure S := by
      apply ENNReal.tsum_le_tsum
      intro x
      gcongr
      exact le_add_tsub
    _ = (∑' x, q x * (k x).toOuterMeasure S) + (∑' x, (p x-q x) * (k x).toOuterMeasure S) := by
      simp_rw [add_mul, ENNReal.tsum_add]
    _ ≤ _ := by
      refine add_le_add le_rfl ((ENNReal.tsum_le_tsum ?_).trans (positive_mass_le h))
      intro x
      calc
        _ ≤ (p x-q x) * (k x).toOuterMeasure Set.univ := by
          gcongr
          exact Set.subset_univ S
        _ = p x - q x := by
          rw [(PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _), mul_one]

/-- Applying the same randomized kernel to two laws cannot increase their
additive event error. -/
theorem bind_input {α β : Type} {p q : PMF α} {ε : ℝ≥0∞}
    (h : EventApprox p q ε) (k : α → PMF β) :
    EventApprox (p.bind k) (q.bind k) ε :=
  fun S => ⟨bind_input_le (fun T => (h T).1) k S,bind_input_le (fun T => (h T).2) k S⟩

private theorem bind_kernel_le {α β : Type} (p : PMF α) (f g : α → PMF β) (ε : ℝ≥0∞)
    (h : ∀ x S, (f x).toOuterMeasure S ≤ (g x).toOuterMeasure S + ε) (S : Set β) :
    (p.bind f).toOuterMeasure S ≤ (p.bind g).toOuterMeasure S + ε := by
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  calc
    _ ≤ ∑' x, p x * ((g x).toOuterMeasure S + ε) := by
      apply ENNReal.tsum_le_tsum
      intro x
      gcongr
      exact h x S
    _ = _ := by simp_rw [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- A uniform error bound on each conditional kernel also bounds the error
after averaging over its initial state. -/
theorem bind_kernel {α β : Type} (p : PMF α) {f g : α → PMF β} {ε : ℝ≥0∞}
    (h : ∀ x, EventApprox (f x) (g x) ε) :
    EventApprox (p.bind f) (p.bind g) ε :=
  fun S => ⟨bind_kernel_le p f g ε (fun x T => (h x T).1) S,
    bind_kernel_le p g f ε (fun x T => (h x T).2) S⟩

/-- Sequential sampling adds the error in the input and the uniform error
of the conditional kernel. -/
theorem bind {α β : Type} {p q : PMF α} {f g : α → PMF β} {ε δ : ℝ≥0∞}
    (hpq : EventApprox p q ε) (hfg : ∀ x, EventApprox (f x) (g x) δ) :
    EventApprox (p.bind f) (q.bind g) (ε+δ) :=
  (hpq.bind_input f).trans (bind_kernel q hfg)

/-- Replacing a scalar distribution with an event approximation incurs at
most a linear loss for the mission's actual independent-vector law. -/
theorem iidVec_bound {α : Type} {p q : PMF α} {ε : ℝ≥0∞}
    (h : EventApprox p q ε) (n : ℕ) :
    EventApprox (PPSLattice.iidVec p n) (PPSLattice.iidVec q n) ((n : ℝ≥0∞)*ε) := by
  induction n with
  | zero => exact refl _ _
  | succ n ih =>
    have htail (a : α) : EventApprox
        ((PPSLattice.iidVec p n).map (Fin.cons (α:=fun _ : Fin (n+1) => α) a))
        ((PPSLattice.iidVec q n).map (Fin.cons (α:=fun _ : Fin (n+1) => α) a))
        ((n : ℝ≥0∞)*ε) :=
      EventApprox.map ih (Fin.cons (α:=fun _ : Fin (n+1) => α) a)
    simpa only [PPSLattice.iidVec, Nat.cast_succ, add_mul, one_mul, add_comm ε]
      using EventApprox.bind h htail

/-- A bounded event error entails the corresponding error for any one
outcome of a randomized test. -/
theorem bind_point {α β : Type} {p q : PMF α} {ε : ℝ≥0∞}
    (h : EventApprox p q ε) (test : α → PMF β) (b : β) :
    (p.bind test) b ≤ (q.bind test) b + ε := by
  simpa only [PMF.toOuterMeasure_apply_singleton] using (h.bind_input test {b}).1

/-- Run time-indexed transition kernels, feeding the sampled state of each
step to the next kernel. -/
noncomputable def runKernels {α : Type} (initial : PMF α) (step : ℕ → α → PMF α) : ℕ → PMF α
  | 0 => initial
  | n+1 => (runKernels initial step n).bind (step n)

/-- Adaptive finite experiments accumulate the sum of their per-step
uniform approximation errors. -/
theorem runKernels_bound {α : Type} {p q : PMF α} (f g : ℕ → α → PMF α)
    (ε : ℕ → ℝ≥0∞) (δ : ℝ≥0∞) (h₀ : EventApprox p q δ)
    (h : ∀ n x, EventApprox (f n x) (g n x) (ε n)) (n : ℕ) :
    EventApprox (runKernels p f n) (runKernels q g n)
      (δ + ∑ i ∈ Finset.range n, ε i) := by
  induction n with
  | zero => simpa [runKernels] using h₀
  | succ n ih =>
    simpa only [runKernels, Finset.sum_range_succ, ← add_assoc] using ih.bind (h n)

end EventApprox
end PPSLattice
end PMFEventComposition

section LWEScalarUniform
set_option autoImplicit false

namespace PPSLattice

open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary
open scoped ENNReal

private def finZmodEquiv (q : ℕ) [NeZero q] : Fin q ≃ ZMod q where
  toFun x := (x.val : ZMod q)
  invFun y := ⟨y.val,ZMod.val_lt y⟩
  left_inv x := Fin.ext (ZMod.val_natCast_of_lt x.isLt)
  right_inv y := ZMod.natCast_zmod_val y

/-- The scalar uniform-residue sampler consumes a single fixed-length coin block. -/
def scalarResidue (q : ℕ) (w : Str) : ZMod q :=
  (Word.value w % q : ZMod q)

theorem scalarResidue_fair_event_approx (q b : ℕ) [NeZero q] :
    EventApprox ((AvgPHETH.uniformDist b).map (scalarResidue q)) (uniformZq q)
      (ENNReal.ofReal ((q : ℝ)/(2 : ℝ)^b)) := by
  let : NeZero (2^b) := ⟨by positivity⟩
  let modLaw := (PMF.uniformOfFintype (Fin (2^b))).map
    (residueOfFin (q:=q) (Nat.pos_of_ne_zero (NeZero.ne q)))
  have hMod : EventApprox modLaw (PMF.uniformOfFintype (Fin q)) (ENNReal.ofReal ((q : ℝ)/(2 : ℝ)^b)) := by
    apply EventApprox.ofReal_error (by positivity)
    intro S
    simpa [modLaw] using (uniform_mod_event_error (R:=2^b) (q:=q) S)
  have hImage := hMod.map (finZmodEquiv q)
  have hF :
      (AvgPHETH.uniformDist b).map (scalarResidue q) = modLaw.map (finZmodEquiv q) := by
    have ho := map_uniformOfFintype_equiv (wordSeedEquiv b)
    unfold AvgPHETH.uniformDist modLaw
    rw [PMF.map_comp, PMF.map_comp, ← ho, PMF.map_comp]
    rfl
  rw [hF, uniformZq_is_uniform, ← map_uniformOfFintype_equiv (finZmodEquiv q)]
  exact hImage

/-- The scalar Gaussian sampler after modular reduction. -/
def scalarErrorResidue (q σ T r : ℕ) (w : Str) : ZMod q :=
  (((scalarGaussianOffset σ T r (Word.value w) : ℤ) - (T : ℤ)) : ZMod q)

theorem scalarErrorResidue_fair_event_approx (q σ T r b : ℕ)
    (hσ : 1 ≤ σ) (hT : 2*σ^2 ≤ T) :
    EventApprox ((AvgPHETH.uniformDist b).map (scalarErrorResidue q σ T r))
      (dGaussZq q σ)
      (ENNReal.ofReal (((gaussianWeights σ T r).sum : ℝ)/(2 : ℝ)^b +
        4*(2*(T : ℝ)+1)*((2 : ℝ)⁻¹)^r + 4*((2 : ℝ)⁻¹)^T)) := by
  have h := EventApprox.ofReal_error (by positivity) (scalarGaussianOffset_uniformDist_error σ T r b hσ hT)
  unfold dGaussZq scalarErrorResidue
  rw [← show ((fun z : ℤ => (z : ZMod q)) ∘
      (fun w : Str => (scalarGaussianOffset σ T r (Word.value w) : ℤ) - (T : ℤ))) =
        (fun w => (((scalarGaussianOffset σ T r (Word.value w) : ℤ) - (T : ℤ)) : ZMod q)) by funext w; simp [Function.comp_def, Int.cast_sub],
    ← PMF.map_comp]
  exact h.map _

end PPSLattice
end LWEScalarUniform

section LWESamplerComposition
set_option autoImplicit false

namespace PPSLattice

open scoped ENNReal BigOperators

/-- The exact real-sample arithmetic, stated separately from the sampler
implementations for the matrix, secret, and error vector. -/
noncomputable def lweRealFromMarginals {q n m : ℕ}
    (matrixSource : PMF (Matrix (Fin n) (Fin m) (ZMod q)))
    (secretSource : PMF (Fin n → ZMod q)) (errorSource : PMF (Fin m → ZMod q)) :
    PMF (Matrix (Fin n) (Fin m) (ZMod q) × (Fin m → ZMod q)) :=
  matrixSource.bind fun A =>
    secretSource.bind fun s =>
      errorSource.map fun e => (A, fun j => (∑ i, s i * A i j) + e j)

/-- Sampling each residue of the public matrix and secret to error ε, and
each error coordinate to error η, approximates the exact real LWE law to
$(nm+n)ε+mη$. -/
theorem lweReal_approx_of_scalar {q n m : ℕ} (σ : ℝ) (U E : PMF (ZMod q))
    (ε η : ℝ≥0∞) (hU : EventApprox U (uniformZq q) ε)
    (hE : EventApprox E (dGaussZq q σ) η) :
    EventApprox
      (lweRealFromMarginals ((iidVec (iidVec U m) n).map Matrix.of) (iidVec U n) (iidVec E m))
      (lweSample q n m σ true)
      (((n*m+n : ℕ) : ℝ≥0∞)*ε+(m : ℝ≥0∞)*η) := by
  have hA := ((hU.iidVec_bound m).iidVec_bound n).map
    (Matrix.of : (Fin n → Fin m → ZMod q) → Matrix (Fin n) (Fin m) (ZMod q))
  have hS := hU.iidVec_bound n
  have hZ := hE.iidVec_bound m
  unfold lweRealFromMarginals lweSample uniformMat
  simp only [if_true, PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hh := hA.bind (fun A => hS.bind
    (fun s => hZ.map (fun e => (A, fun j => (∑ i, s i * A i j) + e j))))
  simpa only [Nat.cast_add, Nat.cast_mul, add_mul, mul_assoc, add_assoc] using hh

/-- An inversion test executed on an approximately sampled real challenge
is bounded by its exact distinguishing advantage plus the approximation
error and its false-world success probability. -/
theorem inversion_test_le_advantage {α : Type} (candidate real random : PMF α)
    (test : α → PMF Bool) (ε η : ℝ) (hε : 0 ≤ ε)
    (hApprox : EventApprox candidate real (ENNReal.ofReal ε))
    (hFalse : ((random.bind test) true).toReal ≤ η) :
    ((candidate.bind test) true).toReal ≤
      |((real.bind test) true).toReal - ((random.bind test) true).toReal| + (ε+η) := by
  have hbound := hApprox.bind_point test true
  have hr := (real.bind test).apply_ne_top true
  have hc := (candidate.bind test).apply_ne_top true
  have ht := (ENNReal.toReal_le_toReal hc (ENNReal.add_ne_top.mpr ⟨hr,ENNReal.ofReal_ne_top⟩)).2 hbound
  rw [ENNReal.toReal_add hr ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε] at ht
  have he := le_abs_self (((real.bind test) true).toReal - ((random.bind test) true).toReal)
  linarith

end PPSLattice
end LWESamplerComposition

section LWEFixedSlotSampler
set_option autoImplicit false

namespace PPSLattice

open QAlgorithms.Complexity
open scoped ENNReal BigOperators

private theorem uniform_split_three {α : Type} (a b c : ℕ) (f : Str → Str → Str → α) :
    (AvgPHETH.uniformDist (a+b+c)).map (fun w =>
      f (w.take a) ((w.drop a).take b) ((w.drop a).drop b)) =
      (AvgPHETH.uniformDist a).bind fun xs =>
        (AvgPHETH.uniformDist b).bind fun ys =>
          (AvgPHETH.uniformDist c).map (f xs ys) := by
  have bind_support {β γ : Type} (p : PMF β) {g h : β → PMF γ}
      (hh : ∀ x ∈ p.support, g x = h x) : p.bind g = p.bind h := by
    ext z
    rw [PMF.bind_apply, PMF.bind_apply]
    apply tsum_congr
    intro x
    by_cases hx : x ∈ p.support
    · rw [hh x hx]
    · rw [(PMF.apply_eq_zero_iff _ _).mpr hx, zero_mul, zero_mul]
  rw [Nat.add_assoc, ← uniformDist_append, PMF.map_bind]
  apply bind_support
  intro xs hx
  have hL := uniformDist_support_length a hx
  rw [PMF.map_comp]
  have he :
      (fun w => f (w.take a) ((w.drop a).take b) ((w.drop a).drop b)) ∘ (xs ++ ·) =
        fun rest => f xs (rest.take b) (rest.drop b) := by
    funext rest
    simp only [Function.comp_apply, List.take_left' hL, List.drop_left' hL]
  rw [he, ← uniformDist_append, PMF.map_bind]
  apply bind_support
  intro ys hy
  have hR := uniformDist_support_length b hy
  rw [PMF.map_comp]
  congr 1
  funext zs
  simp only [Function.comp_apply, List.take_left' hR, List.drop_left' hR]

/-- A deterministic fixed-slot LWE sampler. The first slots give public
matrix entries, the next slots give secret residues, and the last slots give
finite-coin Gaussian errors. All output matrices and vectors use the
mission's dimensions. -/
noncomputable def lweFixedSlotSample (q n m σ T r bU bE : ℕ) (w : Str) :
    Matrix (Fin n) (Fin m) (ZMod q) × (Fin m → ZMod q) :=
  let aBits := bU*m*n
  let sBits := bU*n
  let A := Matrix.of
    (sampleFairChunks (sampleFairChunks (scalarResidue q) bU m) (bU*m) n (w.take aBits))
  let s := sampleFairChunks (scalarResidue q) bU n ((w.drop aBits).take sBits)
  let e := sampleFairChunks (scalarErrorResidue q σ T r) bE m ((w.drop aBits).drop sBits)
  (A, fun j => (∑ i, s i * A i j) + e j)

theorem lweFixedSlotSample_law (q n m σ T r bU bE : ℕ) :
    ((AvgPHETH.uniformDist (bU*m*n + bU*n + bE*m)).map (lweFixedSlotSample q n m σ T r bU bE)) =
      lweRealFromMarginals
        ((iidVec (iidVec ((AvgPHETH.uniformDist bU).map (scalarResidue q)) m) n).map Matrix.of)
        (iidVec ((AvgPHETH.uniformDist bU).map (scalarResidue q)) n)
        (iidVec ((AvgPHETH.uniformDist bE).map (scalarErrorResidue q σ T r)) m) := by
  let M : Str → Matrix (Fin n) (Fin m) (ZMod q) := fun w => Matrix.of
    (sampleFairChunks (sampleFairChunks (scalarResidue q) bU m) (bU*m) n w)
  let V : Str → (Fin n → ZMod q) := sampleFairChunks (scalarResidue q) bU n
  let W : Str → (Fin m → ZMod q) := sampleFairChunks (scalarErrorResidue q σ T r) bE m
  change ((AvgPHETH.uniformDist (bU*m*n + bU*n + bE*m)).map
    (fun w => (M (w.take (bU*m*n)), fun j =>
      (∑ i, V ((w.drop (bU*m*n)).take (bU*n)) i * M (w.take (bU*m*n)) i j) +
        W ((w.drop (bU*m*n)).drop (bU*n)) j))) = _
  rw [uniform_split_three (bU*m*n) (bU*n) (bE*m)
    (fun a s e => (M a, fun j => (∑ i, V s i * M a i j) + W e j))]
  have hM :
      (AvgPHETH.uniformDist (bU*m*n)).map M =
        (iidVec (iidVec ((AvgPHETH.uniformDist bU).map (scalarResidue q)) m) n).map Matrix.of := by
    change (AvgPHETH.uniformDist (bU*m*n)).map (Matrix.of ∘
      sampleFairChunks (sampleFairChunks (scalarResidue q) bU m) (bU*m) n) = _
    rw [← PMF.map_comp, sampleFairChunks_law, sampleFairChunks_law]
  have hV : (AvgPHETH.uniformDist (bU*n)).map V =
      iidVec ((AvgPHETH.uniformDist bU).map (scalarResidue q)) n := sampleFairChunks_law _ _ _
  have hW : (AvgPHETH.uniformDist (bE*m)).map W =
      iidVec ((AvgPHETH.uniformDist bE).map (scalarErrorResidue q σ T r)) m :=
    sampleFairChunks_law _ _ _
  unfold lweRealFromMarginals
  rw [← hM, ← hV, ← hW]
  simp [PMF.bind_map, PMF.map_comp, Function.comp_def]

/-- The end-to-end distribution of the deterministic fair-coin LWE sampler
approximates the exact real challenge with the sum of coordinate errors. -/
theorem lweFixedSlotSample_approx {q n m σ T r bU bE : ℕ} [NeZero q]
    (hσ : 1 ≤ σ) (hT : 2*σ^2 ≤ T) :
    EventApprox
      ((AvgPHETH.uniformDist (bU*m*n + bU*n + bE*m)).map
        (lweFixedSlotSample q n m σ T r bU bE))
      (lweSample q n m σ true)
      (((n*m+n : ℕ) : ℝ≥0∞)*ENNReal.ofReal ((q : ℝ)/(2 : ℝ)^bU) +
        (m : ℝ≥0∞)*ENNReal.ofReal (((gaussianWeights σ T r).sum : ℝ)/(2 : ℝ)^bE +
        4*(2*(T : ℝ)+1)*((2 : ℝ)⁻¹)^r + 4*((2 : ℝ)⁻¹)^T)) := by
  rw [lweFixedSlotSample_law]
  exact lweReal_approx_of_scalar σ _ _ _ _ (scalarResidue_fair_event_approx q bU)
    (scalarErrorResidue_fair_event_approx q σ T r bE hσ hT)

end PPSLattice
end LWEFixedSlotSampler

section LWEIndexedSlots
set_option autoImplicit false

namespace PPSLattice

open QAlgorithms.Complexity
open scoped BigOperators

/-- View a fixed-width slot of a shared fair tape by its index. -/
def readSlot (b : ℕ) (w : Str) (i : ℕ) : Str := (w.drop (i*b)).take b

theorem sampleFairChunks_apply {α : Type} (f : Str → α) (b m : ℕ) (w : Str) (i : Fin m) :
    sampleFairChunks f b m w i = f (readSlot b w i.val) := by
  induction m generalizing w with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [sampleFairChunks,readSlot]
    · rw [sampleFairChunks, Fin.cons_succ, ih]
      unfold readSlot
      rw [List.drop_drop]
      have hi : b + j.val*b = j.succ.val*b := by simp [Fin.val_succ, Nat.add_mul, Nat.add_comm]
      rw [hi]

private theorem drop_take_chunk {α : Type} (w : List α) (start width cap : ℕ)
    (h : start+width ≤ cap) :
    (((w.take cap).drop start).take width) = (w.drop start).take width := by
  rw [List.drop_take, List.take_take]
  congr 2
  omega

private theorem index_slot_matrix (q n m b : ℕ) (w : Str) (i : Fin n) (j : Fin m) :
    (sampleFairChunks (sampleFairChunks (scalarResidue q) b m) (b*m) n (w.take (b*m*n)) i) j =
      scalarResidue q (readSlot b w (i.val*m+j.val)) := by
  rw [sampleFairChunks_apply, sampleFairChunks_apply]
  unfold readSlot
  have hj := Nat.mul_le_mul_right b j.isLt
  rw [Nat.succ_mul] at hj
  have hi := Nat.mul_le_mul_right (b*m) i.isLt
  rw [Nat.succ_mul] at hi
  rw [drop_take_chunk _ (j.val*b) b (b*m) (by rwa [Nat.mul_comm m b] at hj),
    List.drop_drop]
  have hb : i.val*(b*m)+j.val*b+b ≤ b*m*n := by
    have hm : j.val*b+b ≤ b*m := by simpa [Nat.mul_comm] using hj
    calc
      _ ≤ i.val*(b*m)+(b*m) := by omega
      _ ≤ _ := by simpa [Nat.mul_comm] using hi
  rw [drop_take_chunk _ _ _ _ hb]
  congr 3
  ring

private theorem index_slot_secret (q n m b : ℕ) (w : Str) (i : Fin n) :
    sampleFairChunks (scalarResidue q) b n ((w.drop (b*m*n)).take (b*n)) i =
      scalarResidue q (readSlot b w (n*m+i.val)) := by
  rw [sampleFairChunks_apply]
  unfold readSlot
  have hi := Nat.mul_le_mul_right b i.isLt
  rw [Nat.succ_mul] at hi
  rw [drop_take_chunk _ _ _ _ (by simpa [Nat.mul_comm] using hi), List.drop_drop]
  congr 3
  ring

private theorem index_slot_error (q n m σ T r b : ℕ) (w : Str) (i : Fin m) :
    sampleFairChunks (scalarErrorResidue q σ T r) b m ((w.drop (b*m*n)).drop (b*n)) i =
      scalarErrorResidue q σ T r (readSlot b w (n*m+n+i.val)) := by
  rw [sampleFairChunks_apply]
  unfold readSlot
  simp only [List.drop_drop]
  congr 3
  ring

/-- The sample expressed using arbitrary access to its disjoint fixed-width
slots. This is an implementation-oriented form of the same pure sample. -/
noncomputable def indexedLWESample (q n m σ T r b : ℕ) (w : Str) :
    Matrix (Fin n) (Fin m) (ZMod q) × (Fin m → ZMod q) :=
  let A := Matrix.of fun i j => scalarResidue q (readSlot b w (i.val*m+j.val))
  let s := fun i : Fin n => scalarResidue q (readSlot b w (n*m+i.val))
  let e := fun j : Fin m => scalarErrorResidue q σ T r (readSlot b w (n*m+n+j.val))
  (A, fun j => (∑ i, s i * A i j) + e j)

theorem lweFixedSlotSample_eq_indexed (q n m σ T r b : ℕ) (w : Str) :
    lweFixedSlotSample q n m σ T r b b w = indexedLWESample q n m σ T r b w := by
  dsimp only [lweFixedSlotSample, indexedLWESample]
  congr 1
  · ext i j
    exact index_slot_matrix q n m b w i j
  · funext j
    simp only [Matrix.of_apply, index_slot_matrix, index_slot_secret, index_slot_error]

end PPSLattice
end LWEIndexedSlots

section GadgetMatrixMachine
set_option autoImplicit false

namespace PPSLattice
namespace GadgetMatrixMachine

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open QAlgorithms.Complexity

abbrev Grid α := α × Str × Str

/-- Map a function across a rectangular grid whose dimensions are given as
lengths of two lists. -/
def cells {α β : Type} (f : (Grid α × ℕ) × ℕ → β) (x : Grid α) : List (List β) :=
  (List.range x.2.1.length).map fun i =>
    (List.range x.2.2.length).map fun j => f ((x, i), j)

theorem poly_cells {α β : Type} [Coding α] [Coding β] [Inhabited β]
    {f : (Grid α × ℕ) × ℕ → β} (hf : Poly f) : Poly (cells f) := by
  unfold cells
  apply Poly.list_map
  · apply Poly.list_map
    · exact hf
    · exact Poly.comp (f := fun xs : Str => List.range xs.length) Poly.list_indices (by fun_prop)
  · exact Poly.comp (f := fun xs : Str => List.range xs.length) Poly.list_indices (by fun_prop)

private theorem poly_clog_two : Poly (Nat.clog 2) := by
  have h : Poly (fun q : ℕ => ((q - 1).bits).length) :=
    Poly.comp (f := List.length) Poly.list_length
      (Poly.comp (f := Nat.bits) (g := fun q : ℕ => q - 1) poly_binaryDigits (by fun_prop))
  exact ⟨h.program.congr _ (fun q => by rw [clog_two_eq_size_pred, Nat.size_eq_bits_len])⟩

private theorem poly_div : Poly (fun x : ℕ × ℕ => x.1 / x.2) := ⟨PolyProgram.natDiv⟩

private def widthClock (q : ℕ) : Str := (q - 1).bits

private theorem widthClock_length (q : ℕ) : (widthClock q).length = Nat.clog 2 q := by
  simp [widthClock, Nat.size_eq_bits_len, clog_two_eq_size_pred]

private theorem poly_widthClock : Poly widthClock := by
  unfold widthClock
  exact Poly.comp (f := Nat.bits) (g := fun q : ℕ => q - 1) poly_binaryDigits (by fun_prop)

/-- Generate the indicated power of two when its position fits in the modulus
width. The input is binary and the output is capped by that width. -/
private def positionPower (p : ℕ × ℕ) : ℕ :=
  Word.value ((List.range (widthClock p.1).length).map (fun i => decide (i = p.2)))

private theorem poly_positionPower : Poly positionPower := by
  have hw : Poly (fun x : ℕ × ℕ => widthClock x.1) :=
    Poly.comp (f := widthClock) poly_widthClock Poly.fst
  have hidx : Poly (fun x : ℕ × ℕ => List.range (widthClock x.1).length) :=
    Poly.comp (f := fun xs : Str => List.range xs.length) Poly.list_indices hw
  have hbit : Poly (fun x : (ℕ × ℕ) × ℕ => decide (x.2 = x.1.2)) := by fun_prop
  exact Poly.comp (f := Word.value) poly_wordValue (Poly.list_map hbit hidx)

private theorem positionPower_eq {q t : ℕ} (ht : t < Nat.clog 2 q) :
    positionPower (q,t) = 2 ^ t := by
  apply Nat.eq_of_testBit_eq
  intro i
  change (Word.value ((List.range (widthClock q).length).map (fun k => decide (k = t)))).testBit i = _
  rw [wordValue_testBit, widthClock_length, Nat.testBit_two_pow]
  by_cases hi : i < Nat.clog 2 q
  · simp [hi, eq_comm]
  · simp [hi, show t ≠ i by omega]

attribute [local fun_prop] poly_clog_two poly_div poly_positionPower poly_testBit

private def gadgetCell (x : (Grid ℕ × ℕ) × ℕ) : ℕ :=
  let k := Nat.clog 2 x.1.1.1
  if x.2 < k * x.1.1.2.1.length ∧ x.2 / k = x.1.2 then
    positionPower (x.1.1.1, x.2 % k)
  else 0

private theorem poly_gadgetCell : Poly gadgetCell := by
  unfold gadgetCell
  let k : (Grid ℕ × ℕ) × ℕ → ℕ := fun x => Nat.clog 2 x.1.1.1
  have hk : Poly k := Poly.comp (f := Nat.clog 2)
    (g := fun x : (Grid ℕ × ℕ) × ℕ => x.1.1.1) poly_clog_two (by fun_prop)
  have hrow : Poly (fun x : (Grid ℕ × ℕ) × ℕ => x.1.2) := by fun_prop
  have hcol : Poly (fun x : (Grid ℕ × ℕ) × ℕ => x.2) := Poly.snd
  have hdiv : Poly (fun x => x.2 / k x) :=
    Poly.comp (f := fun p : ℕ × ℕ => p.1 / p.2) poly_div (Poly.pair hcol hk)
  have hmod : Poly (fun x => x.2 % k x) :=
    Poly.comp (f := fun p : ℕ × ℕ => p.1 % p.2) poly_mod (Poly.pair hcol hk)
  have hbound : Poly (fun x => k x * x.1.1.2.1.length) :=
    Poly.comp (f := fun p : ℕ × ℕ => p.1 * p.2) Poly.nat_mul (Poly.pair hk (by fun_prop))
  have hcondition := Poly.comp (f := fun x : Bool × Bool => x.1 && x.2) Poly.bool_and
    (Poly.pair (Poly.nat_lt_comp hcol hbound) (Poly.nat_eq_comp hdiv hrow))
  have hpow := Poly.comp (f := positionPower) poly_positionPower
    (Poly.pair (show Poly (fun x : (Grid ℕ × ℕ) × ℕ => x.1.1.1) by fun_prop) hmod)
  simpa using (Poly.ite_prop (p := fun x => x.2 < k x * x.1.1.2.1.length ∧ x.2 / k x = x.1.2)
    (by simpa using hcondition) hpow (OAI.MetricKMedian.Binary.Automatic.Poly.const (0 : ℕ)))

/-- Generate the gadget matrix by rows in its canonical residue representation. -/
def gadgetRows : Grid ℕ → List (List ℕ) := cells gadgetCell

theorem poly_gadgetRows : Poly gadgetRows := poly_cells poly_gadgetCell

private theorem map_range_eq_ofFn {α : Type} (n : ℕ) (f : ℕ → α) :
    (List.range n).map f = List.ofFn fun i : Fin n => f i := by
  apply List.ext_getElem <;> simp

theorem gadgetRows_eq {q n m : ℕ} [NeZero q] (rs cs : Str)
    (hrs : rs.length = n) (hcs : cs.length = m) :
    gadgetRows (q,rs,cs) =
      List.ofFn (fun i : Fin n => List.ofFn (fun j : Fin m => (gadget q n m i j).val)) := by
  unfold gadgetRows cells
  simp only [hrs, hcs, map_range_eq_ofFn]
  congr 1
  funext i
  congr 1
  funext j
  unfold gadgetCell gadget
  change (if j.val < Nat.clog 2 q * rs.length ∧ j.val / Nat.clog 2 q = i.val then
    positionPower (q, j.val % Nat.clog 2 q) else 0) =
      (if j.val < Nat.clog 2 q * n ∧ j.val / Nat.clog 2 q = i.val
        then (2 : ZMod q) ^ (j.val % Nat.clog 2 q) else 0).val
  rw [hrs]
  split
  · rename_i h
    have hk : 0 < Nat.clog 2 q := by
      have hpos := h.1
      by_contra hz
      have hz' : Nat.clog 2 q = 0 := by omega
      simp [hz'] at hpos
    have ht := Nat.mod_lt j.val hk
    rw [positionPower_eq ht]
    have hcast : (2 : ZMod q) ^ (j.val % Nat.clog 2 q) =
        ((2 ^ (j.val % Nat.clog 2 q) : ℕ) : ZMod q) := by simp
    rw [hcast, ZMod.val_natCast_of_lt (Nat.pow_lt_of_lt_clog ht)]
  · simp

abbrev NativeMatrix := List (List ℕ)

def entry (p : NativeMatrix × ℕ × ℕ) : ℕ :=
  ((p.1[p.2.1]?).getD [])[p.2.2]?.getD 0

theorem poly_entry : Poly entry := by
  unfold entry
  exact Poly.list_getD_comp 0
    (Poly.list_getD_comp [] (by fun_prop) (by fun_prop)) (by fun_prop)

abbrev InvInput := Grid (ℕ × Str × NativeMatrix)

private def inverseCell (x : (InvInput × ℕ) × ℕ) : ℕ :=
  let k := Nat.clog 2 x.1.1.1.1
  if x.1.2 < k * x.1.1.1.2.1.length then
    if (entry (x.1.1.1.2.2, x.1.2 / k, x.2)).testBit (x.1.2 % k) then 1 else 0
  else 0

private theorem poly_inverseCell : Poly inverseCell := by
  unfold inverseCell
  let k : (InvInput × ℕ) × ℕ → ℕ := fun x => Nat.clog 2 x.1.1.1.1
  have hk : Poly k := Poly.comp (f := Nat.clog 2)
    (g := fun x : (InvInput × ℕ) × ℕ => x.1.1.1.1) poly_clog_two (by fun_prop)
  have hrow : Poly (fun x : (InvInput × ℕ) × ℕ => x.1.2) := by fun_prop
  have hdiv : Poly (fun x => x.1.2 / k x) :=
    Poly.comp (f := fun p : ℕ × ℕ => p.1 / p.2) poly_div (Poly.pair hrow hk)
  have hmod : Poly (fun x => x.1.2 % k x) :=
    Poly.comp (f := fun p : ℕ × ℕ => p.1 % p.2) poly_mod (Poly.pair hrow hk)
  have hbound : Poly (fun x => k x * x.1.1.1.2.1.length) :=
    Poly.comp (f := fun p : ℕ × ℕ => p.1 * p.2) Poly.nat_mul (Poly.pair hk (by fun_prop))
  have hentry : Poly (fun x => entry (x.1.1.1.2.2, x.1.2 / k x, x.2)) :=
    Poly.comp (f := entry) poly_entry (Poly.pair (by fun_prop) (Poly.pair hdiv Poly.snd))
  have hbit : Poly (fun x => (entry (x.1.1.1.2.2, x.1.2 / k x, x.2)).testBit (x.1.2 % k x)) :=
    Poly.comp (f := fun p : ℕ × ℕ => p.1.testBit p.2) poly_testBit (Poly.pair hentry hmod)
  have hz := OAI.MetricKMedian.Binary.Automatic.Poly.const (α := (InvInput × ℕ) × ℕ) (0 : ℕ)
  have ho := OAI.MetricKMedian.Binary.Automatic.Poly.const (α := (InvInput × ℕ) × ℕ) (1 : ℕ)
  simpa using Poly.ite_prop (Poly.nat_lt_comp hrow hbound) (Poly.ite hbit ho hz) hz

/-- Compute gadget-digit decompositions in the canonical residue representation. -/
def inverseRows : InvInput → NativeMatrix := cells inverseCell

theorem poly_inverseRows : Poly inverseRows := poly_cells poly_inverseCell

theorem inverseRows_eq {q n m c : ℕ} (hq : 1 < q) (A : Matrix (Fin n) (Fin c) (ZMod q))
    (ns ms cs : Str) (hns : ns.length = n) (hms : ms.length = m) (hcs : cs.length = c) :
    inverseRows ((q, ns, List.ofFn (fun i : Fin n => List.ofFn fun j : Fin c => (A i j).val)), ms, cs) =
      List.ofFn (fun i : Fin m => List.ofFn (fun j : Fin c => (gadgetInv q n m A i j).val)) := by
  letI : Fact (1 < q) := ⟨hq⟩
  unfold inverseRows cells
  simp only [hms, hcs, map_range_eq_ofFn]
  congr 1
  funext i
  congr 1
  funext j
  unfold inverseCell gadgetInv
  simp only [hns, Matrix.of_apply]
  split
  · rename_i h
    have hi : i.val / Nat.clog 2 q < n := Nat.div_lt_of_lt_mul h
    simp only [entry, List.getElem?_ofFn, hi, j.isLt, dite_true, Option.getD_some]
    split <;> simp [ZMod.val_one]
  · simp

end GadgetMatrixMachine
end PPSLattice
end GadgetMatrixMachine

section ModularDotMachine
set_option autoImplicit false

namespace PPSLattice

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open scoped BigOperators

private def dotStep (x : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ × ℕ :=
  (x.1.1, if x.1.1 = 0 then 0 else (x.1.2 + x.2.1 * x.2.2) % x.1.1)

private theorem dotStep_le (b a : ℕ × ℕ) : (dotStep (b, a)).2 ≤ b.1 := by
  unfold dotStep
  split
  · omega
  · exact (Nat.mod_lt _ (by omega)).le

private theorem dotFold_invariant (xs : List (ℕ × ℕ)) (b : ℕ × ℕ) :
    let r := xs.foldl (fun b a => dotStep (b, a)) b
    r.1 = b.1 ∧ r.2 ≤ max b.1 b.2 := by
  induction xs generalizing b with
  | nil => exact ⟨rfl, le_max_right _ _⟩
  | cons a xs ih =>
    change
      (xs.foldl (fun b a => dotStep (b, a)) (dotStep (b, a))).1 = b.1 ∧
      (xs.foldl (fun b a => dotStep (b, a)) (dotStep (b, a))).2 ≤ max b.1 b.2
    refine ⟨(ih (dotStep (b, a))).1, ((ih (dotStep (b, a))).2).trans ?_⟩
    exact max_le (le_max_left _ _) ((dotStep_le b a).trans (le_max_left _ _))

/-- Evaluate a dot product while reducing each partial sum modulo the modulus.
The total machine returns zero when the modulus is zero. -/
def modularDot (x : ℕ × List (ℕ × ℕ)) : ℕ :=
  (x.2.foldl (fun b a => dotStep (b, a)) (x.1, 0)).2

/-- Row-by-column modular multiplication has a uniform binary polynomial-time implementation. -/
theorem poly_modularDot : Poly modularDot := by
  have hstep : Poly dotStep := by
    unfold dotStep
    fun_prop
  have hfold : Poly (fun p : List (ℕ × ℕ) × (ℕ × ℕ) =>
      p.1.foldl (fun b a => dotStep (b, a)) p.2) := by
    refine ⟨hstep.program.listFold (0,0) (2 * Polynomial.X) ?_⟩
    intro as b pre suf _
    let r := pre.foldl (fun b a => dotStep (b, a)) b
    obtain ⟨hrq, hra⟩ := dotFold_invariant pre b
    change r.1 = b.1 at hrq
    change r.2 ≤ max b.1 b.2 at hra
    have hlength :
        r.2.bits.length ≤ b.1.bits.length + b.2.bits.length := by
      cases le_total b.1 b.2 with
      | inl h =>
        rw [max_eq_right h] at hra
        have hl : r.2.bits.length ≤ b.2.bits.length := by
          simpa only [Nat.size_eq_bits_len] using Nat.size_le_size hra
        omega
      | inr h =>
        rw [max_eq_left h] at hra
        have hl : r.2.bits.length ≤ b.1.bits.length := by
          simpa only [Nat.size_eq_bits_len] using Nat.size_le_size hra
        omega
    change (encodePair Nat.bits Nat.bits r).length ≤
      (2 * Polynomial.X : Polynomial ℕ).eval
        (encodePair (encodeList (encodePair Nat.bits Nat.bits))
          (encodePair Nat.bits Nat.bits) (as, b)).length
    simp only [encodePair_length, hrq, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat]
    omega
  have hin : Poly (fun x : ℕ × List (ℕ × ℕ) => (x.2, (x.1, (0 : ℕ)))) := by
    fun_prop
  unfold modularDot
  exact Poly.comp Poly.snd (Poly.comp hfold hin)

private theorem dotFold_eq {q : ℕ} [NeZero q] (xs : List (ZMod q × ZMod q))
    (acc : ZMod q) :
    ((xs.map (fun p => (p.1.val, p.2.val))).foldl (fun b a => dotStep (b, a))
        (q, acc.val)).2 =
      (xs.foldl (fun b a => b + a.1 * a.2) acc).val := by
  induction xs generalizing acc with
  | nil => rfl
  | cons p xs ih =>
    have hstep : dotStep ((q, acc.val), (p.1.val, p.2.val)) =
        (q, (acc + p.1 * p.2).val) := by
      simp [dotStep, NeZero.ne q, ZMod.val_add, ZMod.val_mul, Nat.add_mod_mod]
    simp only [List.map_cons, List.foldl_cons, hstep, ih]

/-- Decoding residues after a modular dot product agrees with taking the
canonical representative of the dot product in the finite ring. -/
theorem modularDot_val {q : ℕ} [NeZero q] (xs : List (ZMod q × ZMod q)) :
    modularDot (q, xs.map (fun p => (p.1.val, p.2.val))) =
      (xs.foldl (fun b (a : ZMod q × ZMod q) => b + a.1 * a.2) 0).val := by
  simpa [modularDot] using dotFold_eq xs 0

end PPSLattice
end ModularDotMachine

section ModularMatrixMachine
set_option autoImplicit false

namespace PPSLattice

open OAI.MetricKMedian.Binary.Automatic
open scoped BigOperators

/-- Entries of a matrix product, with the left matrix supplied by rows and
the right matrix supplied by columns. The modulus is binary. -/
def modularMatrixMul (x : ℕ × List (List ℕ) × List (List ℕ)) : List (List ℕ) :=
  x.2.1.map fun a => x.2.2.map fun b => modularDot (x.1, a.zip b)

/-- The binary row/column matrix product compiles to a polynomial-time machine. -/
theorem poly_modularMatrixMul : Poly modularMatrixMul := by
  unfold modularMatrixMul
  apply Poly.list_map _ (by fun_prop)
  apply Poly.list_map _ (by fun_prop)
  apply Poly.comp poly_modularDot
  fun_prop

private theorem zip_ofFn {α β : Type} {n : ℕ}
    (f : Fin n → α) (g : Fin n → β) :
    (List.ofFn f).zip (List.ofFn g) = List.ofFn fun i => (f i, g i) := by
  apply List.ext_getElem <;> simp

private theorem foldl_prod_sum {q n : ℕ} (f : Fin n → ZMod q × ZMod q) :
    (List.ofFn f).foldl (fun b a => b + a.1 * a.2) 0 = ∑ i, (f i).1 * (f i).2 := by
  let g : ZMod q × ZMod q → ZMod q := fun a => a.1 * a.2
  change (List.ofFn f).foldl (fun b a => b + g a) 0 = _
  rw [← List.foldl_map (f := g), ← List.sum_eq_foldl, List.map_ofFn]
  exact Fin.sum_ofFn _

/-- The binary row/column program agrees with finite-ring matrix multiplication. -/
theorem modularMatrixMul_val {q a b c : ℕ} [NeZero q]
    (A : Matrix (Fin a) (Fin b) (ZMod q)) (B : Matrix (Fin b) (Fin c) (ZMod q)) :
    modularMatrixMul
        (q, List.ofFn (fun i : Fin a => List.ofFn (fun j : Fin b => (A i j).val)),
            List.ofFn (fun j : Fin c => List.ofFn (fun i : Fin b => (B i j).val))) =
      List.ofFn (fun i : Fin a => List.ofFn (fun j : Fin c => ((A * B) i j).val)) := by
  simp only [modularMatrixMul, List.map_ofFn]
  congr 1
  funext i
  simp only [Function.comp_apply]
  congr 1
  funext j
  simp only [Function.comp_apply]
  rw [zip_ofFn]
  have hl : (List.ofFn fun k : Fin b => ((A i k).val, (B k j).val)) =
      (List.ofFn fun k : Fin b => (A i k, B k j)).map (fun z => (z.1.val, z.2.val)) := by
    rw [List.map_ofFn]
    rfl
  rw [hl, modularDot_val, foldl_prod_sum]
  rfl

end PPSLattice
end ModularMatrixMachine

section NativeNandStepMachine
set_option autoImplicit false

open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary.Automatic
open PPSLattice.GadgetMatrixMachine
open scoped BigOperators

namespace PPSLattice
namespace NativeNandMachine

/-- Make the columns of a row-encoded matrix explicit. -/
def columns (p : Grid NativeMatrix) : NativeMatrix :=
  cells (fun x => entry (x.1.1.1, x.2, x.1.2)) p

theorem poly_columns : Poly columns := by
  unfold columns
  exact poly_cells (Poly.comp (f := entry)
    (g := fun x : (Grid NativeMatrix × ℕ) × ℕ => (x.1.1.1, x.2, x.1.2))
    poly_entry (by fun_prop))

/-- The representative of a finite-ring matrix entry in row order. -/
def matRows {q a b : ℕ} (A : Matrix (Fin a) (Fin b) (ZMod q)) : NativeMatrix :=
  List.ofFn fun i : Fin a => List.ofFn fun j : Fin b => (A i j).val

private theorem map_range_eq_ofFn {α : Type} (n : ℕ) (f : ℕ → α) :
    (List.range n).map f = List.ofFn fun i : Fin n => f i := by
  apply List.ext_getElem <;> simp

theorem matRows_entry {q a b : ℕ} (A : Matrix (Fin a) (Fin b) (ZMod q)) (i : Fin a) (j : Fin b) :
    entry (matRows A, i.val, j.val) = (A i j).val := by
  simp [entry, matRows, i.isLt, j.isLt]

theorem columns_eq {q a b : ℕ} (A : Matrix (Fin a) (Fin b) (ZMod q))
    (as bs : Str) (ha : as.length = a) (hb : bs.length = b) :
    columns (matRows A, bs, as) = matRows A.transpose := by
  unfold columns cells matRows
  simp only [ha, hb, map_range_eq_ofFn]
  congr 1
  funext i
  congr 1
  funext j
  exact matRows_entry A j i

abbrev PairOfMatrices := Grid (ℕ × NativeMatrix × NativeMatrix)

def getOperands (x : (PairOfMatrices × ℕ) × ℕ) : ℕ × ℕ × ℕ :=
  (x.1.1.1.1, entry (x.1.1.1.2.1, x.1.2, x.2),
    entry (x.1.1.1.2.2, x.1.2, x.2))

attribute [local fun_prop] poly_entry

private theorem poly_getOperands : Poly getOperands := by
  unfold getOperands
  fun_prop

/-- Pointwise matrix addition, reduced modulo the given nonzero modulus. -/
def add (p : PairOfMatrices) : NativeMatrix :=
  cells (fun x => let a := getOperands x
    if a.1 = 0 then 0 else (a.2.1 + a.2.2) % a.1) p

/-- Pointwise matrix subtraction with canonical residue inputs. -/
def sub (p : PairOfMatrices) : NativeMatrix :=
  cells (fun x => let a := getOperands x
    if a.1 = 0 then 0 else (a.2.1 + a.1 - a.2.2) % a.1) p

theorem poly_add : Poly add := by
  unfold add
  apply poly_cells
  refine Poly.comp (f := fun x : ℕ × ℕ × ℕ => if x.1 = 0 then 0 else (x.2.1 + x.2.2) % x.1)
    ?_ poly_getOperands
  exact Poly.ite_prop (by fun_prop) (by fun_prop) poly_mod_add

theorem poly_sub : Poly sub := by
  unfold sub
  apply poly_cells
  refine Poly.comp
    (f := fun x : ℕ × ℕ × ℕ => if x.1 = 0 then 0 else (x.2.1 + x.1 - x.2.2) % x.1)
    ?_ poly_getOperands
  exact Poly.ite_prop (by fun_prop) (by fun_prop) poly_mod_sub

private theorem cast_modular_sub {q : ℕ} [NeZero q] (a b : ZMod q) :
    (a.val + q - b.val) % q = (a - b).val := by
  have hle : b.val ≤ a.val + q := by
    have hb := ZMod.val_lt b
    omega
  rw [← ZMod.val_natCast]
  congr 1
  rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
    ZMod.natCast_self, add_zero]

theorem add_eq {q a b : ℕ} [NeZero q] (A B : Matrix (Fin a) (Fin b) (ZMod q))
    (as bs : Str) (ha : as.length = a) (hb : bs.length = b) :
    add ((q, matRows A, matRows B), as, bs) = matRows (A + B) := by
  unfold add cells
  simp only [ha, hb, map_range_eq_ofFn]
  congr 1
  funext i
  congr 1
  funext j
  simp [getOperands, entry, NeZero.ne q, matRows, i.isLt, j.isLt, ZMod.val_add]

theorem sub_eq {q a b : ℕ} [NeZero q] (A B : Matrix (Fin a) (Fin b) (ZMod q))
    (as bs : Str) (ha : as.length = a) (hb : bs.length = b) :
    sub ((q, matRows A, matRows B), as, bs) = matRows (A - B) := by
  unfold sub cells
  simp only [ha, hb, map_range_eq_ofFn]
  congr 1
  funext i
  congr 1
  funext j
  simp [getOperands, entry, NeZero.ne q, matRows, i.isLt, j.isLt, cast_modular_sub]

/-- Clocks for the image rows, gadget width, and expanded input rows. -/
abbrev GateEnv := ℕ × Str × Str × Str
abbrev Wire := NativeMatrix × NativeMatrix × Bool
abbrev State := GateEnv × List Wire

def zeroRows (d : Grid Unit) : NativeMatrix := cells (fun _ => 0) d

theorem poly_zeroRows : Poly zeroRows := by
  unfold zeroRows
  apply poly_cells
  fun_prop

def fallback (env : GateEnv) : Wire :=
  (zeroRows ((), env.2.1, env.2.2.1), zeroRows ((), env.2.2.2, env.2.2.1), false)

attribute [local fun_prop] poly_zeroRows poly_columns poly_add poly_sub poly_gadgetRows
  poly_inverseRows poly_modularMatrixMul

theorem poly_fallback : Poly fallback := by
  unfold fallback
  fun_prop

attribute [local fun_prop] poly_fallback

def nand (p : GateEnv × Wire × Wire) : Wire :=
  let q := p.1.1
  let rows := p.1.2.1
  let cols := p.1.2.2.1
  let expanded := p.1.2.2.2
  let L := p.2.1
  let R := p.2.2
  let G := gadgetRows (q, rows, cols)
  let D := columns (inverseRows ((q, rows, R.1), cols, cols), cols, cols)
  let BH := modularMatrixMul (q, L.1, D)
  let HH := modularMatrixMul (q, L.2.1, D)
  let Z := zeroRows ((), expanded, cols)
  let Hright := if L.2.2 then R.2.1 else Z
  (sub ((q, G, BH), rows, cols), sub ((q, Z, add ((q, HH, Hright), expanded, cols)), expanded, cols),
    !(L.2.2 && R.2.2))

theorem poly_nand : Poly nand := by
  unfold nand
  dsimp
  fun_prop

theorem zeroRows_eq {q a b : ℕ} (as bs : Str) (ha : as.length = a) (hb : bs.length = b) :
    zeroRows ((), as, bs) = matRows (0 : Matrix (Fin a) (Fin b) (ZMod q)) := by
  unfold zeroRows cells matRows
  simp [ha, hb]

theorem mul_eq {q a b c : ℕ} [NeZero q]
    (A : Matrix (Fin a) (Fin b) (ZMod q)) (B : Matrix (Fin b) (Fin c) (ZMod q))
    (bs cs : Str) (hb : bs.length = b) (hc : cs.length = c) :
    modularMatrixMul (q, matRows A, columns (matRows B, cs, bs)) = matRows (A * B) := by
  rw [columns_eq B bs cs hb hc]
  exact modularMatrixMul_val A B

def encodeWire {q n m ell : ℕ} (w : HomEvalNand.EvalWire q n m ell) : Wire :=
  (matRows w.image, matRows w.witness, w.value)

theorem nand_eq {q n m ell : ℕ} [NeZero q] (hq : 1 < q)
    (l r : HomEvalNand.EvalWire q n m ell) (ns ms ws : Str)
    (hn : ns.length = n) (hm : ms.length = m) (hw : ws.length = ell * m) :
    nand ((q, ns, ms, ws), encodeWire l, encodeWire r) = encodeWire (l.nand r) := by
  let D := gadgetInv q n m r.image
  have hg : gadgetRows (q, ns, ms) = matRows (gadget q n m) :=
    gadgetRows_eq ns ms hn hm
  have hd : inverseRows ((q, ns, matRows r.image), ms, ms) = matRows D :=
    inverseRows_eq hq r.image ns ms ms hn hm hm
  have hz : zeroRows ((), ws, ms) = matRows (0 : Matrix (Fin (ell * m)) (Fin m) (ZMod q)) :=
    zeroRows_eq ws ms hw hm
  dsimp only [nand, encodeWire, HomEvalNand.EvalWire.nand, HomEvalNand.imageNand]
  rw [hg, hd, mul_eq l.image D ms ms hm hm, mul_eq l.witness D ms ms hm hm, hz]
  rw [sub_eq _ _ ns ms hn hm]
  cases l.value <;> simp [add_eq _ _ ws ms hw hm, sub_eq _ _ ws ms hw hm,
    D, sub_eq_add_neg, neg_add_rev, add_comm]

end NativeNandMachine
end PPSLattice
end NativeNandStepMachine

section MatrixResidueCodec
set_option autoImplicit false

namespace PPSLattice
namespace MatrixResidueCodec

open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

abbrev Request := ℕ × Str × Str × Str

private theorem poly_clog_two : Poly (Nat.clog 2) := by
  have h : Poly (fun q : ℕ => ((q - 1).bits).length) :=
    Poly.comp (f := List.length) Poly.list_length
      (Poly.comp (f := Nat.bits) (g := fun q : ℕ => q - 1) poly_binaryDigits (by fun_prop))
  exact ⟨h.program.congr _ (fun q => by rw [clog_two_eq_size_pred, Nat.size_eq_bits_len])⟩

private theorem poly_take : Poly (fun x : Str × ℕ => x.1.take x.2) :=
  ⟨PolyProgram.listTake encodeBool false⟩

private theorem poly_drop : Poly (fun x : Str × ℕ => x.1.drop x.2) :=
  ⟨PolyProgram.listDrop encodeBool false⟩

attribute [local fun_prop] poly_clog_two poly_take poly_drop poly_wordValue poly_residueBits

/-- Read a cell in the row-major fixed-width code. Requests carry the row and
column counts as lengths of unary clock lists. Missing bits read as zero. -/
def readCell (p : (Request × ℕ) × ℕ) : ℕ :=
  let width := Nat.clog 2 p.1.1.1
  let colCount := p.1.1.2.2.1.length
  let data := p.1.1.2.2.2
  let row := (data.drop (p.1.2 * (colCount * width))).take (colCount * width)
  Word.value ((row.drop (p.2 * width)).take width)

theorem poly_readCell : Poly readCell := by
  let width : (Request × ℕ) × ℕ → ℕ := fun p => Nat.clog 2 p.1.1.1
  let cols : (Request × ℕ) × ℕ → ℕ := fun p => p.1.1.2.2.1.length
  have hw : Poly width :=
    Poly.comp (f := Nat.clog 2) (g := fun p : (Request × ℕ) × ℕ => p.1.1.1)
      poly_clog_two (by fun_prop)
  have hc : Poly cols := by
    unfold cols
    fun_prop
  have hd : Poly (fun p : (Request × ℕ) × ℕ => p.1.1.2.2.2) := by fun_prop
  have hi : Poly (fun p : (Request × ℕ) × ℕ => p.1.2) := by fun_prop
  have hj : Poly (fun p : (Request × ℕ) × ℕ => p.2) := Poly.snd
  have hlen : Poly (fun p => cols p * width p) :=
    Poly.comp (f := fun x : ℕ × ℕ => x.1 * x.2) Poly.nat_mul (Poly.pair hc hw)
  have hoff : Poly (fun p => p.1.2 * (cols p * width p)) :=
    Poly.comp (f := fun x : ℕ × ℕ => x.1 * x.2) Poly.nat_mul (Poly.pair hi hlen)
  have hrow := Poly.comp (f := fun x : Str × ℕ => x.1.take x.2) poly_take
    (Poly.pair (Poly.comp (f := fun x : Str × ℕ => x.1.drop x.2) poly_drop (Poly.pair hd hoff)) hlen)
  have hcell := Poly.comp (f := fun x : Str × ℕ => x.1.drop x.2) poly_drop
    (Poly.pair hrow (Poly.comp (f := fun x : ℕ × ℕ => x.1 * x.2) Poly.nat_mul (Poly.pair hj hw)))
  exact Poly.comp (f := Word.value) poly_wordValue
    (Poly.comp (f := fun x : Str × ℕ => x.1.take x.2) poly_take (Poly.pair hcell hw))

/-- Decode all cells, producing the residue matrix as a list of rows. -/
def decode (p : Request) : List (List ℕ) :=
  (List.range p.2.1.length).map fun i =>
    (List.range p.2.2.1.length).map fun j => readCell ((p, i), j)

theorem poly_decode : Poly decode := by
  unfold decode
  apply Poly.list_map
  · apply Poly.list_map
    · exact poly_readCell
    · exact Poly.comp (f := fun xs : Str => List.range xs.length) Poly.list_indices (by fun_prop)
  · exact Poly.comp (f := fun xs : Str => List.range xs.length) Poly.list_indices (by fun_prop)

/-- Encode a list of rows as a packed fixed-width bit string. -/
def encode (p : ℕ × List (List ℕ)) : Str :=
  p.2.flatMap fun row => row.flatMap fun x => AvoidPlast.fixedBits (Nat.clog 2 p.1) x

theorem poly_encode : Poly encode := by
  unfold encode
  apply Poly.list_flatMap
  · apply Poly.list_flatMap
    · exact Poly.comp (f := fun x : ℕ × ℕ => AvoidPlast.fixedBits (Nat.clog 2 x.1) x.2)
        (g := fun x : ((ℕ × List (List ℕ)) × List ℕ) × ℕ => (x.1.1.1, x.2))
        poly_residueBits (by fun_prop)
    · fun_prop
  · fun_prop

private theorem flatten_length_fixed {α : Type} {a : ℕ}
    (f : Fin a → List α) (w : ℕ) (hf : ∀ i, (f i).length = w) :
    (List.ofFn f).flatten.length = a * w := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, hf, ih _ (fun _ => hf _)]
    rw [Nat.succ_mul, Nat.add_comm]

private theorem flatten_read_fixed {α : Type} {a : ℕ}
    (f : Fin a → List α) (w : ℕ) (hf : ∀ i, (f i).length = w) (i : Fin a) :
    ((List.ofFn f).flatten.drop (i.val * w)).take w = f i := by
  induction a with
  | zero => exact Fin.elim0 i
  | succ a ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [← hf 0]
    · rw [Fin.val_succ, Nat.succ_mul, Nat.add_comm, ← List.drop_drop, ← hf 0,
        List.drop_left, hf 0]
      exact ih _ (fun k => hf k.succ) j

private theorem length_fixedBits (w v : ℕ) : (AvoidPlast.fixedBits w v).length = w := by
  simp [AvoidPlast.fixedBits]

private theorem length_encVec (q b : ℕ) (v : Fin b → ZMod q) :
    (encVec q v).length = b * Nat.clog 2 q := by
  exact flatten_length_fixed _ _ (fun _ => length_fixedBits _ _)

theorem encode_matrix {q a b : ℕ} (A : Matrix (Fin a) (Fin b) (ZMod q)) :
    encode (q, List.ofFn (fun i : Fin a => List.ofFn fun j : Fin b => (A i j).val)) =
      encMat q A := by
  unfold encode encMat encVec
  simp [List.flatMap, List.map_ofFn, Function.comp_def]

theorem readCell_matrix {q a b : ℕ} [NeZero q] (A : Matrix (Fin a) (Fin b) (ZMod q))
    (rs cs : Str) (_hrs : rs.length = a) (hcs : cs.length = b) (i : Fin a) (j : Fin b) :
    readCell (((q,rs,cs,encMat q A), i.val), j.val) = (A i j).val := by
  simp only [readCell, hcs, encMat]
  rw [flatten_read_fixed (fun i : Fin a => encVec q (A i)) _ (fun _ => length_encVec q b _) i]
  unfold encVec
  rw [flatten_read_fixed (fun j : Fin b => AvoidPlast.fixedBits (Nat.clog 2 q) (A i j).val)
    _ (fun _ => length_fixedBits _ _) j]
  exact wordValue_fixedBits _ _ ((ZMod.val_lt _).trans_le (Nat.le_pow_clog (show 1 < 2 by decide) q))

/-- Decoding a packed matrix returns its canonical residue representatives. -/
theorem decode_matrix {q a b : ℕ} [NeZero q] (A : Matrix (Fin a) (Fin b) (ZMod q))
    (rs cs : Str) (hrs : rs.length = a) (hcs : cs.length = b) :
    decode (q, rs, cs, encMat q A) =
      List.ofFn fun i : Fin a => List.ofFn fun j : Fin b => (A i j).val := by
  have hRange {α : Type} (n : ℕ) (f : ℕ → α) :
      (List.range n).map f = List.ofFn fun i : Fin n => f i := by
    apply List.ext_getElem <;> simp
  unfold decode
  simp only [hrs, hcs, hRange]
  congr 1
  funext i
  congr 1
  funext j
  exact readCell_matrix A rs cs hrs hcs i j

end MatrixResidueCodec
end PPSLattice
end MatrixResidueCodec

section LWEExactTupleProgram
set_option autoImplicit false
open QAlgorithms.Complexity OAI.MetricKMedian.Binary

namespace BeyondDS
namespace ExactTupleProgram

private def stageField (w : Str) : Str := w.flatMap (fun b => [true, b])
private def stageTuple (ws : List Str) : Str := ws.flatMap (fun w => stageField w ++ [false, false])

private def stage : Transducer where
  Q := Option Bool
  initial := none
  next s b := match s with
    | none => (some b, [])
    | some a => if a = b then (none, [true, b]) else if b then (none, [false, false]) else (none, [])
  finish _ := []

private def unfinished (cur : Str) : Str → Str
  | a :: b :: rest =>
    if a = b then unfinished (b :: cur) rest else if b then unfinished [] rest else unfinished cur rest
  | _ => cur.reverse

private theorem stage_run (cur w : Str) :
    stageField cur.reverse ++ stage.run none w =
      stageTuple (untupAux cur w) ++ stageField (unfinished cur w) := by
  match w with
  | [] => simp [stage, stageTuple, Transducer.run, untupAux, unfinished]
  | [a] => simp [stage, stageTuple, Transducer.run, untupAux, unfinished]
  | a :: b :: rest =>
    cases a <;> cases b
    · simpa [stage, stageField, Transducer.run, untupAux, unfinished, List.reverse_cons,
        List.flatMap_append, List.append_assoc] using stage_run (false :: cur) rest
    · have h := stage_run [] rest
      simp [stage, Transducer.run, untupAux, unfinished, stageTuple, List.append_assoc]
      simpa [stageField, stage, stageTuple] using h
    · simpa [stage, Transducer.run, untupAux, unfinished] using stage_run cur rest
    · simpa [stage, stageField, Transducer.run, untupAux, unfinished, List.reverse_cons,
        List.flatMap_append, List.append_assoc] using stage_run (true :: cur) rest
termination_by w.length

private def trim : Transducer where
  Q := Option (Option Bool)
  initial := some none
  next s b := match s with
    | none => (none, [b])
    | some none => (some (some b), [])
    | some (some a) => if b then (some none, []) else (none, [a, b])
  finish _ := []

private theorem trim_copy (w : Str) : trim.run none w = w := by
  induction w with
  | nil => rfl
  | cons b w ih => exact congrArg (b :: ·) ih

private theorem trim_discard_field (w rest : Str) :
    trim.run (some none) ((stageField w).reverse ++ rest) = trim.run (some none) rest := by
  induction w generalizing rest with
  | nil => rfl
  | cons b w ih =>
    simp only [stageField, List.flatMap_cons, List.reverse_append, List.append_assoc] at ih ⊢
    rw [ih]
    rfl

private theorem trim_stageTuple (ws : List Str) :
    trim.run (some none) (stageTuple ws).reverse = (stageTuple ws).reverse := by
  induction ws using List.reverseRecOn with
  | nil => rfl
  | append_singleton ws w _ =>
    simp only [stageTuple, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.reverse_append, List.append_assoc]
    change trim.run (some none) (false :: false :: _) = _
    change false :: false :: trim.run none _ = _
    rw [trim_copy]
    rfl

private def outputFields : Transducer where
  Q := Option Bool
  initial := none
  next s b := match s with
    | none => (some b, [])
    | some a => (none, if a then [true, b] else [false])
  finish _ := []

private theorem outputFields_stage (w rest : Str) :
    outputFields.run none (stageField w ++ [false, false] ++ rest) = quote w ++ outputFields.run none rest := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change true :: b :: outputFields.run none (stageField w ++ [false, false] ++ rest) = _
    rw [ih]
    rfl

private theorem outputFields_tuple (ws : List Str) :
    outputFields.run none (stageTuple ws) = encodeList id ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change outputFields.run none ((stageField w ++ [false,false]) ++ stageTuple ws) = _
    rw [outputFields_stage, ih]
    rfl

/-- A concrete finite-stack program implementing the published tuple parser on every raw word. -/
noncomputable def program : PolyProgram id (encodeList id) untup :=
  ((((stage.program.comp PolyProgram.reverse).comp trim.program).comp PolyProgram.reverse).comp
    outputFields.program).of_word (fun w => by
      have hs := stage_run [] w
      simp only [List.reverse_nil, stageField, List.flatMap_nil, List.nil_append] at hs
      change outputFields.run none
        (trim.run (some none) (stage.run none w).reverse).reverse = _
      rw [show stage.run none w = stageTuple (untup w) ++ stageField (unfinished [] w) from hs]
      rw [List.reverse_append, trim_discard_field, trim_stageTuple, List.reverse_reverse,
        outputFields_tuple])

end ExactTupleProgram

/-- The exact tuple parser in the published binary-machine list representation. -/
noncomputable def untupPolyProgram : PolyProgram id (encodeList id) untup :=
  ExactTupleProgram.program

end BeyondDS
end LWEExactTupleProgram

section LWETuplePacked
set_option autoImplicit false
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

namespace BeyondDS

private def tupleEncodeTransducer : Transducer where
  Q := Bool
  initial := false
  next pending b := if pending then (false, [b,b]) else if b then (true, []) else (false,[false,true])
  finish _ := []

private theorem run_tupleEncode_quote (w rest : Str) :
    tupleEncodeTransducer.run false (quote w ++ rest) =
      selfDelim w ++ tupleEncodeTransducer.run false rest := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change [b,b] ++ tupleEncodeTransducer.run false (quote w ++ rest) = _
    rw [ih]
    rfl

private theorem run_tupleEncode (ws : List Str) :
    tupleEncodeTransducer.run false (encodeList id ws) = tup ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change tupleEncodeTransducer.run false (quote w ++ encodeList id ws) = _
    exact (run_tupleEncode_quote w _).trans (congrArg (selfDelim w ++ ·) ih)

/-- The stock binary-machine encoder for the published tuple encoding. -/
noncomputable def tupPolyProgram : PolyProgram (encodeList id) id tup :=
  tupleEncodeTransducer.program.recode (encodeList id) (fun _ => rfl) run_tupleEncode

/-- The published tuple parser in the stock element-wise Boolean list encoding. -/
noncomputable def untupPolyProgramPacked : PolyProgram id
    (encodeList (encodeList encodeBool)) untup :=
  (untupPolyProgram.comp (BooleanLists.packProgram.listMap [])).congr _ (fun w => List.map_id (untup w))

/-- Serialize a tuple held in the stock element-wise Boolean list encoding. -/
noncomputable def tupPolyProgramPacked : PolyProgram (encodeList (encodeList encodeBool)) id tup :=
  ((BooleanLists.unpackProgram.listMap []).comp tupPolyProgram).congr _ (fun w => by simp)

end BeyondDS
end LWETuplePacked

section LWENativeSlotSampler
set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace PPSLattice
namespace NativeLWESampler

open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open GadgetMatrixMachine
open NativeNandMachine (columns poly_columns)

abbrev Plan := (ℕ × ℕ) × Str × Str × Str × Str × Str
abbrev Input := Plan × Str

private def q (p : Plan) : ℕ := p.1.1
private def sigma (p : Plan) : ℕ := p.1.2
private def rows (p : Plan) : Str := p.2.1
private def cols (p : Plan) : Str := p.2.2.1
private def threshold (p : Plan) : Str := p.2.2.2.1
private def precision (p : Plan) : Str := p.2.2.2.2.1
private def width (p : Plan) : Str := p.2.2.2.2.2

@[local fun_prop] private theorem poly_q : Poly q := by unfold q; fun_prop
@[local fun_prop] private theorem poly_sigma : Poly sigma := by unfold sigma; fun_prop
@[local fun_prop] private theorem poly_rows : Poly rows := by unfold rows; fun_prop
@[local fun_prop] private theorem poly_cols : Poly cols := by unfold cols; fun_prop
@[local fun_prop] private theorem poly_threshold : Poly threshold := by unfold threshold; fun_prop
@[local fun_prop] private theorem poly_precision : Poly precision := by unfold precision; fun_prop
@[local fun_prop] private theorem poly_width : Poly width := by unfold width; fun_prop

private def slot (p : Input × ℕ) : Str :=
  (p.1.2.drop (p.2 * (width p.1.1).length)).take (width p.1.1).length

private theorem poly_slot : Poly slot := by
  let hW : Input × ℕ → ℕ := fun p => (width p.1.1).length
  have hw : Poly hW := by dsimp [hW]; fun_prop
  have hstart : Poly (fun p : Input × ℕ => p.2 * hW p) :=
    Poly.comp (f := fun p : ℕ × ℕ => p.1 * p.2) Poly.nat_mul (Poly.pair Poly.snd hw)
  have hdrop : Poly (fun p : Input × ℕ => p.1.2.drop (p.2 * hW p)) :=
    Poly.comp (f := fun p : Str × ℕ => p.1.drop p.2) ⟨PolyProgram.listDrop encodeBool false⟩
      (Poly.pair (by fun_prop) hstart)
  exact Poly.comp (f := fun p : Str × ℕ => p.1.take p.2) ⟨PolyProgram.listTake encodeBool false⟩
    (Poly.pair hdrop hw)

private def uniformSlot (p : Input × ℕ) : ℕ := Word.value (slot p) % q p.1.1

private theorem poly_uniformSlot : Poly uniformSlot :=
  Poly.comp (f := fun p : ℕ × ℕ => p.1 % p.2) poly_mod
    (Poly.pair (Poly.comp (f := Word.value) poly_wordValue poly_slot) (by fun_prop))

private def gaussianSlot (p : Input × ℕ) : ℕ :=
  let plan := p.1.1
  let cutoff := (threshold plan).length
  let x := scalarGaussianOffset (sigma plan) cutoff (precision plan).length (Word.value (slot p))
  ((x + q plan * (cutoff + 1)) - cutoff) % q plan

private theorem poly_gaussianSlot : Poly gaussianSlot := by
  let cutoff : Input × ℕ → ℕ := fun p => (threshold p.1.1).length
  let modulus : Input × ℕ → ℕ := fun p => q p.1.1
  have hc : Poly cutoff := by unfold cutoff; fun_prop
  have hq : Poly modulus := by unfold modulus; fun_prop
  have hs : Poly (fun p : Input × ℕ => sigma p.1.1) := by fun_prop
  have hcl : Poly (fun p : Input × ℕ => threshold p.1.1) := by fun_prop
  have hp : Poly (fun p : Input × ℕ => precision p.1.1) := by fun_prop
  let y : Input × ℕ → ℕ := fun p =>
    scalarGaussianOffset (sigma p.1.1) (cutoff p) (precision p.1.1).length (Word.value (slot p))
  have hy : Poly y := Poly.comp (f := fun z : (ℕ × Clock × Clock) × Clock =>
      scalarGaussianOffset z.1.1 z.1.2.1.length z.1.2.2.length (Word.value z.2))
      scalarGaussianOffset_clock_poly (Poly.pair (Poly.pair hs (Poly.pair hcl hp)) poly_slot)
  have hval : Poly (fun p : Input × ℕ => y p + modulus p * (cutoff p + 1) - cutoff p) := by
    have hplus : Poly (fun p : Input × ℕ => cutoff p + 1) :=
      Poly.comp (f := fun z : ℕ × ℕ => z.1+z.2) Poly.nat_add
        (Poly.pair hc (Automatic.Poly.const (1 : ℕ)))
    have hmul := Poly.comp (f := fun z : ℕ × ℕ => z.1*z.2) Poly.nat_mul (Poly.pair hq hplus)
    have hadd := Poly.comp (f := fun z : ℕ × ℕ => z.1+z.2) Poly.nat_add (Poly.pair hy hmul)
    exact Poly.comp (f := fun z : ℕ × ℕ => z.1-z.2) Poly.nat_sub (Poly.pair hadd hc)
  exact Poly.comp (f := fun z : ℕ × ℕ => z.1%z.2) poly_mod (Poly.pair hval hq)

private def matrixRows (p : Input) : NativeMatrix :=
  cells (fun x => uniformSlot (x.1.1.1, x.1.2*(cols x.1.1.1.1).length+x.2))
    (p, rows p.1, cols p.1)

private theorem poly_matrixRows : Poly matrixRows := by
  let f (x : (Grid Input × ℕ) × ℕ) :=
    uniformSlot (x.1.1.1, x.1.2*(cols x.1.1.1.1).length+x.2)
  have hf : Poly f := by
    unfold f
    exact Poly.comp (f := uniformSlot)
      (g := fun x : (Grid Input × ℕ) × ℕ => (x.1.1.1, x.1.2*(cols x.1.1.1.1).length+x.2))
      poly_uniformSlot (by fun_prop)
  exact Poly.comp (f := cells f) (poly_cells hf) (by fun_prop)

private def secretRow (p : Input) : List ℕ :=
  (List.range (rows p.1).length).map fun j =>
    uniformSlot (p, (rows p.1).length * (cols p.1).length + j)

private theorem poly_secretRow : Poly secretRow := by
  have hi := Poly.comp (f := fun xs : Str => List.range xs.length) Poly.list_indices
    (show Poly (fun p : Input => rows p.1) by fun_prop)
  exact Poly.list_map (Poly.comp (f := uniformSlot)
    (g := fun p : Input × ℕ => (p.1, (rows p.1.1).length * (cols p.1.1).length + p.2))
    poly_uniformSlot (by fun_prop)) hi

private def errorRow (p : Input) : List ℕ :=
  (List.range (cols p.1).length).map fun j =>
    gaussianSlot (p, (rows p.1).length * (cols p.1).length + (rows p.1).length + j)

private theorem poly_errorRow : Poly errorRow := by
  have hi := Poly.comp (f := fun xs : Str => List.range xs.length) Poly.list_indices
    (show Poly (fun p : Input => cols p.1) by fun_prop)
  exact Poly.list_map (Poly.comp (f := gaussianSlot)
    (g := fun p : Input × ℕ => (p.1, (rows p.1.1).length * (cols p.1.1).length +
      (rows p.1.1).length + p.2)) poly_gaussianSlot (by fun_prop)) hi

private def productRow (p : Input) : List ℕ :=
  (modularMatrixMul (q p.1, [secretRow p],
      columns (matrixRows p, cols p.1, rows p.1))).headD []

attribute [local fun_prop] poly_matrixRows poly_secretRow poly_errorRow
  poly_columns poly_modularMatrixMul

private theorem poly_productRow : Poly productRow := by
  have hp : Poly (fun p : Input => modularMatrixMul
      (q p.1, [secretRow p], columns (matrixRows p, cols p.1, rows p.1))) := by
    fun_prop
  rw [show productRow = fun p : Input => (modularMatrixMul
    (q p.1, [secretRow p], columns (matrixRows p, cols p.1, rows p.1))).head?.getD [] by
    funext p
    simp [productRow]]
  exact Poly.list_head_comp [] hp

private def syndrome (p : Input) : List ℕ :=
  ((productRow p).zip (errorRow p)).map fun ab => (ab.1+ab.2)%(q p.1)

private theorem poly_syndrome : Poly syndrome := by
  have hs : Poly (fun p : Input => (productRow p).zip (errorRow p)) :=
    Poly.comp (f := fun x : List ℕ × List ℕ => x.1.zip x.2) Poly.list_zip
      (Poly.pair poly_productRow poly_errorRow)
  exact Poly.list_map (Poly.comp (f := fun a : ℕ × ℕ × ℕ => (a.2.1+a.2.2)%a.1)
    (g := fun p : Input × ℕ × ℕ => (q p.1.1,p.2)) poly_mod_add (by fun_prop)) hs

/-- Output the two packed matrix fields for a fixed-slot binary LWE sample. -/
def encodeSample (p : Input) : Str × Str :=
  (MatrixResidueCodec.encode (q p.1, matrixRows p),
    MatrixResidueCodec.encode (q p.1, [syndrome p]))

attribute [local fun_prop] poly_syndrome MatrixResidueCodec.poly_encode

theorem encodeSample_poly : Poly encodeSample := by unfold encodeSample; fun_prop

private theorem map_range_eq_ofFn {α : Type} (n : ℕ) (f : ℕ → α) :
    (List.range n).map f = List.ofFn fun i : Fin n => f i := by
  apply List.ext_getElem <;> simp

private theorem uniformSlot_val (p : Input × ℕ) :
    uniformSlot p = (scalarResidue (q p.1.1) (readSlot (width p.1.1).length p.1.2 p.2)).val := by
  simp [uniformSlot, slot, scalarResidue, readSlot, ZMod.val_natCast]

private theorem gaussianSlot_val (p : Input × ℕ) [NeZero (q p.1.1)] :
    gaussianSlot p = (scalarErrorResidue (q p.1.1) (sigma p.1.1)
      (threshold p.1.1).length (precision p.1.1).length
      (readSlot (width p.1.1).length p.1.2 p.2)).val := by
  let T := (threshold p.1.1).length
  let x := scalarGaussianOffset (sigma p.1.1) T (precision p.1.1).length (Word.value (slot p))
  let Q := q p.1.1
  have hQ : 1 ≤ Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have ht : T ≤ x+Q*(T+1) := by
    have h := Nat.mul_le_mul_right (T+1) hQ
    simp only [one_mul] at h
    omega
  calc
    gaussianSlot p = ((x+Q*(T+1)-T : ℕ) : ZMod Q).val := (ZMod.val_natCast Q _).symm
    _ = _ := by
      congr 1
      rw [Nat.cast_sub ht]
      simp [x, Q, T, slot, readSlot, scalarErrorResidue]

private noncomputable def ringMatrix (p : Input) :
    Matrix (Fin (rows p.1).length) (Fin (cols p.1).length) (ZMod (q p.1)) :=
  Matrix.of fun i j => scalarResidue (q p.1)
    (readSlot (width p.1).length p.2 (i.val*(cols p.1).length+j.val))

private noncomputable def ringSecret (p : Input) :
    Matrix (Fin 1) (Fin (rows p.1).length) (ZMod (q p.1)) :=
  Matrix.of fun _ i => scalarResidue (q p.1)
    (readSlot (width p.1).length p.2 ((rows p.1).length * (cols p.1).length+i.val))

private noncomputable def ringError (p : Input) :
    Fin (cols p.1).length → ZMod (q p.1) :=
  fun j => scalarErrorResidue (q p.1) (sigma p.1) (threshold p.1).length
    (precision p.1).length
    (readSlot (width p.1).length p.2
      ((rows p.1).length * (cols p.1).length + (rows p.1).length+j.val))

private theorem matrixRows_eq (p : Input) : matrixRows p = NativeNandMachine.matRows (ringMatrix p) := by
  simp only [matrixRows, cells, map_range_eq_ofFn, NativeNandMachine.matRows]
  congr 1
  funext i
  congr 1
  funext j
  exact uniformSlot_val (p, i.val*(cols p.1).length+j.val)

private theorem secretRow_eq (p : Input) :
    [secretRow p] = NativeNandMachine.matRows (ringSecret p) := by
  simp only [secretRow, map_range_eq_ofFn, NativeNandMachine.matRows, List.ofFn_succ, List.ofFn_zero]
  congr 2
  funext i
  exact uniformSlot_val (p, (rows p.1).length*(cols p.1).length+i.val)

private theorem productRow_eq (p : Input) [NeZero (q p.1)] :
    productRow p = List.ofFn fun j => ((ringSecret p * ringMatrix p) 0 j).val := by
  rw [productRow, secretRow_eq, matrixRows_eq,
    NativeNandMachine.mul_eq (ringSecret p) (ringMatrix p) (rows p.1) (cols p.1) rfl rfl]
  simp [NativeNandMachine.matRows, List.ofFn_succ]

private theorem errorRow_eq (p : Input) [NeZero (q p.1)] :
    errorRow p = List.ofFn fun j => (ringError p j).val := by
  simp only [errorRow, map_range_eq_ofFn, ringError]
  congr 1
  funext j
  apply gaussianSlot_val

private theorem syndrome_eq (p : Input) [NeZero (q p.1)] :
    syndrome p = List.ofFn fun j => (((ringSecret p * ringMatrix p) 0 j)+ringError p j).val := by
  rw [syndrome, productRow_eq, errorRow_eq]
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    have hi : i < (cols p.1).length := by simpa using h₂
    simp [ZMod.val_add]

private theorem encodeVec_ofRow {q m : ℕ} (f : Fin m → ZMod q) :
    MatrixResidueCodec.encode (q, [List.ofFn fun j => (f j).val]) = encVec q f := by
  simp [MatrixResidueCodec.encode, encVec, List.flatMap, List.map_ofFn, Function.comp_def]

/-- The two outputs are exactly the mission’s row-major matrix and vector encodings
of the fixed-slot finite-coin LWE experiment. -/
theorem encodeSample_eq (p : Input) [NeZero (q p.1)] :
    let out := lweFixedSlotSample (q p.1) (rows p.1).length (cols p.1).length (sigma p.1)
      (threshold p.1).length (precision p.1).length (width p.1).length (width p.1).length p.2
    encodeSample p = (encMat (q p.1) out.1, encVec (q p.1) out.2) := by
  rw [lweFixedSlotSample_eq_indexed, encodeSample, matrixRows_eq, syndrome_eq, encodeVec_ofRow]
  rw [show MatrixResidueCodec.encode (q p.1, NativeNandMachine.matRows (ringMatrix p)) =
    encMat (q p.1) (ringMatrix p) from MatrixResidueCodec.encode_matrix _]
  simp [indexedLWESample, ringMatrix, ringSecret, ringError, Matrix.mul_apply]

theorem encodeSample_clock_eq (Q S : ℕ) [NeZero Q] (ns ms ts rs bs tape : Str) :
    let out := lweFixedSlotSample Q ns.length ms.length S ts.length rs.length bs.length bs.length tape
    encodeSample (((Q,S),ns,ms,ts,rs,bs),tape) = (encMat Q out.1,encVec Q out.2) := by
  let p : Input := (((Q,S),ns,ms,ts,rs,bs),tape)
  letI : NeZero (q p.1) := ‹NeZero Q›
  exact encodeSample_eq p

end NativeLWESampler
end PPSLattice
end LWENativeSlotSampler

section LWESlotRates
set_option autoImplicit false

namespace PPSLattice

open QAlgorithms.Complexity
open scoped ENNReal

/-- Finite approximation parameters at security dimension (n). -/
def lweCutoff (σ n : ℕ) : ℕ := 2*σ^2+n
def lwePrecision (σ n : ℕ) : ℕ := (2*lweCutoff σ n+1).size+n
def lweSlotWidth (q σ n : ℕ) : ℕ := q.size + (2*lweCutoff σ n+1).size + lwePrecision σ n+n

private theorem div_powTwo_le (x d k : ℕ) (hx : x ≤ 2^d) :
    (x : ℝ) / (2 : ℝ)^(d+k) ≤ ((2 : ℝ)⁻¹)^k := by
  have hp : (0 : ℝ) < 2^(d+k) := by positivity
  apply (div_le_iff₀ hp).2
  rw [inv_pow, pow_add]
  have he : (2 : ℝ)^k ≠ 0 := by positivity
  calc
    (x : ℝ) ≤ (2 : ℝ)^d := by exact_mod_cast hx
    _ = ((2 : ℝ)^k)⁻¹ * (2^d * 2^k) := by field_simp

private theorem width_le_div (x k b : ℕ) (hb : x.size + k ≤ b) :
    (x : ℝ)/(2 : ℝ)^b ≤ ((2 : ℝ)⁻¹)^k := by
  apply (div_le_div_of_nonneg_left (by positivity)
    (show (0 : ℝ) < 2^(x.size+k) by positivity)
    (pow_le_pow_right₀ (by norm_num) hb)).trans
  exact div_powTwo_le x x.size k (Nat.lt_size_self x).le

theorem lweUniform_slot_error (q σ k : ℕ) :
    (q : ℝ)/(2 : ℝ)^lweSlotWidth q σ k ≤ ((2 : ℝ)⁻¹)^k := by
  apply width_le_div
  unfold lweSlotWidth
  omega

theorem lweGaussian_slot_error (q σ k : ℕ) :
    let T := lweCutoff σ k
    let r := lwePrecision σ k
    let b := lweSlotWidth q σ k
    ((gaussianWeights σ T r).sum : ℝ)/(2 : ℝ)^b +
      4*(2*(T : ℝ)+1)*((2 : ℝ)⁻¹)^r + 4*((2 : ℝ)⁻¹)^T ≤
      9*((2 : ℝ)⁻¹)^k := by
  let T := lweCutoff σ k
  let r := lwePrecision σ k
  let b := lweSlotWidth q σ k
  change ((gaussianWeights σ T r).sum : ℝ)/(2 : ℝ)^b +
      4*(2*(T : ℝ)+1)*((2 : ℝ)⁻¹)^r + 4*((2 : ℝ)⁻¹)^T ≤ _
  have ht : k ≤ T := by dsimp [T, lweCutoff]; omega
  have ht' : ((2 : ℝ)⁻¹)^T ≤ ((2 : ℝ)⁻¹)^k :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) ht
  have hRound := div_powTwo_le (2*T+1) (2*T+1).size k (Nat.lt_size_self _).le
  have hRound' : (2*(T : ℝ)+1)*((2 : ℝ)⁻¹)^r ≤ ((2 : ℝ)⁻¹)^k := by
    simpa only [r, T, lwePrecision, div_eq_mul_inv, inv_pow, Nat.cast_add,
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hRound
  let d := (2*T+1).size+r
  have hs : (gaussianWeights σ T r).sum ≤ 2^d := by
    dsimp only [d]
    rw [pow_add]
    exact (gaussianWeights_sum_le σ T r).trans (Nat.mul_le_mul_right _ (Nat.lt_size_self _).le)
  have hb : d+k ≤ b := by dsimp only [d, b, T, r, lweSlotWidth]; omega
  have hTicket : ((gaussianWeights σ T r).sum : ℝ)/(2 : ℝ)^b ≤ ((2 : ℝ)⁻¹)^k := by
    apply (div_le_div_of_nonneg_left (by positivity)
      (show (0 : ℝ) < 2^(d+k) by positivity) (pow_le_pow_right₀ (by norm_num) hb)).trans
    exact div_powTwo_le _ _ _ hs
  linarith

/-- One finite fair tape is sufficient for the exact-dimensional LWE sample,
with polynomially many coordinates times an exponentially small event error. -/
theorem lweFixedSlotSample_exponential (q σ k m : ℕ) [NeZero q] (hσ : 1 ≤ σ) :
    let T := lweCutoff σ k
    let r := lwePrecision σ k
    let b := lweSlotWidth q σ k
    EventApprox
      ((AvgPHETH.uniformDist (b*m*k+b*k+b*m)).map (lweFixedSlotSample q k m σ T r b b))
      (lweSample q k m σ true)
      (((k*m+k : ℕ) : ℝ≥0∞)*ENNReal.ofReal (((2 : ℝ)⁻¹)^k) +
        (m : ℝ≥0∞)*ENNReal.ofReal (9*((2 : ℝ)⁻¹)^k)) := by
  dsimp only
  refine fun S => ?_
  have hT : 2*σ^2 ≤ lweCutoff σ k := by simp [lweCutoff]
  obtain ⟨ha,hb⟩ := lweFixedSlotSample_approx (T:=lweCutoff σ k) (r:=lwePrecision σ k)
    (bU:=lweSlotWidth q σ k) (bE:=lweSlotWidth q σ k) hσ hT S
  have hε := add_le_add
    (mul_le_mul_right (ENNReal.ofReal_le_ofReal (lweUniform_slot_error q σ k))
      (↑(k*m+k : ℕ) : ℝ≥0∞))
    (mul_le_mul_right (ENNReal.ofReal_le_ofReal (lweGaussian_slot_error q σ k)) (m : ℝ≥0∞))
  exact ⟨ha.trans (add_le_add_right hε _),hb.trans (add_le_add_right hε _)⟩

end PPSLattice
end LWESlotRates

section LWEFixedSupport
set_option autoImplicit false

namespace PPSLattice

open QAlgorithms.Complexity
open scoped BigOperators

/-- The finite error alphabet of the truncated sampler, after modular reduction. -/
noncomputable def lweErrorAlphabet (q T : ℕ) : Finset (ZMod q) :=
  (Finset.Icc (-(T : ℤ)) (T : ℤ)).image fun z : ℤ => (z : ZMod q)

theorem lweErrorAlphabet_card_le (q T : ℕ) : (lweErrorAlphabet q T).card ≤ 2*T+1 := by
  unfold lweErrorAlphabet
  apply Finset.card_image_le.trans
  rw [Int.card_Icc]
  omega

theorem scalarErrorResidue_mem_alphabet (q σ T r : ℕ) (w : Str) :
    scalarErrorResidue q σ T r w ∈ lweErrorAlphabet q T := by
  let z := (scalarGaussianOffset σ T r (OAI.MetricKMedian.Binary.Word.value w) : ℤ) - (T : ℤ)
  have hz : z.natAbs ≤ T := scalarGaussianOffset_short _ _ _ _
  have habs : |z| ≤ (T : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hz
  exact Finset.mem_image.mpr ⟨z, Finset.mem_Icc.mpr (abs_le.mp habs), by
    simp [z, scalarErrorResidue]⟩

/-- Every tape yields a valid short-error syndrome, for the same public matrix
as the first component of the fixed-slot sample. -/
theorem lweFixedSlotSample_short (q n m σ T r b : ℕ) (w : Str) :
    let out := lweFixedSlotSample q n m σ T r b b w
    ∃ s : Fin n → ZMod q, ∃ e : Fin m → ZMod q,
      (∀ j, e j ∈ lweErrorAlphabet q T) ∧
      ∀ j, out.2 j = (∑ i, s i * out.1 i j) + e j := by
  rw [lweFixedSlotSample_eq_indexed]
  exact ⟨fun i => scalarResidue q (readSlot b w (n*m+i.val)),
    fun j => scalarErrorResidue q σ T r (readSlot b w (n*m+n+j.val)),
    fun j => scalarErrorResidue_mem_alphabet _ _ _ _ _, fun _ => rfl⟩

end PPSLattice
end LWEFixedSupport

section LWEFiniteChallenge
set_option autoImplicit false

namespace PPSLattice

open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open scoped ENNReal BigOperators

/-- The serialized observation consumed by the mission's LWE distinguisher. -/
def lweWire {n m : ℕ} (q : ℕ) (p : Matrix (Fin n) (Fin m) (ZMod q) × (Fin m → ZMod q)) : Str :=
  BeyondDS.tup [encMat q p.1,encVec q p.2]

namespace NativeLWESampler

/-- Compute one encoded LWE challenge from an explicit parameter plan and fair tape.
The two binary integers carry the modulus and Gaussian width. The five clock
lengths carry dimensions, cutoff, precision, and slot width. -/
def challenge (p : Input) : Str :=
  let z := encodeSample p
  BeyondDS.tup [z.1,z.2]

theorem challenge_poly : Poly challenge := by
  have hTup : Poly BeyondDS.tup := ⟨BeyondDS.tupPolyProgramPacked.comp BooleanLists.packProgram⟩
  have hFields : Poly (fun x : Str × Str => [x.1,x.2]) := by fun_prop
  exact Poly.comp (f := BeyondDS.tup) hTup (Poly.comp hFields encodeSample_poly)

/-- Parameter plan for the finite-coin challenge at dimension `n`. -/
def finitePlan (q σ n m : ℕ) : Plan :=
  ((q,σ), List.replicate n false, List.replicate m false,
     List.replicate (lweCutoff σ n) false, List.replicate (lwePrecision σ n) false,
     List.replicate (lweSlotWidth q σ n) false)

theorem challenge_eq (q σ n m : ℕ) [NeZero q] (tape : Str) :
    challenge (finitePlan q σ n m,tape) =
      lweWire q (lweFixedSlotSample q n m σ (lweCutoff σ n)
        (lwePrecision σ n) (lweSlotWidth q σ n) (lweSlotWidth q σ n) tape) := by
  unfold challenge
  have h := encodeSample_clock_eq q σ
    (List.replicate n false) (List.replicate m false) (List.replicate (lweCutoff σ n) false)
    (List.replicate (lwePrecision σ n) false) (List.replicate (lweSlotWidth q σ n) false) tape
  simp only [List.length_replicate] at h
  unfold finitePlan
  rw [h]
  exact congrArg₂ (fun a b => lweWire q (lweFixedSlotSample q a b σ (lweCutoff σ n)
    (lwePrecision σ n) (lweSlotWidth q σ n) (lweSlotWidth q σ n) tape))
    List.length_replicate List.length_replicate

def challengeCoinCount (q σ n m : ℕ) : ℕ :=
  let b := lweSlotWidth q σ n
  b*m*n+b*n+b*m

/-- An implemented fair-coin sampler approximates the exact serialized real
LWE observation, with a bound in terms of the number of coordinates. -/
theorem challenge_approx (q σ n m : ℕ) [NeZero q] (hσ : 1 ≤ σ) :
    EventApprox
      ((AvgPHETH.uniformDist (challengeCoinCount q σ n m)).map
        (fun tape => challenge (finitePlan q σ n m,tape)))
      ((lweSample q n m σ true).map (lweWire q))
      (((n*m+n : ℕ) : ℝ≥0∞)*ENNReal.ofReal (((2 : ℝ)⁻¹)^n) +
        (m : ℝ≥0∞)*ENNReal.ofReal (9*((2 : ℝ)⁻¹)^n)) := by
  have h := (lweFixedSlotSample_exponential q σ n m hσ).map (lweWire q)
  rw [PMF.map_comp] at h
  simpa only [challenge_eq, challengeCoinCount, Function.comp_def] using h

end NativeLWESampler
end PPSLattice
end LWEFiniteChallenge

section LWEInverterWrapper
set_option autoImplicit false

namespace PPSLattice

open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

/-- Run an inverter on an explicit tape prefix and cap its output exactly as
the mission's activation does. -/
def inverterMove (I : RestrictedDec.Adversary) (N : ℕ) (y coinTape : Str) : Str :=
  let budget := I.p.eval N
  let output := BeyondDS.untup (I.f (BeyondDS.tup [encNat N, [], y, coinTape.take budget]))
  (output.getD 1 []).take budget

/-- Any longer fair tape provides the exact amount of independent randomness
needed by the mission's inverter activation. -/
theorem inverterMove_uniform (I : RestrictedDec.Adversary) (N r : ℕ) (y : Str)
    (hr : I.p.eval N ≤ r) :
    (AvgPHETH.uniformDist r).map (inverterMove I N y) =
      (I.activate N [] y).map Prod.snd := by
  let k := I.p.eval N
  let mv : Str → Str := fun bits =>
    let output := BeyondDS.untup (I.f (BeyondDS.tup [encNat N,[],y,bits]))
    (output.getD 1 []).take k
  change (AvgPHETH.uniformDist r).map (mv ∘ List.take k) = _
  rw [← PMF.map_comp, uniformDist_take k r hr]
  unfold RestrictedDec.Adversary.activate AvgPHETH.uniformDist
  rw [PMF.map_comp, PMF.map_comp]
  rfl

private theorem poly_nat_pow {α : Type} [Coding α] {f : α → ℕ} (hf : Poly f) (n : ℕ) :
    Poly (fun a => (f a)^n) := by
  induction n with
  | zero => simpa only [pow_zero] using Automatic.Poly.const (α:=α) (1:ℕ)
  | succ n ih =>
    simp only [pow_succ]
    exact Poly.comp (f := fun p : ℕ × ℕ => p.1 * p.2) Poly.nat_mul (Poly.pair ih hf)

theorem poly_eval_polynomial (p : Polynomial ℕ) : Poly p.eval := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact Poly.comp (f := fun p : ℕ × ℕ => p.1 + p.2) Poly.nat_add (Poly.pair hp hq)
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Poly.comp (f := fun p : ℕ × ℕ => p.1 * p.2) Poly.nat_mul
      (Poly.pair (Automatic.Poly.const (c : ℕ)) (poly_nat_pow Poly.identity n))

private theorem poly_encNat_length : Poly (fun xs : Str => encNat xs.length) := by
  have hm : Poly (fun xs : Str => xs.map fun _ => true) :=
    Poly.list_map (Automatic.Poly.const (α:=Str × Bool) true) Poly.identity
  have h := Poly.comp (f := fun p : Str × Str => p.1 ++ p.2) Poly.list_append
    (Poly.pair hm (Automatic.Poly.const ([false] : Str)))
  refine ⟨h.program.congr _ ?_⟩
  intro xs
  have hm : xs.map (fun _ => true) = List.replicate xs.length true := by
    induction xs with
    | nil => rfl
    | cons _ xs ih => rw [List.map_cons, List.length_cons, List.replicate_succ, ih]
  simp [hm, encNat]

private theorem poly_tupleEncode : Poly BeyondDS.tup :=
  ⟨BeyondDS.tupPolyProgramPacked.comp BooleanLists.packProgram⟩

private theorem poly_tupleDecode : Poly BeyondDS.untup :=
  ⟨BooleanLists.unpackProgram.comp BeyondDS.untupPolyProgramPacked⟩

private theorem poly_takeBits {α : Type} [Coding α] {f : α → Str} {g : α → ℕ}
    (hf : Poly f) (hg : Poly g) : Poly (fun a => (f a).take (g a)) :=
  Poly.comp (f := fun p : Str × ℕ => p.1.take p.2)
    (show Poly (fun p : Str × ℕ => p.1.take p.2) from ⟨PolyProgram.listTake encodeBool false⟩)
    (Poly.pair hf hg)

private theorem poly_consStr {α : Type} [Coding α] {f : α → Str} {g : α → List Str}
    (hf : Poly f) (hg : Poly g) : Poly (fun a => f a :: g a) :=
  Poly.comp (f := fun p : Str × List Str => p.1 :: p.2) Poly.list_cons (Poly.pair hf hg)

/-- Compile exact inverter evaluation with a unary security-parameter clock. -/
theorem inverterMove_clock_poly (I : RestrictedDec.Adversary) (hI : Poly I.f) :
    Poly (fun p : Str × Str × Str => inverterMove I p.1.length p.2.1 p.2.2) := by
  have hbudget := Poly.comp (f := I.p.eval) (poly_eval_polynomial I.p)
    (show Poly (fun p : Str × Str × Str => p.1.length) by fun_prop)
  have hlen := Poly.comp (f := fun xs : Str => encNat xs.length) poly_encNat_length
    (show Poly (fun p : Str × Str × Str => p.1) from Poly.fst)
  have hcoins := poly_takeBits (show Poly (fun p : Str × Str × Str => p.2.2) by fun_prop) hbudget
  have hy : Poly (fun p : Str × Str × Str => p.2.1) := by fun_prop
  have hFields : Poly (fun p : Str × Str × Str =>
      [encNat p.1.length, [], p.2.1, p.2.2.take (I.p.eval p.1.length)]) := by
    exact poly_consStr hlen (poly_consStr (Automatic.Poly.const ([] : Str))
      (poly_consStr hy (poly_consStr hcoins (Automatic.Poly.const ([] : List Str)))))
  have hEncoded := Poly.comp (f := BeyondDS.tup) poly_tupleEncode hFields
  have hResult := Poly.comp (f := I.f) hI hEncoded
  have hDecoded := Poly.comp (f := BeyondDS.untup) poly_tupleDecode hResult
  exact poly_takeBits (Poly.list_getD_comp ([] : Str) hDecoded
    (Automatic.Poly.const (1 : ℕ))) hbudget

private theorem str_eq_of_len_value (xs ys : Str) (hL : xs.length = ys.length)
    (hV : Word.value xs = Word.value ys) : xs = ys := by
  apply List.ext_getElem hL
  intro i hx hy
  have h := congrArg (fun z : ℕ => z.testBit i) hV
  rw [wordValue_testBit, wordValue_testBit, List.getElem?_eq_getElem hx,
    List.getElem?_eq_getElem hy] at h
  exact h

private theorem poly_strEq : Poly (fun p : Str × Str => decide (p.1 = p.2)) := by
  have hLen₁ : Poly (fun p : Str × Str => p.1.length) := by fun_prop
  have hLen₂ : Poly (fun p : Str × Str => p.2.length) := by fun_prop
  have hVal₁ := Poly.comp (f := Word.value) poly_wordValue (Poly.fst (α:=Str) (β:=Str))
  have hVal₂ := Poly.comp (f := Word.value) poly_wordValue (Poly.snd (α:=Str) (β:=Str))
  let P := Poly.comp (f := fun p : Bool × Bool => p.1 && p.2) Poly.bool_and
    (Poly.pair (Poly.nat_eq_comp hLen₁ hLen₂) (Poly.nat_eq_comp hVal₁ hVal₂))
  exact ⟨P.program.congr _ (fun p => by
    change (decide (p.1.length = p.2.length) && decide (Word.value p.1 = Word.value p.2)) =
      decide (p.1 = p.2)
    rw [← Bool.decide_and]
    congr
    exact propext ⟨fun h => str_eq_of_len_value p.1 p.2 h.1 h.2, fun h => by simp [h]⟩)⟩

/-- Run an inverter and verify its returned preimage using the candidate. -/
def inverterTest (I : RestrictedDec.Adversary) (f : Str → Str) (N : ℕ) (y tape : Str) : Bool :=
  decide (f (inverterMove I N y tape) = y)

theorem inverterTest_uniform (I : RestrictedDec.Adversary) (f : Str → Str)
    (N r : ℕ) (y : Str) (hr : I.p.eval N ≤ r) :
    (AvgPHETH.uniformDist r).map (inverterTest I f N y) =
      (I.activate N [] y).map (fun p => decide (f p.2 = y)) := by
  change (AvgPHETH.uniformDist r).map ((fun x => decide (f x = y)) ∘ inverterMove I N y) = _
  rw [← PMF.map_comp, inverterMove_uniform I N r y hr, PMF.map_comp]
  rfl

theorem inverterTest_clock_poly (I : RestrictedDec.Adversary) (f : Str → Str)
    (hI : Poly I.f) (hf : Poly f) :
    Poly (fun p : Str × Str × Str => inverterTest I f p.1.length p.2.1 p.2.2) :=
  Poly.comp (f := fun p : Str × Str => decide (p.1 = p.2)) poly_strEq
    (Poly.pair (Poly.comp (f := f) hf (inverterMove_clock_poly I hI))
      (show Poly (fun p : Str × Str × Str => p.2.1) by fun_prop))

end PPSLattice
end LWEInverterWrapper

section LWEBlockRuntime
set_option autoImplicit false

namespace PPSLattice

open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

/-- The first seed length of LWE dimension `k` in the OWF domain. -/
def lweBlockStart (d k : ℕ) : ℕ := (k+2)^d

theorem lweBlockStart_strictMono (d : ℕ) (hd : 0 < d) : StrictMono (lweBlockStart d) := by
  intro a b hab
  exact Nat.pow_lt_pow_left (by omega : a+2 < b+2) hd.ne'

theorem lt_lweBlockStart_self (d k : ℕ) (hd : 0 < d) : k < lweBlockStart d k := by
  calc
    k < (k+2)^1 := by simp
    _ ≤ (k+2)^d := Nat.pow_le_pow_right (by omega) hd

theorem lweBlockStart_poly (d : ℕ) : Poly (lweBlockStart d) := by
  have hp := poly_eval_polynomial ((Polynomial.X + Polynomial.C (2 : ℕ))^d)
  change Poly (fun x : ℕ => (x+2)^d)
  simpa using hp

/-- Search the unary length space for the first block whose upper boundary
exceeds the supplied seed length. -/
def lweBlockDimension (d N : ℕ) : ℕ :=
  (List.range (N+1)).findIdx fun k => decide (N < lweBlockStart d (k+1))

theorem lweBlockDimension_of_bounds {d N k : ℕ} (hd : 0 < d)
    (hlo : lweBlockStart d k ≤ N) (hhi : N < lweBlockStart d (k+1)) :
    lweBlockDimension d N = k := by
  unfold lweBlockDimension
  have hk := lt_lweBlockStart_self d k hd
  have hl : k < (List.range (N+1)).length := by simp; omega
  apply (List.findIdx_eq hl).2
  constructor
  · simpa using hhi
  · intro j hj
    have hJ : j < N+1 := by omega
    simpa [hJ] using ((lweBlockStart_strictMono d hd).monotone (show j+1 ≤ k by omega)).trans hlo

theorem lweBlockDimension_spec {d N : ℕ} (hd : 0 < d) (hs : lweBlockStart d 0 ≤ N) :
    lweBlockStart d (lweBlockDimension d N) ≤ N ∧
      N < lweBlockStart d (lweBlockDimension d N+1) := by
  let a := List.range (N+1)
  let p : ℕ → Bool := fun k => decide (N < lweBlockStart d (k+1))
  have hx : N < lweBlockStart d (N+1) := by
    have := lt_lweBlockStart_self d (N+1) hd
    omega
  have hJ : a.findIdx p < a.length :=
    List.findIdx_lt_length_of_exists ⟨N,by simp [a],by simpa [p] using hx⟩
  obtain ⟨h₁,h₂⟩ := (List.findIdx_eq hJ).1 (rfl : a.findIdx p = a.findIdx p)
  change lweBlockStart d (a.findIdx p) ≤ N ∧ N < lweBlockStart d (a.findIdx p+1)
  constructor
  · generalize hk : a.findIdx p = k at *
    cases k with
    | zero => exact hs
    | succ k =>
      have h := h₂ k (by omega)
      simpa [a,p] using h
  · simpa [p,a] using h₁

theorem lweBlockDimension_le (d N : ℕ) (hd : 0 < d) : lweBlockDimension d N ≤ N := by
  by_cases hs : lweBlockStart d 0 ≤ N
  · have h := (lweBlockDimension_spec hd hs).1
    have ht := lt_lweBlockStart_self d (lweBlockDimension d N) hd
    omega
  · have h := lweBlockDimension_of_bounds hd (N:=lweBlockStart d 0) (k:=0)
      (le_refl _) (lweBlockStart_strictMono d hd Nat.zero_lt_one)
    have hz : lweBlockDimension d N = 0 := by
      unfold lweBlockDimension
      have hL : 0 < (List.range (N+1)).length := by simp
      apply (List.findIdx_eq hL).2
      simp
      exact lt_of_lt_of_le (Nat.lt_of_not_ge hs)
        ((lweBlockStart_strictMono d hd).monotone (by omega))
    omega

theorem lweBlockDimension_poly (d : ℕ) : Poly (fun tape : Str => lweBlockDimension d tape.length) := by
  let scan : Str → List ℕ := fun w => (List.range w.length) ++ [w.length]
  have hScan : Poly scan := by unfold scan; fun_prop
  have hScanEq (w : Str) : scan w = List.range (w.length+1) := by simp [scan, List.range_succ]
  let test (w : Str) (k : ℕ) := decide (w.length < lweBlockStart d (k+1))
  have hStep : Poly (fun w : Str × ℕ => test w.1 w.2) := by
    dsimp [test]
    exact Poly.nat_lt_comp (by fun_prop)
      (Poly.comp (f := lweBlockStart d) (lweBlockStart_poly d) (by fun_prop))
  exact ⟨(Poly.list_findIdx hStep hScan).program.congr _ (fun w => by simp [hScanEq,lweBlockDimension,test])⟩

end PPSLattice
end LWEBlockRuntime

section LWEBlockIndex
set_option autoImplicit false

namespace PPSLattice

/-- Polynomial loss is harmless when a seed length is bounded by a fixed
power of its underlying dimension. The dimensions used for the different
seed lengths need not be consecutive or monotonically chosen. -/
theorem negligible_of_block_index_bound (a b : ℕ → ℝ) (d N₀ : ℕ) (hd : 0 < d)
    (a_nonneg : ∀ n, 0 ≤ a n) (hb : NoisyOWMPC.Negligible b)
    (h : ∀ n ≥ N₀, ∃ k, n ≤ k^d ∧ a n ≤ (k : ℝ)^d * b k) :
    NoisyOWMPC.Negligible a := by
  refine ⟨a_nonneg, ?_⟩
  intro c hc
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨K,hK⟩ := hb.2 ((d : ℝ) * (c+1)) (by positivity)
  let B := max 1 K
  refine ⟨max N₀ (B^d), ?_⟩
  intro n hn
  obtain ⟨k, hk, ha⟩ := h n ((le_max_left _ _).trans hn)
  have hBk : B ≤ k := (Nat.pow_le_pow_iff_left hd.ne').mp ((le_max_right _ _).trans (hn.trans hk))
  have hkn : K ≤ k := (le_max_right _ _).trans hBk
  have hk1 : 1 ≤ k := (le_max_left _ _).trans hBk
  have hkR : (0 : ℝ) < k := by exact_mod_cast (Nat.pos_of_ne_zero (by omega : k ≠ 0))
  have hn1 : 1 ≤ n := (Nat.one_le_pow d B (by dsimp [B]; omega)).trans ((le_max_right _ _).trans hn)
  have hnR : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero (by omega : n ≠ 0))
  have hknR : (n : ℝ) ≤ (k : ℝ)^d := by exact_mod_cast hk
  calc
    a n ≤ (k : ℝ)^d * b k := ha
    _ ≤ (k : ℝ)^d * (k : ℝ)^(-((d : ℝ) * (c+1))) :=
      mul_le_mul_of_nonneg_left (hK k hkn) (pow_nonneg hkR.le _)
    _ = (k : ℝ)^((d : ℝ) + -((d : ℝ) * (c+1))) := by
      rw [Real.rpow_add hkR, Real.rpow_natCast]
    _ = (k : ℝ)^((d : ℝ)*(-c)) := by congr 1; ring
    _ = ((k : ℝ)^d)^(-c) := by rw [Real.rpow_mul hkR.le, Real.rpow_natCast]
    _ ≤ (n : ℝ)^(-c) := Real.rpow_le_rpow_of_nonpos hnR hknR (neg_nonpos.mpr hc.le)

/-- For any one seed length in a block, averaging a nonnegative success
probability over the block loses at most the block cardinality. -/
theorem le_card_mul_uniform_block_average (s : Finset ℕ) (p : ℕ → ℝ)
    (hp : ∀ n ∈ s, 0 ≤ p n) {n : ℕ} (hn : n ∈ s) :
    p n ≤ (s.card : ℝ) * ((∑ j ∈ s, p j) / (s.card : ℝ)) := by
  have hcard : (s.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_ne_zero.mpr ⟨n, hn⟩)
  rw [mul_div_cancel₀ (∑ j ∈ s, p j) hcard]
  exact Finset.single_le_sum (f := p) (fun j hj => hp j hj) hn

end PPSLattice
end LWEBlockIndex

section LWEIndexedReduction
set_option autoImplicit false

namespace PPSLattice

open QAlgorithms.Complexity
open scoped ENNReal BigOperators

private theorem negligible_add {a b : ℕ → ℝ}
    (ha : NoisyOWMPC.Negligible a) (hb : NoisyOWMPC.Negligible b) :
    NoisyOWMPC.Negligible (fun k => a k + b k) := by
  refine ⟨fun n => add_nonneg (ha.1 n) (hb.1 n), ?_⟩
  intro c hc
  obtain ⟨A,hA⟩ := ha.2 (c+1) (by linarith)
  obtain ⟨B,hB⟩ := hb.2 (c+1) (by linarith)
  refine ⟨max 2 (max A B), ?_⟩
  intro n hn
  have hnA : A ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnB : B ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast ((le_max_left _ _).trans hn : 2 ≤ n)
  have hnR : (0 : ℝ) < n := by linarith
  have hr : (n : ℝ)^(-(c+1)) = (n : ℝ)^(-c) / n := by
    rw [show -(c+1) = -c + (-1 : ℝ) by ring, Real.rpow_add hnR]
    simp [Real.rpow_neg_one, div_eq_mul_inv]
  calc
    a n + b n ≤ (n : ℝ)^(-(c+1)) + (n : ℝ)^(-(c+1)) := add_le_add (hA n hnA) (hB n hnB)
    _ = ((n : ℝ)^(-c) / n) * 2 := by rw [hr]; ring
    _ ≤ ((n : ℝ)^(-c) / n) * n := by
      exact mul_le_mul_of_nonneg_left hn2 (div_nonneg (Real.rpow_nonneg hnR.le _) hnR.le)
    _ = (n : ℝ)^(-c) := div_mul_cancel₀ _ hnR.ne'

/-- The exact one-way-function assertion follows from an indexed LWE reduction
with polynomial seed-length and probability loss. The LWE dimension may be
strictly smaller than the input length supplied to the inverter. -/
theorem lwe_implies_owf_of_polynomial_block_reduction (q χ : ℕ → ℕ) (hLWE : LWEHard q χ)
    (f : Str → Str) (hf : PolyTimeComputable f)
    (h : ∀ I : RestrictedDec.Adversary, I.Valid →
      ∃ (m : ℕ → ℕ), PolyTimeOn (fun n : ℕ => encNat n) (fun n => encNat (m n)) ∧
        ∃ D : RestrictedDec.Adversary, D.Valid ∧
          ∃ (ν : ℕ → ℝ), NoisyOWMPC.Negligible ν ∧
            ∃ d N₀ : ℕ, 0 < d ∧ ∀ N ≥ N₀, ∃ k, N ≤ k^d ∧
              owfInvProb f I N ≤ (k : ℝ)^d *
                (|lweDistProb q χ m D k true - lweDistProb q χ m D k false| + ν k)) :
    OWFExists := by
  refine ⟨f, hf, fun I hI => ?_⟩
  obtain ⟨m, hm, D, hD, ν, hν, d, N₀, hd, hN⟩ := h I hI
  exact negligible_of_block_index_bound _ _ d N₀ hd (fun _ => ENNReal.toReal_nonneg)
    (negligible_add (hLWE m hm D hD) hν) hN

/-- In the uniform branch, for any fixed public matrix, the mass of all
syndrome vectors admitting an error vector in a specified finite alphabet
is at most the size of the secret-error domain divided by the syndrome-space size. -/
theorem uniform_short_error_output_bound {q n m : ℕ} [NeZero q]
    (A : Matrix (Fin n) (Fin m) (ZMod q)) (K : Finset (ZMod q)) :
    (iidVec (uniformZq q) m).toOuterMeasure
      {b | ∃ s : Fin n → ZMod q, ∃ e : Fin m → ZMod q,
        (∀ j, e j ∈ K) ∧ ∀ j, b j = (∑ i, s i * A i j) + e j} ≤
        ((q : ℝ≥0∞)^n * (K.card : ℝ≥0∞)^m) / (q : ℝ≥0∞)^m := by
  classical
  let F : ((Fin n → ZMod q) × (Fin m → K)) → (Fin m → ZMod q) :=
    fun x j => (∑ i, x.1 i * A i j) + (x.2 j).val
  have hset : {b | ∃ s : Fin n → ZMod q, ∃ e : Fin m → ZMod q,
      (∀ j, e j ∈ K) ∧ ∀ j, b j = (∑ i, s i * A i j) + e j} = Set.range F := by
    ext b
    constructor
    · rintro ⟨s,e,he,hb⟩
      exact ⟨(s, fun j => ⟨e j, he j⟩), (funext hb).symm⟩
    · rintro ⟨⟨s,e⟩,rfl⟩
      exact ⟨s, fun j => (e j).val, fun j => (e j).property, fun _ => rfl⟩
  rw [hset, uniformZq_is_uniform, iidVec_uniformOfFintype, PMF.toOuterMeasure_uniformOfFintype_apply]
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow]
  apply ENNReal.div_le_div_right
  have h := Fintype.card_range_le F
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, Fintype.card_coe] at h
  exact_mod_cast h

open OAI.MetricKMedian.Binary

private def doubleUnaryTransducer : Transducer where
  Q := Unit
  initial := ()
  next _ b := ((), if b then [true,true] else [false])
  finish _ := []

private theorem doubleUnaryTransducer_encNat (n : ℕ) :
    doubleUnaryTransducer.run () (encNat n) = encNat (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hstep : encNat (n+1) = true :: encNat n := by simp [encNat, List.replicate_succ]
    rw [hstep]
    change true :: true :: doubleUnaryTransducer.run () (encNat n) = _
    rw [ih]
    simp [encNat, Nat.mul_succ, Nat.add_comm, List.replicate_add]

/-- The sample count $m(k)=2k$ is admissible for the mission's LWE hardness
assumption in its exact unary machine model. -/
theorem double_samples_polyTime :
    PolyTimeOn (fun n : ℕ => encNat n) (fun n => encNat (2*n)) :=
  ⟨_, ⟨doubleUnaryTransducer.program.stock⟩, doubleUnaryTransducer_encNat⟩

end PPSLattice
end LWEIndexedReduction

section LWEFalseAcceptance
set_option autoImplicit false

namespace PPSLattice

open scoped ENNReal BigOperators

/-- A randomized Boolean test whose positive output is supported on an event
accepts with probability at most that event's mass. -/
theorem pmf_boolean_test_le_event {α : Type} (p : PMF α) (S : Set α)
    (test : α → PMF Bool) (h : ∀ x ∉ S, (test x) true = 0) :
    (p.bind test) true ≤ p.toOuterMeasure S := by
  classical
  rw [PMF.bind_apply, PMF.toOuterMeasure_apply]
  apply ENNReal.tsum_le_tsum
  intro x
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx]
    have hmass := ENNReal.le_tsum (f := fun z => test x z) true
    rw [PMF.tsum_coe] at hmass
    calc
      _ ≤ p x * 1 := by gcongr
      _ = p x := mul_one _
  · rw [h x hx, mul_zero, Set.indicator_of_notMem hx]

/-- A validator which accepts only short-error syndromes has uniform-world
success probability at most the short-error domain divided by the full
syndrome space. -/
theorem lwe_uniform_validation_acceptance_bound {q n m : ℕ} [NeZero q]
    (σ : ℝ) (K : Finset (ZMod q))
    (test : (Matrix (Fin n) (Fin m) (ZMod q) × (Fin m → ZMod q)) → PMF Bool)
    (h : ∀ A b, (test (A,b)) true ≠ 0 →
      ∃ s : Fin n → ZMod q, ∃ e : Fin m → ZMod q,
        (∀ j, e j ∈ K) ∧ ∀ j, b j = (∑ i, s i * A i j) + e j) :
    ((lweSample q n m σ false).bind test) true ≤
      ((q : ℝ≥0∞)^n * (K.card : ℝ≥0∞)^m)/(q : ℝ≥0∞)^m := by
  let c := ((q : ℝ≥0∞)^n * (K.card : ℝ≥0∞)^m)/(q : ℝ≥0∞)^m
  unfold lweSample
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  rw [PMF.bind_apply]
  calc
    _ ≤ ∑' A, uniformMat q n m A * c := by
      apply ENNReal.tsum_le_tsum
      intro A
      gcongr
      refine (pmf_boolean_test_le_event (iidVec (uniformZq q) m) _ (fun b => test (A,b)) ?_).trans
        (uniform_short_error_output_bound A K)
      intro b hb
      by_contra hn
      exact hb (h A b hn)
    _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

end PPSLattice
end LWEFalseAcceptance

section LWEFalseRates
set_option autoImplicit false

namespace PPSLattice

open Filter
open scoped ENNReal Topology

private theorem polynomial_le_two_pow_rpow {ε : ℝ} (hε : 0 < ε) (C d : ℝ) :
    ∀ᶠ k : ℕ in atTop, C*(k : ℝ)^d ≤ (2 : ℝ)^((k : ℝ)^ε) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hidx := (tendsto_rpow_atTop hε).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (d/ε) (Real.log 2) hlog).comp hidx
  have hlim := h.const_mul C
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    (eventually_ge_atTop (1 : ℕ))] with k hk hk1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (Nat.pos_of_ne_zero (by omega) : 0 < k)
  have he : ε ≠ 0 := hε.ne'
  have hr : ((k : ℝ)^ε)^(d/ε) = (k : ℝ)^d := by
    rw [← Real.rpow_mul hk0.le]
    ring_nf
    congr 1
    field_simp
  have hexp : (2 : ℝ)^((k : ℝ)^ε) = Real.exp (Real.log 2 * (k : ℝ)^ε) :=
    Real.rpow_def_of_pos (by norm_num) _
  change C * (((k : ℝ)^ε)^(d/ε) * Real.exp (-(Real.log 2) * (k : ℝ)^ε)) < 1 at hk
  rw [hr, ← mul_assoc, neg_mul, Real.exp_neg] at hk
  rw [hexp]
  exact ( (div_lt_one (Real.exp_pos _)).mp (by simpa only [div_eq_mul_inv] using hk) ).le

private theorem cutoff_polynomial_le (χ : ℕ → ℕ) (c : ℕ) (hχ : ∀ n, χ n ≤ (n+2)^c) (n : ℕ) :
    2*lweCutoff (χ n) n+1 ≤ 7*(n+2)^(2*c+1) := by
  let D := (n+2)^(2*c+1)
  have hpow : (χ n)^2 ≤ D := by
    calc
      _ ≤ ((n+2)^c)^2 := Nat.pow_le_pow_left (hχ n) 2
      _ = (n+2)^(2*c) := by rw [← pow_mul, Nat.mul_comm]
      _ ≤ D := Nat.pow_le_pow_right (by omega) (by omega)
  have hn : n+2 ≤ D := by
    calc
      n+2 = (n+2)^1 := (pow_one _).symm
      _ ≤ D := Nat.pow_le_pow_right (by omega) (by omega)
  unfold lweCutoff
  omega

/-- The modulus-to-noise assumption eventually gives enough room for
the square of the truncated error alphabet. -/
theorem lwe_error_alphabet_small {ε : ℝ} {q χ : ℕ → ℕ} (hε : 0 < ε)
    (hreg : LWERegime ε q χ) :
    ∀ᶠ k : ℕ in atTop, 2*(lweErrorAlphabet (q k) (lweCutoff (χ k) k)).card^2 ≤ q k := by
  obtain ⟨_,hs,⟨c,hc⟩,hratio,_,_⟩ := hreg
  let d := 2*c+1
  let C : ℝ := 98*((2 : ℝ)^d)^2
  filter_upwards [polynomial_le_two_pow_rpow hε C ((2*d : ℕ) : ℝ), eventually_ge_atTop (2 : ℕ)] with k hC hk
  let K := (lweErrorAlphabet (q k) (lweCutoff (χ k) k)).card
  have hK : K ≤ 7*(k+2)^d :=
    (lweErrorAlphabet_card_le _ _).trans (cutoff_polynomial_le χ c hc k)
  have hR : (2 : ℝ)^((k : ℝ)^ε) ≤ q k := by
    have hs1 : (1 : ℝ) ≤ (χ k : ℝ) := by exact_mod_cast hs k
    have hs0 : (0 : ℝ) < χ k := by linarith
    calc
      _ ≤ (q k : ℝ) / (χ k : ℝ) := hratio k
      _ ≤ (q k : ℝ) := (div_le_iff₀ hs0).mpr (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hs1 (Nat.cast_nonneg (q k)))
  have ht : (2 : ℝ)*(K : ℝ)^2 ≤ q k := by
    calc
      _ ≤ 2 * (7 * ((k : ℝ)+2)^d)^2 := by
        have hK' : (K : ℝ) ≤ 7*((k : ℝ)+2)^d := by exact_mod_cast hK
        gcongr
      _ ≤ 2 * (7 * (2*(k : ℝ))^d)^2 := by
        have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
        have hn' : (k : ℝ)+2 ≤ 2*(k : ℝ) := by linarith
        gcongr
      _ = C*(k : ℝ)^((2*d : ℕ) : ℝ) := by
        rw [Real.rpow_natCast, Nat.mul_comm 2 d, pow_mul, mul_pow]
        dsimp [C]
        ring
      _ ≤ _ := hC.trans hR
  exact_mod_cast ht

end PPSLattice
end LWEFalseRates

section LWEWireIntegrity
set_option autoImplicit false

namespace BeyondDS

open QAlgorithms.Complexity

private theorem untupAux_selfDelim (w cur rest : Str) :
    untupAux cur (selfDelim w ++ rest) = (cur.reverse ++ w) :: untupAux [] rest := by
  induction w generalizing cur with
  | nil => simp [selfDelim, untupAux]
  | cons a w ih =>
    change untupAux cur (a :: a :: (selfDelim w ++ rest)) = _
    rw [untupAux, if_pos rfl, ih]
    simp [List.reverse_cons, List.append_assoc]

/-- The exact tuple parser left-inverts serialization on every tuple. -/
theorem tuple_leftInverse : Function.LeftInverse untup tup := by
  intro ws
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change untupAux [] (selfDelim w ++ tup ws) = _
    rw [untupAux_selfDelim]
    exact congrArg (w :: ·) ih

end BeyondDS

namespace PPSLattice

open QAlgorithms.Complexity

theorem encMat_injective {q n m : ℕ} [NeZero q] :
    Function.Injective (encMat q : Matrix (Fin n) (Fin m) (ZMod q) → Str) := by
  intro A B e
  ext i j
  let rs := List.replicate n false
  let cs := List.replicate m false
  have hr : rs.length = n := List.length_replicate
  have hc : cs.length = m := List.length_replicate
  have hA := MatrixResidueCodec.readCell_matrix A rs cs hr hc i j
  have hB := MatrixResidueCodec.readCell_matrix B rs cs hr hc i j
  apply ZMod.val_injective q
  rw [← hA, ← hB, e]

theorem encVec_injective {q m : ℕ} [NeZero q] :
    Function.Injective (encVec q : (Fin m → ZMod q) → Str) := by
  intro a b h
  let A : Matrix (Fin 1) (Fin m) (ZMod q) := Matrix.of fun _ => a
  let B : Matrix (Fin 1) (Fin m) (ZMod q) := Matrix.of fun _ => b
  have he : encMat q A = encMat q B := by
    simp only [encMat, List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil, List.append_nil]
    change encVec q a = encVec q b
    exact h
  exact congrArg (fun X : Matrix (Fin 1) (Fin m) (ZMod q) => X 0) (encMat_injective he)

theorem lweWire_injective {q n m : ℕ} [NeZero q] :
    Function.Injective (lweWire q :
      Matrix (Fin n) (Fin m) (ZMod q) × (Fin m → ZMod q) → Str) := by
  rintro ⟨A,a⟩ ⟨B,b⟩ h
  have hs := BeyondDS.tuple_leftInverse.injective h
  simp at hs
  exact Prod.ext (encMat_injective hs.1) (encVec_injective hs.2)

end PPSLattice
end LWEWireIntegrity

section LWECandidateMachine
set_option autoImplicit false

namespace PPSLattice

open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

theorem encNatLength_poly : Poly (fun xs : Str => encNat xs.length) := by
  have hm : Poly (fun xs : Str => xs.map fun _ => true) :=
    Poly.list_map (Automatic.Poly.const (α:=Str × Bool) true) Poly.identity
  have h := Poly.comp (f := fun p : Str × Str => p.1 ++ p.2) Poly.list_append
    (Poly.pair hm (Automatic.Poly.const ([false] : Str)))
  exact ⟨h.program.congr _ (by
    intro xs
    simp [encNat, List.map_const'])⟩

theorem takeBits_poly {α : Type} [Coding α] {f : α → Str} {g : α → ℕ}
    (hf : Poly f) (hg : Poly g) : Poly (fun a => (f a).take (g a)) :=
  Poly.comp (f := fun p : Str × ℕ => p.1.take p.2)
    (show Poly (fun p : Str × ℕ => p.1.take p.2) from ⟨PolyProgram.listTake encodeBool false⟩)
    (Poly.pair hf hg)

theorem dropBits_poly {α : Type} [Coding α] {f : α → Str} {g : α → ℕ}
    (hf : Poly f) (hg : Poly g) : Poly (fun a => (f a).drop (g a)) :=
  Poly.comp (f := fun p : Str × ℕ => p.1.drop p.2)
    (show Poly (fun p : Str × ℕ => p.1.drop p.2) from ⟨PolyProgram.listDrop encodeBool false⟩)
    (Poly.pair hf hg)

theorem tupleBits_poly : Poly BeyondDS.tup :=
  ⟨BeyondDS.tupPolyProgramPacked.comp BooleanLists.packProgram⟩

theorem untupleBits_poly : Poly BeyondDS.untup :=
  ⟨BooleanLists.unpackProgram.comp BeyondDS.untupPolyProgramPacked⟩

theorem nat_size_poly : Poly Nat.size := by
  have h := Poly.comp (f := List.length) Poly.list_length poly_binaryDigits
  exact ⟨h.program.congr _ (by intro n; simp [Function.comp_def,Nat.size_eq_bits_len])⟩

/-- Produce a unary clock of the desired length, capped by the input tape. -/
def capClock (w : Str) (k : ℕ) : Str := (w.take k).map (fun _ => false)

theorem capClock_poly : Poly (fun x : Str × ℕ => capClock x.1 x.2) :=
  Poly.list_map (Automatic.Poly.const false) (takeBits_poly Poly.fst Poly.snd)

theorem capClock_eq (w : Str) (k : ℕ) (hk : k ≤ w.length) :
    capClock w k = List.replicate k false := by simp [capClock, List.map_const', Nat.min_eq_left hk]

/-- A candidate output includes the seed-length tag before the exact encoded challenge. -/
def tagChallenge (k : ℕ) (challenge : Str) : Str := BeyondDS.tup [encBin k,challenge]

theorem tagChallenge_poly : Poly (fun p : ℕ × Str => tagChallenge p.1 p.2) := by
  have hbin : Poly (fun p : ℕ × Str => encBin p.1) := Poly.comp poly_binaryDigits Poly.fst
  have ht : Poly (fun p : ℕ × Str => [encBin p.1,p.2]) := by
    exact Poly.comp (f := fun x : Str × Str => [x.1,x.2]) (by fun_prop) (Poly.pair hbin Poly.snd)
  exact Poly.comp (f := BeyondDS.tup) tupleBits_poly ht

theorem tagChallenge_inj {n n' : ℕ} {s s' : Str}
    (h : tagChallenge n s = tagChallenge n' s') : n = n' ∧ s = s' := by
  have hv := BeyondDS.tuple_leftInverse.injective h
  have hv' : encBin n = encBin n' ∧ s = s' := by simpa using hv
  exact ⟨by simpa [encBin, Word.value_bits] using congrArg Word.value hv'.1, hv'.2⟩

/-- The configured block candidate, with all loops explicitly bounded by
the incoming tape length. The global bound on seed size makes the clipping
inert in every block used by the reduction. -/
def lweBlockCandidate (qCode σCode : Str → Str) (d : ℕ) (w : Str) : Str :=
  let k := lweBlockDimension d w.length
  let unary := encNat (capClock w k).length
  let q := Word.value (qCode unary)
  let σ := Word.value (σCode unary)
  let plan : NativeLWESampler.Plan :=
    ((q,σ), capClock w k, capClock w (2*k), capClock w (lweCutoff σ k),
      capClock w (lwePrecision σ k), capClock w (lweSlotWidth q σ k))
  tagChallenge w.length (NativeLWESampler.challenge (plan,w))

attribute [local fun_prop] nat_size_poly

theorem lweCutoff_poly : Poly (fun p : ℕ × ℕ => lweCutoff p.1 p.2) := by
  simp only [lweCutoff,pow_two]
  fun_prop

theorem lwePrecision_poly : Poly (fun p : ℕ × ℕ => lwePrecision p.1 p.2) := by
  unfold lwePrecision
  have hp : Poly (fun p : ℕ × ℕ => 2*lweCutoff p.1 p.2+1) :=
    Poly.comp (f := fun a : ℕ => 2*a+1) (by fun_prop) lweCutoff_poly
  have hz := Poly.comp (f := Nat.size) nat_size_poly hp
  exact Poly.comp (f := fun x : ℕ × ℕ => x.1+x.2) Poly.nat_add (Poly.pair hz Poly.snd)

theorem lweSlotWidth_poly : Poly (fun p : ℕ × ℕ × ℕ => lweSlotWidth p.1 p.2.1 p.2.2) := by
  let x : ℕ × ℕ × ℕ → ℕ := fun p => p.1.size
  let y : ℕ × ℕ × ℕ → ℕ := fun p => (2*lweCutoff p.2.1 p.2.2+1).size
  let z : ℕ × ℕ × ℕ → ℕ := fun p => lwePrecision p.2.1 p.2.2
  have hx : Poly x := by unfold x; fun_prop
  have hy : Poly y := by
    have hc := Poly.comp (f := fun x : ℕ × ℕ => lweCutoff x.1 x.2) lweCutoff_poly
      (Poly.snd (α:=ℕ) (β:=ℕ×ℕ))
    exact Poly.comp (f := Nat.size) nat_size_poly
      (Poly.comp (f := fun t : ℕ => 2*t+1) (by fun_prop) hc)
  have hz : Poly z := Poly.comp lwePrecision_poly Poly.snd
  exact Poly.comp (f := fun t : ℕ × ℕ × ℕ × ℕ => t.1+t.2.1+t.2.2.1+t.2.2.2) (by fun_prop)
    (Poly.pair hx (Poly.pair hy (Poly.pair hz (by fun_prop))))

theorem lweBlockCandidate_poly (qCode σCode : Str → Str) (hq : Poly qCode) (hσ : Poly σCode) (d : ℕ) :
    Poly (lweBlockCandidate qCode σCode d) := by
  let k (w : Str) := lweBlockDimension d w.length
  have hk : Poly k := lweBlockDimension_poly d
  have hcap {g : Str → ℕ} (hg : Poly g) : Poly (fun w => capClock w (g w)) :=
    Poly.comp (f := fun p : Str × ℕ => capClock p.1 p.2) capClock_poly (Poly.pair Poly.identity hg)
  let unary (w : Str) := encNat (capClock w (k w)).length
  have hu : Poly unary := Poly.comp (f := fun w : Str => encNat w.length) encNatLength_poly (hcap hk)
  let q (w : Str) := Word.value (qCode (unary w))
  let σ (w : Str) := Word.value (σCode (unary w))
  have hQ : Poly q := Poly.comp (f := Word.value) poly_wordValue (Poly.comp (f := qCode) hq hu)
  have hS : Poly σ := Poly.comp (f := Word.value) poly_wordValue (Poly.comp (f := σCode) hσ hu)
  have hB := Poly.comp (f := fun p : ℕ × ℕ × ℕ => lweSlotWidth p.1 p.2.1 p.2.2) lweSlotWidth_poly
    (Poly.pair hQ (Poly.pair hS hk))
  have hPrec := Poly.comp (f := fun p : ℕ × ℕ => lwePrecision p.1 p.2) lwePrecision_poly (Poly.pair hS hk)
  have hCut := Poly.comp (f := fun p : ℕ × ℕ => lweCutoff p.1 p.2) lweCutoff_poly (Poly.pair hS hk)
  have hCols := Poly.comp (f := fun j : ℕ => 2*j) (by fun_prop) hk
  have hPlan := Poly.pair (Poly.pair hQ hS) (Poly.pair (hcap hk)
    (Poly.pair (hcap hCols) (Poly.pair (hcap hCut) (Poly.pair (hcap hPrec) (hcap hB)))))
  have hChallenge := Poly.comp (f := NativeLWESampler.challenge) NativeLWESampler.challenge_poly
    (Poly.pair hPlan Poly.identity)
  exact Poly.comp (f := fun p : ℕ × Str => tagChallenge p.1 p.2) tagChallenge_poly
    (Poly.pair Poly.list_length hChallenge)

end PPSLattice
end LWECandidateMachine

section LWEDistinguisherMachine
set_option autoImplicit false

namespace PPSLattice
open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open Polynomial

def lweRollBits (d k : ℕ) : ℕ := (lweBlockStart d (k+1)).size

private theorem lweRollBits_poly (d : ℕ) : Poly (lweRollBits d) := by
  unfold lweRollBits
  exact Poly.comp (f := Nat.size) nat_size_poly
    (Poly.comp (f := lweBlockStart d) (g := fun k : ℕ => k+1) (lweBlockStart_poly d) (by fun_prop))

def lweRoll (d k : ℕ) (coins : Str) : ℕ := Word.value (coins.take (lweRollBits d k))

/-- Extra inverter coins at the block's upper endpoint, plus enough room
for both the length choice and a unary clock. -/
noncomputable def lweDistinguisherBudget (I : RestrictedDec.Adversary) (d : ℕ) : Polynomial ℕ :=
  let U := (X+C 3)^d
  U+U+I.p.comp U+1

theorem lweDistinguisherBudget_eval (I : RestrictedDec.Adversary) (d k : ℕ) :
    (lweDistinguisherBudget I d).eval k =
      lweBlockStart d (k+1)+lweBlockStart d (k+1)+I.p.eval (lweBlockStart d (k+1))+1 := by
  simp [lweDistinguisherBudget,lweBlockStart,Nat.add_assoc]

theorem lweRollBits_le (d k : ℕ) : lweRollBits d k ≤ lweBlockStart d (k+1) := by
  apply Nat.size_le.mpr
  generalize lweBlockStart d (k+1) = x
  induction x with
  | zero => simp
  | succ x ih => rw [pow_succ]; omega

theorem lweDistinguisherBudget_pos (I : RestrictedDec.Adversary) (d k : ℕ) :
    1 ≤ (lweDistinguisherBudget I d).eval k := by rw [lweDistinguisherBudget_eval]; omega

theorem lweDistinguisherBudget_ge (I : RestrictedDec.Adversary) (d k N : ℕ)
    (hN : N < lweBlockStart d (k+1)) :
    N ≤ (lweDistinguisherBudget I d).eval k ∧
    I.p.eval N ≤ (lweDistinguisherBudget I d).eval k - lweRollBits d k := by
  have hR := lweRollBits_le d k
  have hP := OAI.MetricKMedian.Binary.polynomial_eval_mono I.p hN.le
  rw [lweDistinguisherBudget_eval]
  omega

/-- On the selected length, run the inversion test on the tagged challenge
and the independent suffix of the distinguishers' fair tape. -/
def lweBlockBit (I : RestrictedDec.Adversary) (f : Str → Str) (d k : ℕ) (y w : Str) : Bool :=
  let N := lweRoll d k w
  if lweBlockStart d k ≤ N then
    if N < lweBlockStart d (k+1) then
      inverterTest I f (capClock w N).length (tagChallenge N y) (w.drop (lweRollBits d k))
    else false
  else false

private abbrev BlockBitInput := ℕ × Str × Str

theorem lweBlockBit_poly (I : RestrictedDec.Adversary) (f : Str → Str) (hI : Poly I.f)
    (hf : Poly f) (d : ℕ) :
    Poly (fun p : ℕ × Str × Str => lweBlockBit I f d p.1 p.2.1 p.2.2) := by
  let rank (p : BlockBitInput) := lweRollBits d p.1
  let N (p : BlockBitInput) := lweRoll d p.1 p.2.2
  have hRank : Poly rank := Poly.comp (f := lweRollBits d) (lweRollBits_poly d) Poly.fst
  have hCoins : Poly (fun p : BlockBitInput => p.2.2) := by fun_prop
  have hN : Poly N := Poly.comp (f := Word.value) poly_wordValue (takeBits_poly hCoins hRank)
  have hLo := Poly.comp (f := lweBlockStart d) (lweBlockStart_poly d) (Poly.fst (α:=ℕ) (β:=Str×Str))
  have hHi := Poly.comp (f := lweBlockStart d) (g := fun p : BlockBitInput => p.1+1) (lweBlockStart_poly d) (by fun_prop)
  have hClock := Poly.comp (f := fun p : Str × ℕ => capClock p.1 p.2) capClock_poly (Poly.pair hCoins hN)
  have hTag := Poly.comp (f := fun p : ℕ × Str => tagChallenge p.1 p.2) tagChallenge_poly
    (Poly.pair hN (show Poly (fun p : BlockBitInput => p.2.1) by fun_prop))
  have hTest := Poly.comp (inverterTest_clock_poly I f hI hf)
    (Poly.pair hClock (Poly.pair hTag (dropBits_poly hCoins hRank)))
  exact Poly.ite_prop (Poly.nat_le_comp hLo hN)
    (Poly.ite_prop (Poly.nat_lt_comp hN hHi) hTest (Automatic.Poly.const false))
    (Automatic.Poly.const false)

/-- A uniform reactive LWE distinguisher using an inverter at a random
eligible length in the challenge's dimension block. -/
noncomputable def lweBlockDistinguisher (I : RestrictedDec.Adversary) (f : Str → Str) (d : ℕ) : RestrictedDec.Adversary :=
  ⟨fun input =>
    let args := BeyondDS.untup input
    let k := (args.getD 0 []).length-1
    let bit := lweBlockBit I f d k (args.getD 2 []) (args.getD 3 [])
    BeyondDS.tup [[],[bit]], lweDistinguisherBudget I d⟩

theorem lweBlockDistinguisher_valid (I : RestrictedDec.Adversary) (f : Str → Str)
    (hI : Poly I.f) (hf : Poly f) (d : ℕ) : (lweBlockDistinguisher I f d).Valid := by
  let args := BeyondDS.untup
  have hg (i : ℕ) : Poly (fun w : Str => (args w).getD i []) :=
    Poly.list_getD_comp [] untupleBits_poly (Automatic.Poly.const i)
  have hk : Poly (fun w : Str => ((args w).getD 0 []).length-1) :=
    Poly.comp (f := fun a : Str => a.length-1) (by fun_prop) (hg 0)
  have hBit := Poly.comp (lweBlockBit_poly I f hI hf d) (Poly.pair hk (Poly.pair (hg 2) (hg 3)))
  have hOut : Poly (fun b : Bool => BeyondDS.tup [[],[b]]) :=
    Poly.comp (f := BeyondDS.tup) tupleBits_poly (by fun_prop)
  exact ⟨((BooleanLists.packProgram.comp (Poly.comp hOut hBit).program).comp BooleanLists.unpackProgram).stock⟩

/-- The exact challenge acceptance law of the compiled distinguisher. -/
theorem lweBlockDistinguisher_law (I : RestrictedDec.Adversary) (f : Str → Str)
    (d k : ℕ) (y : Str) :
    ((lweBlockDistinguisher I f d).activate k [] y).map (fun p => p.2.headD false) =
      (AvgPHETH.uniformDist ((lweDistinguisherBudget I d).eval k)).map (lweBlockBit I f d k y) := by
  have hRun (w : Str) :
      let out := BeyondDS.untup ((lweBlockDistinguisher I f d).f (BeyondDS.tup [encNat k,[],y,w]))
      ((out.getD 1 []).take ((lweDistinguisherBudget I d).eval k)).headD false =
        lweBlockBit I f d k y w := by
    have hDecode := BeyondDS.tuple_leftInverse
    have hp := lweDistinguisherBudget_pos I d k
    dsimp only [lweBlockDistinguisher]
    rw [hDecode]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [hDecode]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [List.take_of_length_le (by simpa using hp)]
    simp [encNat]
  unfold RestrictedDec.Adversary.activate AvgPHETH.uniformDist
  rw [PMF.map_comp, PMF.map_comp]
  congr 1
  funext w
  exact hRun (List.ofFn w)

end PPSLattice
end LWEDistinguisherMachine

section LWEBlockKernel
set_option autoImplicit false

namespace PPSLattice

open QAlgorithms.Complexity OAI.MetricKMedian.Binary
open scoped ENNReal

/-- Acceptance test for one guess of the seed length, with the inverter run
under its literal mission activation law. -/
noncomputable def lweLengthKernel (I : RestrictedDec.Adversary) (f : Str → Str)
    (d k N : ℕ) (y : Str) : PMF Bool :=
  if lweBlockStart d k ≤ N then
    if N < lweBlockStart d (k+1) then
      (I.activate N [] (tagChallenge N y)).map (fun r => decide (f r.2 = tagChallenge N y))
    else PMF.pure false
  else PMF.pure false

/-- The public challenge test averages over a dyadic range of lengths.
Lengths outside the block automatically reject. -/
noncomputable def lweBlockKernel (I : RestrictedDec.Adversary) (f : Str → Str)
    (d k : ℕ) (y : Str) : PMF Bool :=
  (PMF.uniformOfFintype (Fin (2^lweRollBits d k))).bind
    (fun i => lweLengthKernel I f d k i.val y)

theorem uniform_wordValue_fin (r : ℕ) {α : Type} (g : ℕ → PMF α) :
    (AvgPHETH.uniformDist r).bind (fun w => g (Word.value w)) =
       (PMF.uniformOfFintype (Fin (2^r))).bind fun i => g i.val := by
  let f := fun i : Fin (2^r) => g i.val
  have he := map_uniformOfFintype_equiv (wordSeedEquiv r)
  rw [← he, PMF.bind_map]
  unfold AvgPHETH.uniformDist
  rw [PMF.bind_map]
  rfl

theorem lweBlock_bind_congr_support {α β : Type} (p : PMF α) {f g : α → PMF β}
    (h : ∀ x ∈ p.support, f x = g x) : p.bind f = p.bind g := by
  ext a
  rw [PMF.bind_apply, PMF.bind_apply]
  apply tsum_congr
  intro x
  by_cases hx : x ∈ p.support
  · rw [h x hx]
  · rw [(PMF.apply_eq_zero_iff _ _).mpr hx, zero_mul, zero_mul]

private theorem pmf_map_congr_support {α β : Type} (p : PMF α) {f g : α → β}
    (h : ∀ x ∈ p.support, f x = g x) : p.map f = p.map g := by
  unfold PMF.map
  exact lweBlock_bind_congr_support p (fun x hx => congrArg PMF.pure (h x hx))

theorem lweBlockBit_law (I : RestrictedDec.Adversary) (f : Str → Str) (d k : ℕ) (y : Str) :
    (AvgPHETH.uniformDist ((lweDistinguisherBudget I d).eval k)).map (lweBlockBit I f d k y) =
      lweBlockKernel I f d k y := by
  let B := (lweDistinguisherBudget I d).eval k
  let r := lweRollBits d k
  have hr := lweRollBits_le d k
  have hrB : r ≤ B := by
    dsimp [B,r]
    rw [lweDistinguisherBudget_eval]
    omega
  have hd : r+(B-r) = B := Nat.add_sub_of_le hrB
  change (AvgPHETH.uniformDist B).map _ = _
  rw [← hd, ← uniformDist_append, PMF.map_bind]
  unfold lweBlockKernel
  rw [← uniform_wordValue_fin r (fun N => lweLengthKernel I f d k N y)]
  apply lweBlock_bind_congr_support
  intro pref hp
  have hpre := uniformDist_support_length r hp
  let N := Word.value pref
  rw [PMF.map_comp]
  unfold lweLengthKernel
  by_cases hlo : lweBlockStart d k ≤ N
  · by_cases hhi : N < lweBlockStart d (k+1)
    · have hB := lweDistinguisherBudget_ge I d k N hhi
      rw [if_pos hlo, if_pos hhi, ← inverterTest_uniform I f N (B-r) (tagChallenge N y) hB.2]
      apply pmf_map_congr_support
      intro suff hs
      have hSuff := uniformDist_support_length (B-r) hs
      have hLen : (pref ++ suff).length = B := by simp [hpre,hSuff,hd]
      have hc : (capClock (pref ++ suff) N).length = N := by
        rw [capClock_eq _ _ (by rw [hLen]; exact hB.1)]
        simp
      unfold lweBlockBit lweRoll
      change (if lweBlockStart d k ≤ Word.value ((pref ++ suff).take r) then _ else _) = _
      rw [List.take_left' hpre, if_pos hlo, if_pos hhi, hc, List.drop_left' hpre]
    · rw [if_pos hlo, if_neg hhi]
      rw [← PMF.map_const (p := AvgPHETH.uniformDist (B-r)) (b := false)]
      apply pmf_map_congr_support
      intro suff _
      change lweBlockBit I f d k y (pref ++ suff) = false
      unfold lweBlockBit lweRoll
      change (if lweBlockStart d k ≤ Word.value ((pref ++ suff).take r) then _ else _) = _
      rw [List.take_left' hpre, if_pos hlo, if_neg hhi]
  · rw [if_neg hlo]
    rw [← PMF.map_const (p := AvgPHETH.uniformDist (B-r)) (b := false)]
    apply pmf_map_congr_support
    intro suff _
    change lweBlockBit I f d k y (pref ++ suff) = false
    unfold lweBlockBit lweRoll
    change (if lweBlockStart d k ≤ Word.value ((pref ++ suff).take r) then _ else _) = _
    rw [List.take_left' hpre, if_neg hlo]

theorem lweDistProb_blockKernel (q χ : ℕ → ℕ) (I : RestrictedDec.Adversary) (f : Str → Str)
    (d k : ℕ) (real : Bool) :
    lweDistProb q χ (fun n => 2*n) (lweBlockDistinguisher I f d) k real =
      (((lweSample (q k) k (2*k) (χ k) real).map (lweWire (q k))).bind
        (lweBlockKernel I f d k) true).toReal := by
  unfold lweDistProb
  rw [PMF.bind_map]
  apply congrArg ENNReal.toReal
  apply congrArg (fun p : PMF Bool => p true)
  congr 1
  funext ab
  exact (lweBlockDistinguisher_law I f d k (lweWire (q k) ab)).trans (lweBlockBit_law I f d k _)

end PPSLattice
end LWEBlockKernel

section LWEBlockCapacity
set_option autoImplicit false

namespace PPSLattice

open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

def CoarseBound (f : ℕ → ℕ) : Prop := ∃ d : ℕ, ∀ k, f k ≤ (k+2)^d

private theorem CoarseBound.const (a : ℕ) : CoarseBound (fun _ => a) := by
  refine ⟨a,fun k => ?_⟩
  have ht : a < (2 : ℕ)^a := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [pow_succ]
      omega
  exact ht.le.trans (Nat.pow_le_pow_left (by omega) a)

private theorem CoarseBound.id : CoarseBound (fun k => k) := by
  exact ⟨1,fun k => by simp⟩

private theorem CoarseBound.add {f g : ℕ → ℕ} (hf : CoarseBound f) (hg : CoarseBound g) :
    CoarseBound (fun n => f n+g n) := by
  obtain ⟨d,hd⟩ := hf
  obtain ⟨e,he⟩ := hg
  refine ⟨max d e+1,fun k => ?_⟩
  change f k+g k ≤ _
  have ht : 0 < k+2 := by omega
  have h1 := (hd k).trans (Nat.pow_le_pow_right ht (le_max_left d e))
  have h2 := (he k).trans (Nat.pow_le_pow_right ht (le_max_right d e))
  calc
    _ ≤ (k+2)^max d e * 2 := by omega
    _ ≤ _ := by rw [pow_succ]; exact Nat.mul_le_mul_left _ (by omega)

private theorem CoarseBound.mul {f g : ℕ → ℕ} (hf : CoarseBound f) (hg : CoarseBound g) :
    CoarseBound (fun n => f n*g n) := by
  obtain ⟨d,hd⟩ := hf
  obtain ⟨e,he⟩ := hg
  exact ⟨d+e,fun k => by rw [pow_add]; exact Nat.mul_le_mul (hd k) (he k)⟩

private theorem CoarseBound.mono {f g : ℕ → ℕ} (h : ∀ k, f k ≤ g k)
    (hg : CoarseBound g) : CoarseBound f := by
  obtain ⟨d,hd⟩ := hg
  exact ⟨d,fun k => (h k).trans (hd k)⟩

private theorem CoarseBound.pow {f : ℕ → ℕ} (hf : CoarseBound f) (m : ℕ) :
    CoarseBound (fun n => (f n)^m) := by
  obtain ⟨d,hd⟩ := hf
  exact ⟨d*m, fun k => by rw [pow_mul]; exact Nat.pow_le_pow_left (hd k) m⟩

private theorem CoarseBound.size {f : ℕ → ℕ} (hf : CoarseBound f) :
    CoarseBound (fun n => (f n).size) := by
  have hs (x : ℕ) : x < (2 : ℕ)^x := by
    induction x with
    | zero => simp
    | succ x ih =>
      have hp : 0 < (2 : ℕ)^x := by positivity
      rw [pow_succ]
      omega
  exact hf.mono (fun k => Nat.size_le.mpr (hs (f k)))

private theorem CoarseBound.eval (p : Polynomial ℕ) :
    CoarseBound (fun k => p.eval (k+1)) := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => simpa only [Polynomial.eval_add] using ha.add hb
  | monomial n c =>
    simpa only [Polynomial.eval_monomial] using
      (CoarseBound.const c).mul ((CoarseBound.id.add (CoarseBound.const 1)).pow n)

/-- A safe common bound for the exact tape budget and all of the sampler's
clipped unary clocks. -/
def lwePlanCost (q σ k : ℕ) : ℕ :=
  k+2*k+lweCutoff σ k+lwePrecision σ k+lweSlotWidth q σ k+
    NativeLWESampler.challengeCoinCount q σ k (2*k)

theorem lwePlanCost_bound (q χ : ℕ → ℕ) (qCode : Str → Str) (hCode : Poly qCode)
    (hqCode : ∀ n, qCode (encNat n) = encBin (q n)) (hχ : CoarseBound χ) :
    ∃ d : ℕ, 0 < d ∧ ∀ k, lwePlanCost (q k) (χ k) k ≤ lweBlockStart d k := by
  let P : PolyProgram id id qCode :=
    (BooleanLists.packProgram.comp hCode.program).comp BooleanLists.unpackProgram
  have hQ : CoarseBound (fun k => (q k).size) := by
    apply CoarseBound.mono _ (CoarseBound.eval P.sizeBound)
    intro k
    have h := P.length_bound (encNat k)
    change (qCode (encNat k)).length ≤ P.sizeBound.eval (encNat k).length at h
    rw [hqCode k] at h
    simpa [encBin, encNat, Nat.size_eq_bits_len] using h
  have hT : CoarseBound (fun k => lweCutoff (χ k) k) :=
    ((CoarseBound.const 2).mul (hχ.pow 2)).add CoarseBound.id
  have hZ := (((CoarseBound.const 2).mul hT).add (CoarseBound.const 1)).size
  have hr : CoarseBound (fun k => lwePrecision (χ k) k) := hZ.add CoarseBound.id
  have hb : CoarseBound (fun k => lweSlotWidth (q k) (χ k) k) :=
    ((hQ.add hZ).add hr).add CoarseBound.id
  have hm := (CoarseBound.const 2).mul CoarseBound.id
  have htapes : CoarseBound (fun k => NativeLWESampler.challengeCoinCount (q k) (χ k) k (2*k)) :=
    (((hb.mul hm).mul CoarseBound.id).add (hb.mul CoarseBound.id)).add (hb.mul hm)
  obtain ⟨d,hd⟩ := (((((CoarseBound.id.add hm).add hT).add hr).add hb).add htapes)
  exact ⟨d+1,by omega,fun k => (hd k).trans (Nat.pow_le_pow_right (by omega) (by omega))⟩

/-- Every eligible input length yields the intended fixed-parameter sample.
The candidate is defined and polynomial-time also at smaller lengths. -/
theorem lweBlockCandidate_exact (q χ : ℕ → ℕ) (qCode σCode : Str → Str) {d k : ℕ} (hd : 0 < d)
    (hq : ∀ n, qCode (encNat n) = encBin (q n)) (hσ : ∀ n, σCode (encNat n) = encBin (χ n))
    (w : Str) (hk : lweBlockStart d k ≤ w.length) (hK : w.length < lweBlockStart d (k+1))
    (hcap : lwePlanCost (q k) (χ k) k ≤ w.length) :
    lweBlockCandidate qCode σCode d w =
      tagChallenge w.length (NativeLWESampler.challenge (NativeLWESampler.finitePlan (q k) (χ k) k (2*k), w)) := by
  have hi := lweBlockDimension_of_bounds hd hk hK
  unfold lwePlanCost at hcap
  have hk' : k ≤ w.length := by omega
  have hm : 2*k ≤ w.length := by omega
  have hT : lweCutoff (χ k) k ≤ w.length := by omega
  have hr : lwePrecision (χ k) k ≤ w.length := by omega
  have hb : lweSlotWidth (q k) (χ k) k ≤ w.length := by omega
  simp [lweBlockCandidate,hi, capClock_eq w k hk', capClock_eq w (2*k) hm,
    capClock_eq _ _ hT, capClock_eq _ _ hr, capClock_eq _ _ hb, NativeLWESampler.finitePlan,
    hq,hσ,encBin,Word.value_bits]

end PPSLattice
end LWEBlockCapacity

section LWEBlockFalse
set_option autoImplicit false

namespace PPSLattice

open QAlgorithms.Complexity
open scoped ENNReal BigOperators

/-- A successful validation yields a matrix-matching witness inside the
finite error alphabet of this dimension. -/
theorem lweBlockKernel_short (q χ : ℕ → ℕ) (qCode σCode : Str → Str)
    (d k : ℕ) (hd : 0 < d) [NeZero (q k)]
    (hq : ∀ n, qCode (encNat n) = encBin (q n))
    (hσ : ∀ n, σCode (encNat n) = encBin (χ n))
    (hc : ∀ n, lwePlanCost (q n) (χ n) n ≤ lweBlockStart d n)
    (I : RestrictedDec.Adversary) (A : Matrix (Fin k) (Fin (2*k)) (ZMod (q k)))
    (b : Fin (2*k) → ZMod (q k)) :
    lweBlockKernel I (lweBlockCandidate qCode σCode d) d k (lweWire (q k) (A,b)) true ≠ 0 →
    ∃ s : Fin k → ZMod (q k), ∃ e : Fin (2*k) → ZMod (q k),
      (∀ j, e j ∈ lweErrorAlphabet (q k) (lweCutoff (χ k) k)) ∧
        ∀ j, b j = (∑ i, s i * A i j) + e j := by
  intro h
  have hmem : true ∈ (lweBlockKernel I (lweBlockCandidate qCode σCode d) d k (lweWire (q k) (A,b))).support :=
    (PMF.mem_support_iff _ _).mpr h
  unfold lweBlockKernel at hmem
  obtain ⟨j,_,hj⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
  let N := j.val
  let y := lweWire (q k) (A,b)
  change true ∈ (lweLengthKernel I (lweBlockCandidate qCode σCode d) d k N y).support at hj
  unfold lweLengthKernel at hj
  split at hj
  · rename_i hlow
    split at hj
    · rename_i hhi
      obtain ⟨res,_,hr⟩ := (PMF.mem_support_map_iff _ _ _).mp hj
      have hr' : lweBlockCandidate qCode σCode d res.2 = tagChallenge N y := of_decide_eq_true hr
      have hlen : res.2.length = N := (tagChallenge_inj hr').1
      have hx := lweBlockCandidate_exact q χ qCode σCode hd hq hσ res.2
        (by rwa [hlen]) (by rwa [hlen]) (by rw [hlen]; exact (hc k).trans hlow)
      rw [hx] at hr'
      have hchallenge := (tagChallenge_inj hr').2
      rw [NativeLWESampler.challenge_eq] at hchallenge
      have hout := lweWire_injective hchallenge
      simpa only [hout] using (lweFixedSlotSample_short (q k) k (2*k) (χ k)
        (lweCutoff (χ k) k) (lwePrecision (χ k) k) (lweSlotWidth (q k) (χ k) k) res.2)
    · simp at hj
  · simp at hj

private theorem alphabet_ratio_pow_bound (q K k : ℕ) (hq : 0 < q) (h : 2*K^2 ≤ q) :
    (((q : ℝ≥0∞)^k*(K : ℝ≥0∞)^(2*k))/(q : ℝ≥0∞)^(2*k)).toReal ≤ ((2 : ℝ)⁻¹)^k := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hR : (2 : ℝ)*(K : ℝ)^2 ≤ q := by exact_mod_cast h
  rw [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow,
    ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  have hbase : (K : ℝ)^2/(q : ℝ) ≤ (2 : ℝ)⁻¹ := by
    apply (div_le_iff₀ hqR).mpr
    linarith
  have hbase0 : 0 ≤ (K : ℝ)^2/(q : ℝ) := by positivity
  calc
    _ = (((K : ℝ)^2)/(q : ℝ))^k := by
      rw [pow_mul, pow_mul, div_pow, show ((q : ℝ)^2)^k = (q : ℝ)^k*(q : ℝ)^k by
        rw [pow_two, mul_pow]]
      field_simp
    _ ≤ _ := pow_le_pow_left₀ hbase0 hbase _

theorem lweBlockFalse_small (q χ : ℕ → ℕ) (qCode σCode : Str → Str)
    (d k : ℕ) (hd : 0 < d) [NeZero (q k)]
    (hq : ∀ n, qCode (encNat n) = encBin (q n))
    (hσ : ∀ n, σCode (encNat n) = encBin (χ n))
    (hc : ∀ n, lwePlanCost (q n) (χ n) n ≤ lweBlockStart d n)
    (I : RestrictedDec.Adversary)
    (hsmall : 2*(lweErrorAlphabet (q k) (lweCutoff (χ k) k)).card^2 ≤ q k) :
    lweDistProb q χ (fun n => 2*n) (lweBlockDistinguisher I (lweBlockCandidate qCode σCode d) d)
      k false ≤ ((2 : ℝ)⁻¹)^k := by
  rw [lweDistProb_blockKernel, PMF.bind_map]
  let K := lweErrorAlphabet (q k) (lweCutoff (χ k) k)
  let test : (Matrix (Fin k) (Fin (2*k)) (ZMod (q k)) × (Fin (2*k) → ZMod (q k))) → PMF Bool :=
    fun ab => lweBlockKernel I (lweBlockCandidate qCode σCode d) d k (lweWire (q k) ab)
  have h := lwe_uniform_validation_acceptance_bound (χ k) K test
    (lweBlockKernel_short q χ qCode σCode d k hd hq hσ hc I)
  have hp : 0 < q k := Nat.pos_of_ne_zero (NeZero.ne _)
  have hb : (((q k : ℕ) : ℝ≥0∞)^k*(K.card : ℝ≥0∞)^(2*k))/((q k : ℕ) : ℝ≥0∞)^(2*k) ≠ ⊤ := by
    apply ENNReal.div_ne_top
    · exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
        (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
    · positivity
  exact (ENNReal.toReal_mono hb h).trans (alphabet_ratio_pow_bound _ _ _ hp hsmall)

end PPSLattice
end LWEBlockFalse

section LWESamplePrefix
set_option autoImplicit false

namespace PPSLattice

open QAlgorithms.Complexity
open scoped BigOperators ENNReal

private theorem readSlot_take_of (w : Str) (b i cap : ℕ) (h : i*b+b ≤ cap) :
    readSlot b (w.take cap) i = readSlot b w i := by
  unfold readSlot
  rw [List.drop_take, List.take_take]
  have h' : b ≤ cap-i*b := by omega
  rw [Nat.min_eq_left h']

theorem lweFixedSlotSample_take_prefix (q n m σ T r b cap : ℕ) (w : Str)
    (hcap : b*m*n+b*n+b*m ≤ cap) :
    lweFixedSlotSample q n m σ T r b b (w.take cap) =
      lweFixedSlotSample q n m σ T r b b w := by
  rw [lweFixedSlotSample_eq_indexed, lweFixedSlotSample_eq_indexed]
  have hm (i : Fin n) (j : Fin m) : (i.val*m+j.val)*b+b ≤ cap := by
    have hi : (i.val+1)*m ≤ n*m := Nat.mul_le_mul_right _ i.isLt
    have hj : i.val*m+j.val+1 ≤ (i.val+1)*m := by
      rw [Nat.add_mul,one_mul]
      omega
    calc
      _ = (i.val*m+j.val+1)*b := by ring
      _ ≤ (n*m)*b := Nat.mul_le_mul_right _ (hj.trans hi)
      _ = b*m*n := by ring
      _ ≤ _ := by omega
  have hs (i : Fin n) : (n*m+i.val)*b+b ≤ cap := by
    have hi := Nat.mul_le_mul_right b i.isLt
    rw [Nat.succ_mul] at hi
    have he : (n*m+i.val)*b+b = b*m*n+(i.val*b+b) := by ring
    rw [he]
    have hi' : i.val*b+b ≤ b*n := by simpa [Nat.mul_comm] using hi
    omega
  have he (j : Fin m) : (n*m+n+j.val)*b+b ≤ cap := by
    have hj := Nat.mul_le_mul_right b j.isLt
    rw [Nat.succ_mul] at hj
    have he : (n*m+n+j.val)*b+b = b*m*n+b*n+(j.val*b+b) := by ring
    rw [he]
    have hj' : j.val*b+b ≤ b*m := by simpa [Nat.mul_comm] using hj
    omega
  unfold indexedLWESample
  have hagree : ∀ i : Fin n, ∀ j : Fin m,
      readSlot b (w.take cap) (i.val*m+j.val) = readSlot b w (i.val*m+j.val) :=
    fun i j => readSlot_take_of w b _ _ (hm i j)
  have hsagree : ∀ i : Fin n,
      readSlot b (w.take cap) (n*m+i.val) = readSlot b w (n*m+i.val) :=
    fun i => readSlot_take_of w b _ _ (hs i)
  have heagree : ∀ j : Fin m,
      readSlot b (w.take cap) (n*m+n+j.val) = readSlot b w (n*m+n+j.val) :=
    fun j => readSlot_take_of w b _ _ (he j)
  simp only [hagree,hsagree,heagree]

namespace NativeLWESampler

theorem challenge_take_prefix (q σ n m : ℕ) [NeZero q] (w : Str) :
    challenge (finitePlan q σ n m,w.take (challengeCoinCount q σ n m)) =
      challenge (finitePlan q σ n m,w) := by
  rw [challenge_eq, challenge_eq, lweFixedSlotSample_take_prefix]
  exact le_refl _

theorem challenge_uniform_length (q σ n m N : ℕ) [NeZero q]
    (hN : challengeCoinCount q σ n m ≤ N) :
    ((AvgPHETH.uniformDist N).map (fun tape => challenge (finitePlan q σ n m,tape))) =
      ((AvgPHETH.uniformDist (challengeCoinCount q σ n m)).map
        (fun tape => challenge (finitePlan q σ n m,tape))) := by
  let b := challengeCoinCount q σ n m
  let challengeFn : Str → Str := fun tape => challenge (finitePlan q σ n m,tape)
  have h : challengeFn ∘ List.take b = challengeFn := funext (challenge_take_prefix q σ n m)
  change (AvgPHETH.uniformDist N).map challengeFn = (AvgPHETH.uniformDist b).map challengeFn
  rw [← uniformDist_take b N hN, PMF.map_comp, h]

end NativeLWESampler

end PPSLattice
end LWESamplePrefix

section LWEBlockTrue
set_option autoImplicit false

namespace PPSLattice

open QAlgorithms.Complexity
open scoped ENNReal

theorem lweLengthKernel_le_block (I : RestrictedDec.Adversary) (f : Str → Str)
    (d k N : ℕ) (hN : N < lweBlockStart d (k+1)) (y : Str) :
    lweLengthKernel I f d k N y true ≤
      ((2^lweRollBits d k : ℕ) : ℝ≥0∞) * lweBlockKernel I f d k y true := by
  let R := 2^lweRollBits d k
  have ht : N < R := hN.trans (Nat.lt_size_self _)
  let idx : Fin R := ⟨N,ht⟩
  have h := ENNReal.le_tsum
    (f := fun i : Fin R => PMF.uniformOfFintype (Fin R) i * lweLengthKernel I f d k i.val y true) idx
  rw [PMF.uniformOfFintype_apply, Fintype.card_fin, ← PMF.bind_apply] at h
  change (R : ℝ≥0∞)⁻¹ * lweLengthKernel I f d k N y true ≤ lweBlockKernel I f d k y true at h
  have hR : (R : ℝ≥0∞) ≠ 0 := by dsimp [R]; positivity
  calc
    _ = (R : ℝ≥0∞)*((R : ℝ≥0∞)⁻¹ * lweLengthKernel I f d k N y true) := by
      rw [← mul_assoc, ENNReal.mul_inv_cancel hR (ENNReal.natCast_ne_top _), one_mul]
    _ ≤ _ := mul_le_mul_right h _

private theorem lweLengthKernel_bind_le_block (I : RestrictedDec.Adversary) (f : Str → Str)
    (d k N : ℕ) (hN : N < lweBlockStart d (k+1)) (P : PMF Str) :
    (P.bind (lweLengthKernel I f d k N)) true ≤
      ((2^lweRollBits d k : ℕ) : ℝ≥0∞) * (P.bind (lweBlockKernel I f d k)) true := by
  rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro y
  rw [mul_left_comm]
  exact mul_le_mul_right (lweLengthKernel_le_block I f d k N hN y) _

/-- Each eligible seed length appears with exactly one of the dyadic tickets.
The compiled real-world distinguisher therefore sees the inversion probability
up to that polynomial ticket factor and the finite-sampling error. -/
theorem lweBlockTrue_lower (q χ : ℕ → ℕ) (qCode σCode : Str → Str)
    (d k N : ℕ) (hd : 0 < d) [NeZero (q k)]
    (hq : ∀ n, qCode (encNat n) = encBin (q n))
    (hσ : ∀ n, σCode (encNat n) = encBin (χ n))
    (hχ : 1 ≤ χ k) (hc : lwePlanCost (q k) (χ k) k ≤ lweBlockStart d k)
    (hlo : lweBlockStart d k ≤ N) (hhi : N < lweBlockStart d (k+1)) (I : RestrictedDec.Adversary) :
    owfInvProb (lweBlockCandidate qCode σCode d) I N ≤
      (2 : ℝ)^lweRollBits d k *
        (lweDistProb q χ (fun n => 2*n)
          (lweBlockDistinguisher I (lweBlockCandidate qCode σCode d) d) k true +
        (2*(k : ℝ)^2+19*(k : ℝ))*((2 : ℝ)⁻¹)^k) := by
  let F := lweBlockCandidate qCode σCode d
  let S : Str → Str := fun tape => NativeLWESampler.challenge
    (NativeLWESampler.finitePlan (q k) (χ k) k (2*k),tape)
  let P := (AvgPHETH.uniformDist N).map S
  let Q := (lweSample (q k) k (2*k) (χ k) true).map (lweWire (q k))
  let δ := ((k*(2*k)+k : ℕ) : ℝ≥0∞)*ENNReal.ofReal (((2 : ℝ)⁻¹)^k) +
      ((2*k : ℕ) : ℝ≥0∞)*ENNReal.ofReal (9*((2 : ℝ)⁻¹)^k)
  have hCoins : NativeLWESampler.challengeCoinCount (q k) (χ k) k (2*k) ≤ N := by
    have hh := hc.trans hlo
    unfold lwePlanCost at hh
    omega
  have hApprox : EventApprox P Q δ := by
    dsimp only [P,S]
    rw [NativeLWESampler.challenge_uniform_length _ _ _ _ _ hCoins]
    exact NativeLWESampler.challenge_approx _ _ _ _ hχ
  have hInv : ((AvgPHETH.uniformDist N).bind (fun x =>
      (I.activate N [] (F x)).map fun r => decide (F r.2 = F x))) =
      P.bind (lweLengthKernel I F d k N) := by
    dsimp only [P]
    rw [PMF.bind_map]
    apply lweBlock_bind_congr_support
    intro tape ht
    have hlen := uniformDist_support_length N ht
    have h := lweBlockCandidate_exact q χ qCode σCode hd hq hσ tape
      (by rwa [hlen]) (by rwa [hlen]) (by rw [hlen]; exact hc.trans hlo)
    change F tape = tagChallenge tape.length (S tape) at h
    rw [hlen] at h
    rw [h]
    simp [Function.comp_def,lweLengthKernel,hlo,hhi]
  have hb1 := lweLengthKernel_bind_le_block I F d k N hhi P
  have hb2 := hApprox.bind_point (lweBlockKernel I F d k) true
  let R : ℝ≥0∞ := ((2^lweRollBits d k : ℕ) : ℝ≥0∞)
  have hProbs := hb1.trans (mul_le_mul_right hb2 R)
  have hδ : δ ≠ ⊤ := by dsimp [δ]; finiteness
  have htop : R*((Q.bind (lweBlockKernel I F d k)) true + δ) ≠ ⊤ := by
    apply ENNReal.mul_ne_top (by dsimp [R]; finiteness)
    exact ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, hδ⟩
  have hReal := ENNReal.toReal_mono htop hProbs
  have hδR : δ.toReal = (2*(k : ℝ)^2+19*(k : ℝ))*((2 : ℝ)⁻¹)^k := by
    dsimp [δ]
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
    push_cast
    ring
  change (P.bind (lweLengthKernel I F d k N) true).toReal ≤
    (R*((Q.bind (lweBlockKernel I F d k)) true + δ)).toReal at hReal
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (PMF.apply_ne_top _ _) hδ, hδR] at hReal
  have hR : R.toReal = (2 : ℝ)^lweRollBits d k := by simp [R]
  rw [hR] at hReal
  unfold owfInvProb
  rw [hInv]
  rw [lweDistProb_blockKernel]
  exact hReal

end PPSLattice
end LWEBlockTrue

section LWEExactReduction
set_option autoImplicit false

namespace PPSLattice

open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open Filter
open scoped Topology

noncomputable def lweReductionError (k : ℕ) : ℝ := (2*(k : ℝ)^2+19*(k : ℝ)+1)*((2 : ℝ)⁻¹)^k

theorem lweReductionError_negligible : NoisyOWMPC.Negligible lweReductionError := by
  refine ⟨fun k => by unfold lweReductionError; positivity, ?_⟩
  intro c hc
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hgeometric := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (c+2) (Real.log 2) hlog).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hlim := hgeometric.const_mul (22:ℝ)
  rw [mul_zero] at hlim
  have hE : ∀ᶠ k : ℕ in atTop, lweReductionError k ≤ (k : ℝ)^(-c) := by
    filter_upwards [hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
      eventually_ge_atTop (1 : ℕ)] with k hsmall hk
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hk0 : (0 : ℝ) < k := by linarith
    have he : ((2 : ℝ)⁻¹)^k = Real.exp (-(Real.log 2) * (k : ℝ)) := by
      rw [neg_mul, Real.exp_neg, ← Real.rpow_def_of_pos (show (0 : ℝ) < 2 by norm_num),
        Real.rpow_natCast, inv_pow]
    have hPoly : 2*(k : ℝ)^2+19*(k : ℝ)+1 ≤ 22*(k : ℝ)^2 := by nlinarith
    have hkpow : 0 < (k : ℝ)^c := Real.rpow_pos_of_pos hk0 _
    have hg' : 22*((k : ℝ)^(c+2)*((2 : ℝ)⁻¹)^k) < 1 := by
      rw [he]
      exact hsmall
    have hg : 22*(k : ℝ)^2*((2 : ℝ)⁻¹)^k ≤ (k : ℝ)^(-c) := by
      rw [Real.rpow_neg hk0.le, ← one_div ((k : ℝ)^c)]
      apply (le_div_iff₀ hkpow).2
      calc
        _ = 22*((k : ℝ)^(c+2)*((2 : ℝ)⁻¹)^k) := by
          rw [Real.rpow_add hk0, Real.rpow_two]
          ring
        _ ≤ _ := hg'.le
    calc
      _ ≤ 22*(k : ℝ)^2*((2 : ℝ)⁻¹)^k :=
        mul_le_mul_of_nonneg_right hPoly (by positivity)
      _ ≤ _ := hg
  exact eventually_atTop.mp hE

theorem lweBlockUpper_pow (d k : ℕ) (hk : 3 ≤ k) :
    lweBlockStart d (k+1) ≤ k^(2*d) := by
  unfold lweBlockStart
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  calc
    k+1+2 ≤ k*2 := by omega
    _ ≤ k^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_left _ (by omega)

theorem lweRollTickets_pow (d k : ℕ) (hk : 3 ≤ k) :
    2^lweRollBits d k ≤ k^(2*d+1) := by
  let U := lweBlockStart d (k+1)
  have hU : 0 < U := by unfold U lweBlockStart; positivity
  have hs : 0 < U.size := Nat.size_pos.mpr hU
  have ht : 2^(U.size-1) ≤ U := Nat.lt_size.mp (by omega)
  change 2^U.size ≤ _
  rw [show U.size = (U.size-1)+1 by omega, pow_succ, pow_succ]
  exact Nat.mul_le_mul (ht.trans (lweBlockUpper_pow d k hk)) (by omega)

/-- The exact LWE hardness statement implies the exact one-way-function goal.
The argument uses polynomial blocks of seed lengths and the mission's
original input and probability encodings. -/
theorem lwe_regime_implies_owf_of_machine_conversion
    (hConvert : ∀ {g : Str → Str}, PolyTimeComputable g → Poly g)
    (ε : ℝ) (q χ : ℕ → ℕ)
    (hε : 0 < ε) (hreg : LWERegime ε q χ) (hLWE : LWEHard q χ) : OWFExists := by
  have hAlphabet := lwe_error_alphabet_small hε hreg
  obtain ⟨hPrime,hWidth,hWidthBound,_,⟨qCode,hQ,hq⟩,⟨σCode,hS,hσ⟩⟩ := hreg
  have hqP : Poly qCode := hConvert hQ
  have hσP : Poly σCode := hConvert hS
  obtain ⟨d,hd,hCap⟩ := lwePlanCost_bound q χ qCode hqP hq hWidthBound
  let F := lweBlockCandidate qCode σCode d
  have hF : Poly F := lweBlockCandidate_poly qCode σCode hqP hσP d
  have hF' : PolyTimeComputable F :=
    ⟨((BooleanLists.packProgram.comp hF.program).comp BooleanLists.unpackProgram).stock⟩
  apply lwe_implies_owf_of_polynomial_block_reduction q χ hLWE F hF'
  intro I hI
  let D := lweBlockDistinguisher I F d
  have hD : D.Valid := lweBlockDistinguisher_valid I F (hConvert hI) hF d
  obtain ⟨K,hK⟩ := eventually_atTop.mp hAlphabet
  let K₀ := max 3 K
  refine ⟨fun n => 2*n, double_samples_polyTime, D, hD, lweReductionError,
    lweReductionError_negligible, 2*d+1, lweBlockStart d K₀, by omega, ?_⟩
  intro N hN
  let k := lweBlockDimension d N
  have hPositive : lweBlockStart d 0 ≤ N :=
    ((lweBlockStart_strictMono d hd).monotone (Nat.zero_le K₀)).trans hN
  have ⟨hlo,hhi⟩ := lweBlockDimension_spec hd hPositive
  have hK₀ : K₀ ≤ k := by
    by_contra! hne
    have h := (lweBlockStart_strictMono d hd).monotone (show k+1 ≤ K₀ by omega)
    exact (Nat.not_lt_of_ge (h.trans hN)).elim hhi
  have hk3 : 3 ≤ k := (le_max_left _ _).trans hK₀
  have hkK : K ≤ k := (le_max_right _ _).trans hK₀
  have hN' : N ≤ k^(2*d+1) := by
    calc
      _ ≤ lweBlockStart d (k+1) := hhi.le
      _ ≤ k^(2*d) := lweBlockUpper_pow d k hk3
      _ ≤ k^(2*d+1) := Nat.pow_le_pow_right (by omega) (by omega)
  letI : NeZero (q k) := ⟨(hPrime k).ne_zero⟩
  have hTrue := lweBlockTrue_lower q χ qCode σCode d k N hd hq hσ (hWidth k) (hCap k) hlo hhi I
  have hFalse := lweBlockFalse_small q χ qCode σCode d k hd hq hσ hCap I (hK k hkK)
  let a := lweDistProb q χ (fun n => 2*n) D k true
  let b := lweDistProb q χ (fun n => 2*n) D k false
  change b ≤ ((2 : ℝ)⁻¹)^k at hFalse
  let e := (2*(k : ℝ)^2+19*(k : ℝ))*((2 : ℝ)⁻¹)^k
  have hAbs : a+e ≤ |a-b|+lweReductionError k := by
    have hab := le_abs_self (a-b)
    unfold e lweReductionError
    nlinarith
  have hFactor : (2 : ℝ)^lweRollBits d k ≤ (k : ℝ)^(2*d+1) := by
    exact_mod_cast lweRollTickets_pow d k hk3
  have hNonneg : 0 ≤ |a-b|+lweReductionError k :=
    add_nonneg (abs_nonneg _) (lweReductionError_negligible.1 _)
  refine ⟨k,hN', ?_⟩
  calc
    _ ≤ (2 : ℝ)^lweRollBits d k*(a+e) := hTrue
    _ ≤ (2 : ℝ)^lweRollBits d k*(|a-b|+lweReductionError k) :=
      mul_le_mul_of_nonneg_left hAbs (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right hFactor hNonneg

end PPSLattice
end LWEExactReduction

theorem solution (ε : ℝ) (q χ : ℕ → ℕ)
    (hε : 0 < ε) (hε2 : ε < 1 / 2) (hreg : PPSLattice.LWERegime ε q χ)
    (hLWE : PPSLattice.LWEHard q χ) : PPSLattice.OWFExists :=
  PPSLattice.lwe_regime_implies_owf_of_machine_conversion
    (fun h => PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable h) ε q χ hε hreg hLWE

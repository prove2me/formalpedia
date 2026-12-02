-- Prove2me | solution 1 for LownerHeinzCore.operatorConcaveOn_log_Ioi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:44:53.26093+00:00
-- url     : https://prove2.me/submissions/7256e12e-978f-46d0-8e56-0afd1929240c

import Definitions.hex_c4.hex_ba.Def_Quantum_TraceInequality_LownerHeinz_NegPow
import Definitions.hex_5b.hex_27.Def_Quantum_TraceInequality_LownerHeinz_Log
import Theorems.hex_f0.hex_42.Thm_LownerHeinzCore_cfcR_log_le_cfcR_log_of_le
import Theorems.hex_ec.hex_32.Thm_LownerHeinzCore_isSelfAdjoint_convexCombo
import Theorems.hex_04.hex_07.Thm_LownerHeinzCore_operatorConcaveOn_rpow_Ici
import Theorems.hex_38.hex_42.Thm_LownerHeinzCore_spectrum_convexCombo_Ioi

attribute [local gcongr] LownerHeinzCore.cfcR_log_le_cfcR_log_of_le
section
namespace LownerHeinzCore
universe u
open CFC
section LogLimit
variable {𝓐 : Type u}
variable [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐]
variable [Nontrivial 𝓐]
variable [NonnegSpectrumClass ℝ 𝓐]
open scoped Topology in
open Real Filter in
open Set in
/-- Locally uniform normalized-power approximation of the logarithm
(Carlen 2010, proof of Theorem 2.6, first limit in formula (2.8))

On the positive half-line, the scalar functions
$(p,x)\mapsto p^{-1}(x^p-1)$ converge locally uniformly to $\log x$ as $p\downarrow 0$.
The locally uniform strengthening is on the Lean side; the source gives only the matrix limit.

Proof: For a compact set $K\subset(0,\infty)$, the quantities
$\lVert\log x\rVert$ and $\lVert\log x\rVert^2$ are bounded on $K$.  Choose $p>0$ small
enough that $p$ is below both the reciprocal logarithmic bound and the $\varepsilon$-scaled
quadratic bound.  The scalar estimate
\[
  \left|p^{-1}(x^p-1)-\log x\right|\le p\,|\log x|^2
\]
follows from $x^p=\exp(p\log x)$ and the second-order bound for $\exp(y)-1-y$ when
$|y|\le 1$.  The chosen bounds make the right-hand side uniformly at most
$\varepsilon$ on $K$, proving locally uniform convergence.

Source: Eric Carlen, "Trace Inequalities and Quantum Entropy: An Introductory Course",
Contemporary Mathematics 529 (2010), 73–140, Theorem 2.6. Correspondence as an auxiliary lemma used
in the proof of this result. -/
private lemma real_tendstoLocallyUniformlyOn_rpow_sub_one_log :
    TendstoLocallyUniformlyOn (fun (p : ℝ) (x : ℝ) => p⁻¹ * (x ^ p - 1)) log
      (𝓝[>] 0) (Ioi 0) := by
  refine (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_Ioi).mpr ?_
  intro s hs hs'
  rw [Metric.uniformity_basis_dist_le.tendstoUniformlyOn_iff_of_uniformity]
  intro ε hε
  let pbound : ℝ := ε / (sSup ((fun x => ‖log x‖ ^ 2) '' s) + 1)
  have hxs : ∀ x ∈ s, x ≠ 0 := by grind
  have sSup_nonneg : 0 ≤ sSup ((fun x => ‖log x‖ ^ 2) '' s) := by
    refine Real.sSup_nonneg ?_
    grind [← sq_nonneg]
  have sSup_nonneg' : 0 ≤ sSup ((fun x => ‖log x‖) '' s) := by
    refine Real.sSup_nonneg ?_
    grind [← sq_nonneg]
  have pbound_pos : 0 < pbound := by positivity
  have h₁ : ∀ᶠ p : ℝ in 𝓝[>] 0, 0 < p ∧ p < pbound :=
    nhdsGT_basis 0 |>.mem_of_mem pbound_pos
  have h₂ : ∀ᶠ p : ℝ in 𝓝[>] 0, p ≤ 1 / (sSup ((fun x => ‖log x‖) '' s) + 1) :=
    Eventually.filter_mono nhdsWithin_le_nhds <| eventually_le_nhds (by positivity)
  have hcont : ContinuousOn (fun x => ‖log x‖ ^ 2) s := by
    fun_prop (disch := assumption)
  have hcont' : ContinuousOn (fun x => ‖log x‖) s := by
    fun_prop (disch := assumption)
  filter_upwards [h₁, h₂] with p ⟨hp₁, hp₂⟩ hp₃
  intro x hx
  have hx' : ‖p * log x‖ ≤ 1 := calc
    _ = p * ‖log x‖ := by grind [norm_mul, Real.norm_of_nonneg]
    _ ≤ 1 / (sSup ((fun y => ‖log y‖) '' s) + 1) * ‖log x‖ := by gcongr
    _ ≤ 1 / (‖log x‖ + 1) * ‖log x‖ := by
      gcongr
      refine le_csSup ?_ (by grind)
      grind [IsCompact.bddAbove, ← IsCompact.image_of_continuousOn]
    _ = ‖log x‖ / (‖log x‖ + 1) := by grind
    _ ≤ 1 := by rw [div_le_one₀] <;> grind [norm_nonneg]
  have hest : ‖p⁻¹ * (x ^ p - 1) - log x‖ ≤ p * ‖log x‖ ^ 2 := by
    have pinv_nonneg : 0 ≤ p⁻¹ := by grind [_root_.inv_nonneg]
    calc
      _ = ‖p⁻¹ * ((x ^ p - 1) - p * log x)‖ := by grind
      _ = p⁻¹ * ‖(rexp (p * log x) - 1) - p * log x‖ := by
        simp only [norm_mul, Real.norm_of_nonneg (r := p⁻¹) pinv_nonneg]
        congr
        rw [mul_comm, Real.exp_mul, Real.exp_log (by grind)]
      _ ≤ p⁻¹ * ‖p * log x‖ ^ 2 := by
        gcongr
        refine Real.norm_exp_sub_one_sub_id_le ?_
        simp only [hx']
      _ = p * ‖log x‖ ^ 2 := by
        simp only [norm_mul]
        grind [Real.norm_of_nonneg]
  rw [dist_eq_norm']
  calc
    _ ≤ p * ‖log x‖ ^ 2 := hest
    _ ≤ p * sSup ((fun x => ‖log x‖ ^ 2) '' s) := by
      gcongr
      refine le_csSup ?_ (by grind)
      grind [IsCompact.bddAbove, ← IsCompact.image_of_continuousOn]
    _ ≤ pbound * (sSup ((fun x => ‖log x‖ ^ 2) '' s) + 1) := by gcongr; grind
    _ = ε := by grind
omit [PartialOrder 𝓐] [StarOrderedRing 𝓐] [Nontrivial 𝓐] [NonnegSpectrumClass ℝ 𝓐] in
open scoped Topology in
open Filter in
open Set in
/-- Continuous-functional-calculus convergence of normalized powers to the logarithm
(Carlen 2010, proof of Theorem 2.6, first limit in formula (2.8))

If the real spectrum of $X$ is contained in $(0,\infty)$, then
$p^{-1}(X^p-I)$, interpreted by continuous functional calculus, converges to $\log X$ as
$p\downarrow 0$.

Proof: Apply the scalar locally uniform convergence of
`real_tendstoLocallyUniformlyOn_rpow_sub_one_log` to the compact spectrum of $X$, using the
assumed inclusion in $(0,\infty)$.  The continuous functional calculus is continuous under
uniform convergence on the spectrum, and for all sufficiently small positive $p$ the scalar
approximants are continuous there.

Source: Eric Carlen, "Trace Inequalities and Quantum Entropy: An Introductory Course",
Contemporary Mathematics 529 (2010), 73–140, Theorem 2.6. Correspondence as an auxiliary lemma used
in the proof of this result. -/
private lemma tendsto_cfcR_rpow_sub_one_log {X : 𝓐}
    (Xs : spectrum ℝ X ⊆ Set.Ioi (0 : ℝ)) :
    Tendsto (fun p : ℝ => cfcR (fun x : ℝ => p⁻¹ * (x ^ p - 1)) X) (𝓝[>] 0)
      (𝓝 (cfcR (fun x : ℝ => Real.log x) X)) := by
  dsimp [cfcR]
  refine tendsto_cfc_fun ?tendsto ?cont
  · have hmain := real_tendstoLocallyUniformlyOn_rpow_sub_one_log
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_Ioi] at hmain
    exact hmain (spectrum ℝ X) Xs (isCompact_iff_compactSpace.mpr inferInstance)
  · have hsmall : ∀ᶠ p : ℝ in 𝓝[>] 0, 0 < p ∧ p < 1 :=
      nhdsGT_basis 0 |>.mem_of_mem zero_lt_one
    filter_upwards [hsmall] with p hp
    fun_prop (disch := grind)
omit [PartialOrder 𝓐] [StarOrderedRing 𝓐] [Nontrivial 𝓐] [NonnegSpectrumClass ℝ 𝓐] in
/-- Continuous-functional-calculus identity for normalized powers

For a self-adjoint element $X$ and $0<p$, the continuous functional
calculus of $x\mapsto p^{-1}(x^p-1)$ is
$p^{-1}$ times the difference between the functional calculus of $x\mapsto x^p$ and the
identity element.

Proof: The continuous functional calculus is compatible with multiplication by a
real scalar and with subtraction.  Pull the scalar $p^{-1}$ outside the calculus, split
$x^p-1$ as the difference of $x^p$ and the constant function $1$, and evaluate the latter
by the constant-one rule.

Source: Eric Carlen, "Trace Inequalities and Quantum Entropy: An Introductory Course",
Contemporary Mathematics 529 (2010), 73–140, Theorem 2.6. Correspondence as an auxiliary lemma used
in the proof of this result. -/
private lemma cfcR_rpow_sub_one_scaled {X : 𝓐} {p : ℝ} (hp : 0 < p)
    (hX : IsSelfAdjoint X) :
    cfcR (fun x : ℝ ↦ p⁻¹ * (x ^ p - 1)) X =
      p⁻¹ • (cfcR (fun x : ℝ ↦ x ^ p) X - 1) := by
  dsimp [cfcR]
  calc
    cfc (R := ℝ) (A := 𝓐) (p := IsSelfAdjoint)
        (fun x : ℝ ↦ p⁻¹ * (x ^ p - 1)) X
        = p⁻¹ • cfc (R := ℝ) (A := 𝓐) (p := IsSelfAdjoint)
            (fun x : ℝ ↦ x ^ p - 1) X := by
          rw [cfc_const_mul (R := ℝ) (A := 𝓐) (p := IsSelfAdjoint)
            (r := p⁻¹) (f := fun x : ℝ ↦ x ^ p - 1) (a := X)
            (hf := by fun_prop (disch := grind))]
    _ = p⁻¹ • (cfc (R := ℝ) (A := 𝓐) (p := IsSelfAdjoint)
            (fun x : ℝ ↦ x ^ p) X - 1) := by
          rw [cfc_sub (R := ℝ) (A := 𝓐) (p := IsSelfAdjoint)
            (f := fun x : ℝ ↦ x ^ p) (g := fun _ : ℝ ↦ 1) (a := X)
            (hf := by fun_prop (disch := grind))
            (hg := by fun_prop)]
          rw [cfc_const_one (R := ℝ) (A := 𝓐) (p := IsSelfAdjoint) X hX]
private lemma rpow_sub_one_scaled_operatorConcaveOn_Ioi (p : ℝ)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    OperatorConcaveOn (𝓐 := 𝓐) (Set.Ioi (0 : ℝ))
      (fun x : ℝ ↦ p⁻¹ * (x ^ p - 1)) := by
  dsimp [OperatorConcaveOn, OperatorConvexOn]
  intro A B u hA hB hu0 hu1 As Bs
  set C : 𝓐 := (1 - u) • A + u • B
  have hC : IsSelfAdjoint C := by simpa [C] using isSelfAdjoint_convexCombo u hA hB
  have hpow :
      (1 - u) • cfcR (fun x : ℝ ↦ x ^ p) A +
          u • cfcR (fun x : ℝ ↦ x ^ p) B ≤
        cfcR (fun x : ℝ ↦ x ^ p) C := by
    have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hp.1, le_of_lt hp.2⟩
    have hconc := operatorConcaveOn_rpow_Ici (𝓐 := 𝓐) p hpIcc
    dsimp [OperatorConcaveOn, OperatorConvexOn] at hconc
    have hneg := hconc (A := A) (B := B) (t := u) hA hB hu0 hu1
      (As.trans Set.Ioi_subset_Ici_self) (Bs.trans Set.Ioi_subset_Ici_self)
    have hneg' :
        -cfcR (fun x : ℝ ↦ x ^ p) C ≤
          -((1 - u) • cfcR (fun x : ℝ ↦ x ^ p) A +
            u • cfcR (fun x : ℝ ↦ x ^ p) B) := by
      simpa [C, cfcR, cfc_neg, smul_neg, neg_add, add_assoc, add_left_comm, add_comm]
        using hneg
    exact (neg_le_neg_iff).1 hneg'
  have hpos :
      (1 - u) • cfcR (fun x : ℝ ↦ p⁻¹ * (x ^ p - 1)) A +
          u • cfcR (fun x : ℝ ↦ p⁻¹ * (x ^ p - 1)) B ≤
        cfcR (fun x : ℝ ↦ p⁻¹ * (x ^ p - 1)) C := by
    rw [cfcR_rpow_sub_one_scaled hp.1 hA, cfcR_rpow_sub_one_scaled hp.1 hB,
      cfcR_rpow_sub_one_scaled hp.1 hC]
    calc
      (1 - u) • (p⁻¹ • (cfcR (fun x : ℝ ↦ x ^ p) A - 1)) +
          u • (p⁻¹ • (cfcR (fun x : ℝ ↦ x ^ p) B - 1)) =
        p⁻¹ • ((1 - u) • cfcR (fun x : ℝ ↦ x ^ p) A +
          u • cfcR (fun x : ℝ ↦ x ^ p) B - 1) := by module
      _ ≤ p⁻¹ • (cfcR (fun x : ℝ ↦ x ^ p) C - 1) :=
        smul_le_smul_of_nonneg_left (sub_le_sub_right hpow 1)
          (inv_nonneg.mpr hp.1.le)
  have hneg :
      -cfcR (fun x : ℝ ↦ p⁻¹ * (x ^ p - 1)) C ≤
        -((1 - u) • cfcR (fun x : ℝ ↦ p⁻¹ * (x ^ p - 1)) A +
          u • cfcR (fun x : ℝ ↦ p⁻¹ * (x ^ p - 1)) B) :=
    neg_le_neg hpos
  simpa [C, cfcR, cfc_neg, smul_neg, neg_add, add_assoc, add_left_comm, add_comm]
    using hneg
end LogLimit
end LownerHeinzCore
end

set_option autoImplicit true
open LownerHeinzCore
universe u
open CFC
variable {𝓐 : Type u}
variable [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐]
variable [Nontrivial 𝓐]
variable [NonnegSpectrumClass ℝ 𝓐]
namespace LownerHeinzCore
theorem _root_.solution :
    OperatorConcaveOn (𝓐 := 𝓐) (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ Real.log x) := by
  dsimp [OperatorConcaveOn, OperatorConvexOn]
  intro A B u hA hB hu0 hu1 As Bs
  set C : 𝓐 := (1 - u) • A + u • B
  have hC : IsSelfAdjoint C := by simpa [C] using isSelfAdjoint_convexCombo u hA hB
  have Cs : spectrum ℝ C ⊆ Set.Ioi (0 : ℝ) := by
    simpa [C] using
      spectrum_convexCombo_Ioi (A := A) (B := B) (t := u) hA hB hu0 hu1 As Bs
  have hlimAB := Filter.Tendsto.add
    (Filter.Tendsto.const_smul (tendsto_cfcR_rpow_sub_one_log (X := A) As) (1 - u))
    (Filter.Tendsto.const_smul (tendsto_cfcR_rpow_sub_one_log (X := B) Bs) u)
  have hlog :
      (1 - u) • cfcR (fun x : ℝ ↦ Real.log x) A +
          u • cfcR (fun x : ℝ ↦ Real.log x) B ≤
        cfcR (fun x : ℝ ↦ Real.log x) C := by
    refine le_of_tendsto_of_tendsto hlimAB
      (tendsto_cfcR_rpow_sub_one_log (X := C) Cs) ?_
    filter_upwards [nhdsGT_basis 0 |>.mem_of_mem zero_lt_one] with p hp
    have hconc := rpow_sub_one_scaled_operatorConcaveOn_Ioi (𝓐 := 𝓐) p hp
    dsimp [OperatorConcaveOn, OperatorConvexOn] at hconc
    exact (neg_le_neg_iff).1 (by
      simpa [C, cfcR, cfc_neg, smul_neg, neg_add, add_assoc, add_left_comm, add_comm]
        using hconc (A := A) (B := B) (t := u) hA hB hu0 hu1 As Bs)
  simpa [C, cfcR, cfc_neg, smul_neg, neg_add, add_assoc, add_left_comm, add_comm]
    using neg_le_neg hlog
end LownerHeinzCore

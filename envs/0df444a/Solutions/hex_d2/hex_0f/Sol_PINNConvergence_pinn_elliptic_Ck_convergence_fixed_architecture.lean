-- Prove2me | solution 1 for PINNConvergence.pinn_elliptic_Ck_convergence_fixed_architecture
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T23:25:42.340562+00:00
-- url     : https://prove2.me/submissions/8f807829-9c87-40d6-b05f-a00a083fc996

import Mathlib
import Definitions.hex_aa.hex_7e.Def_PINNConvergence_Basic

section
/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing
      the origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

Source: alejandro-soto-franco/EllipticPDE, commit d25bc25df4289edc13cb4fa6b79a7d88cbe5b12b. Sections combined for pinned-platform use.
-/
section
/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/



/-!
# H¹ and H₀¹ as weak-derivative Hilbert spaces

We realise `W^{1,2}(Ω)` as the **graph of the weak-gradient operator** inside the Hilbert space
`L²(Ω) × (L²(Ω))ᵈ` (encoded as `PiLp 2` over `Fin (d+1)`: coordinate `0` is the function,
coordinate `i.succ` the `i`-th weak partial). The weak-gradient relation is orthogonality to a
family of explicit "constraint vectors", so `W^{1,2}` is an orthogonal complement: closed,
complete, and a real Hilbert space with no further work.
-/


open MeasureTheory
open scoped RealInnerProductSpace ENNReal Distributions

noncomputable section

namespace MeasureTheory.L2

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The real `L²` inner product of two classes is the integral of the product of their
representatives. -/
lemma real_inner_eq_integral (f g : Lp ℝ 2 μ) : ⟪f, g⟫ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => Real.inner_apply _ _)

/-- The squared `L²` norm of a real class is the integral of the square of a representative. -/
lemma norm_sq_eq_integral_sq (f : Lp ℝ 2 μ) : ‖f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, real_inner_eq_integral]
  simp_rw [pow_two]

/-- The product of two real `L²` classes is integrable. -/
lemma integrable_mul (f g : Lp ℝ 2 μ) : Integrable (fun x => f x * g x) μ :=
  (L2.integrable_inner f g).congr (Filter.Eventually.of_forall fun _ => Real.inner_apply _ _)

/-- The square of a real `L²` class is integrable. -/
lemma integrable_sq (f : Lp ℝ 2 μ) : Integrable (fun x => f x ^ 2) μ :=
  (integrable_mul f f).congr (Filter.Eventually.of_forall fun _ => (pow_two _).symm)

end MeasureTheory.L2

namespace EllipticPdes.Sobolev

variable {d : ℕ}

/-- The real `L²` space on a domain `Ω ⊆ ℝ^d` (restricted Lebesgue measure). -/
abbrev L2D (Ω : Set (EuclideanSpace ℝ (Fin d))) : Type :=
  Lp ℝ 2 (volume.restrict Ω)

/-- Ambient Hilbert space for the graph encoding: a function value together with `d` gradient
components, with the ℓ² (H¹) inner product. Coordinate `0` is the function; coordinate `i.succ`
is the `i`-th weak partial derivative. -/
abbrev H1amb (Ω : Set (EuclideanSpace ℝ (Fin d))) : Type :=
  PiLp 2 (fun _ : Fin (d + 1) => L2D Ω)

namespace H1amb

variable {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- The function component of an ambient vector (coordinate `0`). -/
def fn (U : H1amb Ω) : L2D Ω := U 0

/-- The `i`-th gradient component of an ambient vector (coordinate `i.succ`). -/
def grad (U : H1amb Ω) (i : Fin d) : L2D Ω := U i.succ

/-- The function component is coordinate `0`. -/
lemma fn_def (U : H1amb Ω) : U.fn = U 0 := rfl

/-- The `i`-th gradient component is coordinate `i.succ`. -/
lemma grad_def (U : H1amb Ω) (i : Fin d) : U.grad i = U i.succ := rfl

/-- The `H¹` norm splits into the function part and the gradient part. -/
lemma norm_sq_eq (U : H1amb Ω) : ‖U‖ ^ 2 = ‖U.fn‖ ^ 2 + ∑ i, ‖U.grad i‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
  rfl

/-- The function part is bounded by the `H¹` norm. -/
lemma norm_fn_le (U : H1amb Ω) : ‖U.fn‖ ≤ ‖U‖ := PiLp.norm_apply_le U 0

/-- Each gradient component is bounded by the `H¹` norm. -/
lemma norm_grad_le (U : H1amb Ω) (i : Fin d) : ‖U.grad i‖ ≤ ‖U‖ := PiLp.norm_apply_le U i.succ

/-- The `H¹` inner product is the sum of the `L²` inner products of the function parts and of
the gradient components. -/
lemma inner_eq (U V : H1amb Ω) : ⟪U, V⟫ = ⟪U.fn, V.fn⟫ + ∑ i, ⟪U.grad i, V.grad i⟫ := by
  rw [PiLp.inner_apply, Fin.sum_univ_succ]
  rfl

end H1amb

/-- Inner product of a single-coordinate vector against an ambient vector picks out the
coordinate: `⟪single j a, U⟫ = ⟪a, U j⟫`. -/
lemma inner_single_left {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (j : Fin (d + 1)) (a : L2D Ω) (U : H1amb Ω) :
    ⟪PiLp.single 2 j a, U⟫ = ⟪a, U j⟫ := by
  rw [PiLp.inner_apply]
  rw [Finset.sum_eq_single j]
  · rw [PiLp.single_eq_same]
  · intro b _ hb
    rw [PiLp.single_eq_of_ne (p := 2) hb]
    simp
  · simp

/-! ### Test functions and their `L²` classes -/

/-- The `i`-th classical partial derivative of `φ` (a directional `fderiv`). -/
def partialD (i : Fin d) (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1)

/-- The `i`-th partial derivative at a point is the `fderiv` applied to the `i`-th basis
vector. -/
lemma partialD_apply (i : Fin d) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialD i φ x = fderiv ℝ φ x (EuclideanSpace.single i 1) := rfl

/-- At a point of differentiability the `i`-th partial derivative is the line derivative along
the `i`-th basis vector. -/
lemma partialD_eq_lineDeriv {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hφ : DifferentiableAt ℝ φ x) (i : Fin d) :
    partialD i φ x = lineDeriv ℝ φ x (EuclideanSpace.single i 1) :=
  hφ.lineDeriv_eq_fderiv.symm

/-- `partialD` is additive on differentiable functions. -/
lemma partialD_add {φ ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : Differentiable ℝ φ) (hψ : Differentiable ℝ ψ) (i : Fin d) :
    partialD i (φ + ψ) = partialD i φ + partialD i ψ := by
  funext x
  simp only [partialD, Pi.add_apply]
  rw [fderiv_add (hφ x) (hψ x), _root_.add_apply]

/-- `partialD` commutes with scalar multiplication on differentiable functions. -/
lemma partialD_const_smul {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : Differentiable ℝ φ) (c : ℝ) (i : Fin d) :
    partialD i (c • φ) = c • partialD i φ := by
  funext x
  simp only [partialD, Pi.smul_apply]
  rw [fderiv_const_smul (hφ x) c, _root_.smul_apply]

/-- The classical partial of the zero function is zero. -/
lemma partialD_zero (i : Fin d) :
    partialD i (0 : EuclideanSpace ℝ (Fin d) → ℝ) = 0 := by
  funext x; simp [partialD]

/-- The topological support of a partial derivative sits inside the support of the
function: off `tsupport φ` the function is locally zero, so `fderiv` vanishes. -/
lemma tsupport_partialD_subset (i : Fin d) (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    tsupport (partialD i φ) ⊆ tsupport φ :=
  tsupport_fderiv_apply_subset (𝕜 := ℝ) (f := φ) (EuclideanSpace.single i 1)

/-- A smooth, compactly supported test function whose support sits inside `Ω`. -/
def IsTestFn (Ω : Set (EuclideanSpace ℝ (Fin d))) (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

namespace IsTestFn

variable {Ω : Set (EuclideanSpace ℝ (Fin d))} {φ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- A test function is smooth. -/
lemma contDiff (h : IsTestFn Ω φ) : ContDiff ℝ (⊤ : ℕ∞) φ := h.1

/-- A test function has compact support. -/
lemma hasCompactSupport (h : IsTestFn Ω φ) : HasCompactSupport φ := h.2.1

/-- The support of a test function lies in the domain. -/
lemma tsupport_subset (h : IsTestFn Ω φ) : tsupport φ ⊆ Ω := h.2.2

/-- A test function is differentiable. -/
lemma differentiable (h : IsTestFn Ω φ) : Differentiable ℝ φ := h.1.differentiable (by simp)

/-- A test function is continuous. -/
lemma continuous (h : IsTestFn Ω φ) : Continuous φ := h.1.continuous

/-- Test functions are monotone in the domain: a test function of `Ω` is a test
function of any superset. -/
lemma mono {Ω Ω' : Set (EuclideanSpace ℝ (Fin d))} (hsub : Ω ⊆ Ω')
    (h : IsTestFn Ω φ) : IsTestFn Ω' φ :=
  ⟨h.1, h.2.1, h.2.2.trans hsub⟩

/-- Each partial derivative of a test function is continuous. -/
lemma continuous_partialD (h : IsTestFn Ω φ) (i : Fin d) : Continuous (partialD i φ) :=
  ((h.1.continuous_fderiv (by simp)).clm_apply continuous_const)

/-- Each partial derivative of a test function has compact support. -/
lemma hasCompactSupport_partialD (h : IsTestFn Ω φ) (i : Fin d) :
    HasCompactSupport (partialD i φ) := by
  exact h.2.1.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)

/-- `φ` being a test function is preserved under sums. -/
lemma add (h : IsTestFn Ω φ) {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (h' : IsTestFn Ω ψ) :
    IsTestFn Ω (φ + ψ) :=
  ⟨h.1.add h'.1, h.2.1.add h'.2.1, by
    refine Set.Subset.trans ?_ (Set.union_subset h.2.2 h'.2.2)
    refine (closure_mono (Function.support_add φ ψ)).trans ?_
    rw [closure_union]
    exact subset_rfl⟩

/-- `φ` being a test function is preserved under scalar multiplication. -/
lemma const_smul (h : IsTestFn Ω φ) (c : ℝ) : IsTestFn Ω (c • φ) :=
  ⟨h.1.const_smul c,
    h.2.1.of_isClosed_subset isClosed_closure (tsupport_smul_subset_right (fun _ => c) φ),
    (tsupport_smul_subset_right (fun _ => c) φ).trans h.2.2⟩

/-- The zero function is a test function. -/
lemma zero : IsTestFn Ω (0 : EuclideanSpace ℝ (Fin d) → ℝ) :=
  ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport]⟩

/-- A test function lies in `L²(Ω)`. -/
lemma memLp (h : IsTestFn Ω φ) : MemLp φ 2 (volume.restrict Ω) :=
  h.continuous.memLp_of_hasCompactSupport h.2.1

alias mem_lp := memLp

/-- Each partial derivative of a test function lies in `L²(Ω)`. -/
lemma memLp_partialD (h : IsTestFn Ω φ) (i : Fin d) :
    MemLp (partialD i φ) 2 (volume.restrict Ω) :=
  (h.continuous_partialD i).memLp_of_hasCompactSupport (h.hasCompactSupport_partialD i)

/-- The `L²(Ω)` class of a test function. -/
def testCls (h : IsTestFn Ω φ) : L2D Ω := h.memLp.toLp φ

/-- The `L²(Ω)` class of the `i`-th partial derivative of a test function. -/
def partialCls (h : IsTestFn Ω φ) (i : Fin d) : L2D Ω :=
  (h.memLp_partialD i).toLp (partialD i φ)

/-- A representative of `testCls` is the test function almost everywhere. -/
@[simp] lemma coeFn_testCls (h : IsTestFn Ω φ) : ⇑h.testCls =ᵐ[volume.restrict Ω] φ :=
  h.memLp.coeFn_toLp

/-- A representative of `partialCls` is the classical partial derivative almost everywhere. -/
@[simp] lemma coeFn_partialCls (h : IsTestFn Ω φ) (i : Fin d) :
    ⇑(h.partialCls i) =ᵐ[volume.restrict Ω] partialD i φ :=
  (h.memLp_partialD i).coeFn_toLp

/-- Constraint vector: orthogonality to it expresses one instance of the weak-gradient
relation `⟪U₀, [∂ᵢφ]⟫ + ⟪U_{i+1}, [φ]⟫ = 0` (coordinate `0` is the function, coordinate
`i.succ` the `i`-th weak partial). -/
def constraintVec (h : IsTestFn Ω φ) (i : Fin d) : H1amb Ω :=
  PiLp.single 2 0 (h.partialCls i) + PiLp.single 2 i.succ h.testCls

/-- Pairing a constraint vector against `U` extracts the weak-gradient relation. -/
lemma inner_constraintVec (h : IsTestFn Ω φ) (i : Fin d) (U : H1amb Ω) :
    ⟪h.constraintVec i, U⟫ = ⟪h.partialCls i, U 0⟫ + ⟪h.testCls, U i.succ⟫ := by
  rw [constraintVec, inner_add_left, inner_single_left, inner_single_left]

/-- A test function embedded as its graph `(φ, ∇φ)` in the ambient space: coordinate `0`
is the function, coordinate `i.succ` its `i`-th classical (= weak) partial. -/
def testGraph (h : IsTestFn Ω φ) : H1amb Ω :=
  WithLp.toLp 2 (Fin.cons h.testCls (fun i => h.partialCls i))

/-- Simp lemma: `testGraph h 0 = testCls h`. -/
@[simp] lemma testGraph_zero (h : IsTestFn Ω φ) : h.testGraph 0 = h.testCls := by
  rw [testGraph, PiLp.toLp_apply, Fin.cons_zero]

/-- Simp lemma: `testGraph h i.succ = partialCls h i`. -/
@[simp] lemma testGraph_succ (h : IsTestFn Ω φ) (i : Fin d) :
    h.testGraph i.succ = h.partialCls i := by
  rw [testGraph, PiLp.toLp_apply, Fin.cons_succ]

/-- The graph embedding is additive: `(φ + ψ)` graphs to the sum of the graphs. -/
lemma testGraph_add (h : IsTestFn Ω φ) {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h' : IsTestFn Ω ψ) :
    h.testGraph + h'.testGraph = (h.add h').testGraph := by
  apply PiLp.ext
  intro j
  rw [PiLp.add_apply]
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [testGraph_zero, testCls]
    rw [← MemLp.toLp_add]
  · simp only [testGraph_succ, partialCls]
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Filter.EventuallyEq.of_eq
      (partialD_add (h.1.differentiable (by simp)) (h'.1.differentiable (by simp)) i).symm)

/-- The graph embedding commutes with scalar multiplication. -/
lemma testGraph_const_smul (h : IsTestFn Ω φ) (c : ℝ) :
    c • h.testGraph = (h.const_smul c).testGraph := by
  apply PiLp.ext
  intro j
  rw [PiLp.smul_apply]
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [testGraph_zero, testCls]
    rw [← MemLp.toLp_const_smul]
  · simp only [testGraph_succ, partialCls]
    rw [← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Filter.EventuallyEq.of_eq
      (partialD_const_smul (h.1.differentiable (by simp)) c i).symm)

/-- The graph of the zero function is the zero vector. -/
lemma testGraph_zero_fn : (IsTestFn.zero (Ω := Ω)).testGraph = 0 := by
  apply PiLp.ext
  intro j
  rw [PiLp.zero_apply]
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [testGraph_zero, testCls, MemLp.toLp_zero]
  · simp only [testGraph_succ, partialCls]
    rw [MemLp.toLp_congr (IsTestFn.zero.memLp_partialD i) MemLp.zero
        (Filter.EventuallyEq.of_eq (partialD_zero i)), MemLp.toLp_zero]

/-- A test function of an open set is a Mathlib test function `𝓓(Ω, ℝ)`. -/
def toTestFunction {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    (h : IsTestFn Ω φ) : 𝓓((⟨Ω, hΩ⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))), ℝ) :=
  ⟨φ, h.contDiff, h.hasCompactSupport, h.tsupport_subset⟩

/-- The function of `toTestFunction` is the test function itself. -/
@[simp] lemma coe_toTestFunction {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    (h : IsTestFn Ω φ) : ⇑(h.toTestFunction hΩ) = φ := rfl

end IsTestFn

/-- For an open set, `IsTestFn` is the predicate of being (the function of) a Mathlib test
function `𝓓(Ω, ℝ)`. -/
lemma isTestFn_iff_testFunction {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsTestFn Ω φ ↔ ∃ ψ : 𝓓((⟨Ω, hΩ⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))), ℝ),
      ⇑ψ = φ :=
  ⟨fun h => ⟨h.toTestFunction hΩ, rfl⟩, by
    rintro ⟨ψ, rfl⟩
    exact ⟨ψ.contDiff, ψ.hasCompactSupport, ψ.tsupport_subset⟩⟩

/-- The real `L²(Ω)` inner product of two `MemLp.toLp` classes is the integral of the
product over `Ω`. -/
lemma inner_toLp_eq {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f 2 (volume.restrict Ω)) (hg : MemLp g 2 (volume.restrict Ω)) :
    ⟪hf.toLp f, hg.toLp g⟫ = ∫ x in Ω, f x * g x := by
  rw [L2.real_inner_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with a ha hb
  rw [ha, hb]

/-! ### Weak-gradient graph space `W^{1,2}(Ω)` -/

/-- The set of all constraint vectors over `Ω`. -/
def constraintSet (Ω : Set (EuclideanSpace ℝ (Fin d))) : Set (H1amb Ω) :=
  { w | ∃ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (h : IsTestFn Ω φ) (i : Fin d),
      w = h.constraintVec i }

/-- `W^{1,2}(Ω)`: functions paired with their weak `L²` gradient, realised as the
orthogonal complement of the constraint vectors inside the ambient Hilbert space. As an
orthogonal complement it is automatically a closed, complete, real Hilbert space. -/
def W12 (Ω : Set (EuclideanSpace ℝ (Fin d))) : Submodule ℝ (H1amb Ω) :=
  (Submodule.span ℝ (constraintSet Ω))ᗮ

/-- `W^{1,2}(Ω)` is complete, being an orthogonal complement in a Hilbert space. -/
instance instCompleteSpaceW12 (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    CompleteSpace (W12 Ω) :=
  inferInstanceAs (CompleteSpace (Submodule.span ℝ (constraintSet Ω))ᗮ)

namespace W12

variable {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- The function component of an element of `W^{1,2}(Ω)`. -/
def fn (U : W12 Ω) : L2D Ω := H1amb.fn (U : H1amb Ω)

/-- The `i`-th weak partial derivative of an element of `W^{1,2}(Ω)`. -/
def grad (U : W12 Ω) (i : Fin d) : L2D Ω := H1amb.grad (U : H1amb Ω) i

/-- The function component is coordinate `0`. -/
lemma fn_def (U : W12 Ω) : fn U = (U : H1amb Ω) 0 := rfl

/-- The `i`-th weak partial derivative is coordinate `i.succ`. -/
lemma grad_def (U : W12 Ω) (i : Fin d) : grad U i = (U : H1amb Ω) i.succ := rfl

/-- The `W^{1,2}` norm splits into the function part and the gradient part. -/
lemma norm_sq_eq (U : W12 Ω) : ‖U‖ ^ 2 = ‖fn U‖ ^ 2 + ∑ i, ‖grad U i‖ ^ 2 :=
  H1amb.norm_sq_eq (U : H1amb Ω)

end W12

/-- Membership in `W^{1,2}(Ω)` is exactly the weak-gradient relation tested against every
test function: `⟪U₀, [∂ᵢφ]⟫ + ⟪U_{i+1}, [φ]⟫ = 0`. This is what makes an element of `W12`
a function (`U 0`) together with its weak `L²` gradient (`U ∘ Fin.succ`). -/
lemma mem_W12_iff {Ω : Set (EuclideanSpace ℝ (Fin d))} (U : H1amb Ω) :
    U ∈ W12 Ω ↔ ∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (h : IsTestFn Ω φ) (i : Fin d),
      ⟪h.partialCls i, U 0⟫ + ⟪h.testCls, U i.succ⟫ = 0 := by
  rw [W12, Submodule.mem_orthogonal]
  constructor
  · intro hU φ h i
    have hmem := hU (h.constraintVec i) (Submodule.subset_span ⟨φ, h, i, rfl⟩)
    rwa [h.inner_constraintVec] at hmem
  · intro hU u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨φ, h, i, rfl⟩ := hx
        rw [h.inner_constraintVec]; exact hU φ h i
    | zero => simp
    | add x y _ _ ihx ihy => rw [inner_add_left, ihx, ihy, add_zero]
    | smul c x _ ih => rw [inner_smul_left]; simp [ih]

/-! ### H₀¹(Ω) as the closure of the test functions -/

/-- The set of test-function graphs over `Ω`. -/
def testGraphSet (Ω : Set (EuclideanSpace ℝ (Fin d))) : Set (H1amb Ω) :=
  { U | ∃ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (h : IsTestFn Ω φ), U = h.testGraph }

/-- The test-function graphs already form a submodule: smooth compactly supported
functions are closed under sums and scalar multiples, and the graph embedding is linear.
This identifies `Submodule.span ℝ (testGraphSet Ω)` with `testGraphSet Ω` itself. -/
def testGraphSubmodule (Ω : Set (EuclideanSpace ℝ (Fin d))) : Submodule ℝ (H1amb Ω) where
  carrier := testGraphSet Ω
  add_mem' := by
    rintro _ _ ⟨φ, h, rfl⟩ ⟨ψ, h', rfl⟩
    exact ⟨φ + ψ, h.add h', h.testGraph_add h'⟩
  zero_mem' := ⟨0, IsTestFn.zero, IsTestFn.testGraph_zero_fn.symm⟩
  smul_mem' := by
    rintro c _ ⟨φ, h, rfl⟩
    exact ⟨c • φ, h.const_smul c, h.testGraph_const_smul c⟩

/-- The span of the test-function graphs equals the test-function graphs. -/
lemma span_testGraphSet (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    Submodule.span ℝ (testGraphSet Ω) = testGraphSubmodule Ω :=
  Submodule.span_eq (testGraphSubmodule Ω)

/-- `H₀¹(Ω) = W₀^{1,2}(Ω)`: the closure of the smooth compactly supported functions
inside the ambient `H¹` space. As a topological closure it is automatically a closed,
complete, real Hilbert space. -/
def H01 (Ω : Set (EuclideanSpace ℝ (Fin d))) : Submodule ℝ (H1amb Ω) :=
  (Submodule.span ℝ (testGraphSet Ω)).topologicalClosure

/-- `H₀¹(Ω)` is complete, being a topological closure in a Hilbert space. -/
instance instCompleteSpaceH01 (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    CompleteSpace (H01 Ω) :=
  inferInstanceAs (CompleteSpace (Submodule.span ℝ (testGraphSet Ω)).topologicalClosure)

/-- `H₀¹(Ω)` is the closure of the set of test-function graphs. -/
lemma coe_H01 (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    (H01 Ω : Set (H1amb Ω)) = closure (testGraphSet Ω) := by
  rw [H01, Submodule.topologicalClosure_coe, span_testGraphSet]
  rfl

/-- A closed set containing every test-function graph contains `H₀¹(Ω)`. -/
lemma H01_subset_of_isClosed {Ω : Set (EuclideanSpace ℝ (Fin d))} {S : Set (H1amb Ω)}
    (hS : IsClosed S) (h : ∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : IsTestFn Ω φ),
      hφ.testGraph ∈ S) :
    (H01 Ω : Set (H1amb Ω)) ⊆ S := by
  rw [coe_H01]
  exact closure_minimal (by rintro _ ⟨φ, hφ, rfl⟩; exact h φ hφ) hS

/-- A closed submodule containing every test-function graph contains `H₀¹(Ω)`. -/
lemma H01_le_of_isClosed {Ω : Set (EuclideanSpace ℝ (Fin d))} {S : Submodule ℝ (H1amb Ω)}
    (hS : IsClosed (S : Set (H1amb Ω)))
    (h : ∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : IsTestFn Ω φ), hφ.testGraph ∈ S) :
    H01 Ω ≤ S :=
  H01_subset_of_isClosed hS h

namespace H01

variable {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- The function component of an element of `H₀¹(Ω)`. -/
def fn (U : H01 Ω) : L2D Ω := H1amb.fn (U : H1amb Ω)

/-- The `i`-th weak partial derivative of an element of `H₀¹(Ω)`. -/
def grad (U : H01 Ω) (i : Fin d) : L2D Ω := H1amb.grad (U : H1amb Ω) i

/-- The function component is coordinate `0`. -/
lemma fn_def (U : H01 Ω) : fn U = (U : H1amb Ω) 0 := rfl

/-- The `i`-th weak partial derivative is coordinate `i.succ`. -/
lemma grad_def (U : H01 Ω) (i : Fin d) : grad U i = (U : H1amb Ω) i.succ := rfl

/-- The `H₀¹` norm splits into the function part and the gradient part. -/
lemma norm_sq_eq (U : H01 Ω) : ‖U‖ ^ 2 = ‖fn U‖ ^ 2 + ∑ i, ‖grad U i‖ ^ 2 :=
  H1amb.norm_sq_eq (U : H1amb Ω)

end H01

/-- Integrability of a product where one factor is a continuous compactly supported map. -/
private lemma integrable_mul_of_compactSupport
    {u w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : Continuous u) (hw : Continuous w) (hws : HasCompactSupport w) :
    Integrable (fun x => u x * w x) volume :=
  (hu.mul hw).integrable_of_hasCompactSupport (hws.mul_left)

/-- **Classical gradient of a test function as a weak gradient.** Hence every test
function's graph lies in `W^{1,2}(Ω)`. This is the integration-by-parts step (no boundary
term, by compact support). -/
lemma testGraph_mem_W12 {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (h : IsTestFn Ω φ) :
    h.testGraph ∈ W12 Ω := by
  rw [mem_W12_iff]
  intro ψ g i
  simp only [IsTestFn.testGraph_zero, IsTestFn.testGraph_succ,
    IsTestFn.partialCls, IsTestFn.testCls]
  rw [inner_toLp_eq, inner_toLp_eq]
  -- Pass from `∫ … in Ω` to `∫ … ` over the whole space (both integrands vanish off `Ω`).
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (fun hc => hx (h.2.2 hc)), mul_zero]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (fun hc => hx (g.2.2 hc)), zero_mul])]
  -- Integration by parts: `∫ ψ · ∂ᵢφ = - ∫ ∂ᵢψ · φ`, so the two terms cancel.
  simp only [partialD]
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
        (integrable_mul_of_compactSupport (g.continuous_partialD i) h.continuous h.2.1)
        (integrable_mul_of_compactSupport g.continuous (h.continuous_partialD i)
          (h.hasCompactSupport_partialD i))
        (integrable_mul_of_compactSupport g.continuous h.continuous h.2.1)
        (fun x _ => (g.1.differentiable (by simp)).differentiableAt)
        (fun x _ => (h.1.differentiable (by simp)).differentiableAt)]
  rw [add_neg_cancel]

/-- `H₀¹(Ω) ⊆ W^{1,2}(Ω)`: every element of `H₀¹` is a function with a weak `L²` gradient.

Public because it is the bridge between the two solution spaces the library uses. The
interior regularity chain quantifies over `H01 Ω`, while Evans §6.3.1 Theorem 1 and
Fernández-Real and Ros-Oton both state the interior theory over the ambient Sobolev space,
so a generalisation of that chain runs through `W12 Ω` and needs this inclusion from outside
this file. -/
lemma H01_le_W12 (Ω : Set (EuclideanSpace ℝ (Fin d))) : H01 Ω ≤ W12 Ω := by
  apply Submodule.topologicalClosure_minimal
  · rw [Submodule.span_le]
    rintro U ⟨φ, h, rfl⟩
    exact testGraph_mem_W12 h
  · exact (Submodule.span ℝ (constraintSet Ω)).isClosed_orthogonal

end EllipticPdes.Sobolev
end

section
/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/



/-!
# Classical weak maximum principle

The weak maximum principle for a `C²` subsolution of a non-divergence-form elliptic equation
on a bounded open set: the maximum over the closure is attained on the boundary.

The results are stated on a finite-dimensional real inner product space `E` for the operator
`L u = -tr (A D²u) + D u (b) + c u` defined below, with `A x` a
symmetric uniformly elliptic endomorphism field and `b` bounded along a unit vector `e`. At an
interior maximum of a `C²` function the gradient vanishes and the Hessian is negative
semidefinite, so the principal part is nonnegative there; a strict subsolution therefore has no
interior maximum. The general case perturbs by `ε exp(λ ⟪e, x⟫)`, a strict subsolution for `λ`
large, and lets `ε` tend to zero. The Euclidean statements with a coefficient matrix and the
operator `nondivOp` follow from the general ones through the dictionary at the end of the file.

The coefficients are asked to be symmetric, uniformly elliptic and, for the transport term,
bounded on the set; the sources also ask for continuity, which the proof does not use.

## Main declarations

* `IsLocalMax.fderiv_fderiv_nonpos`: the Hessian is negative semidefinite at a local maximum.
* `EllipticPdes.Classical.traceHessian`: `tr (A D²u(x))`, the contraction of the Hessian against an
  endomorphism, defined through the canonical tensor and independent of any basis;
  `traceHessian_nonpos` is the trace inequality.
* `EllipticPdes.Classical.nondivOperator`: the operator `L`, with its linearity lemmas.
* `EllipticPdes.Classical.IsUniformlyElliptic`: the symmetric uniformly elliptic coefficient.
* `EllipticPdes.Classical.expInner`: the perturbation `exp (λ ⟪e, x⟫)` and its image under `L`.
* `EllipticPdes.Classical.weak_maximum_principle`: the weak maximum principle for a
  subsolution with no zeroth-order term.
* `EllipticPdes.Classical.weak_minimum_principle`: the same for a supersolution.
* `EllipticPdes.Classical.weak_maximum_principle_of_nonneg`: the weak maximum principle with
  nonnegative zeroth-order coefficient, through the positive part on the boundary.
* `EllipticPdes.Classical.comparison_principle`, `dirichlet_unique`: the corollaries.
* `EllipticPdes.Classical.nondivOp`: the Euclidean operator with a coefficient matrix, and
  the Euclidean forms of the principles above.

## References

L. C. Evans, *Partial Differential Equations* (2nd ed.), §6.4.1 Theorem 1 (p. 344) and
Theorem 2 (p. 346);
D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
§3.1 Theorem 3.1 (p. 32) and Corollary 3.2 (p. 33).
-/


open Set Filter Topology InnerProductSpace Metric TensorProduct
open scoped RealInnerProductSpace

noncomputable section

/-- **One-dimensional second-order test.** A function with a continuous second derivative
near `0` and a local maximum at `0` has nonpositive second derivative at `0`. -/
theorem IsLocalMax.deriv2_nonpos {φ φ' φ'' : ℝ → ℝ} (hmax : IsLocalMax φ 0)
    (h1 : ∀ᶠ t in 𝓝 0, HasDerivAt φ (φ' t) t) (h2 : ∀ᶠ t in 𝓝 0, HasDerivAt φ' (φ'' t) t)
    (hc : ContinuousAt φ'' 0) : φ'' 0 ≤ 0 := by
  by_contra hpos
  have h0 : φ' 0 = 0 := hmax.hasDerivAt_eq_zero h1.self_of_nhds
  obtain ⟨ε, hε, hall⟩ := Metric.eventually_nhds_iff.mp
    (h1.and (h2.and (hc.eventually (lt_mem_nhds (lt_of_not_ge hpos)))))
  have hmem : ∀ t ∈ Ioo (-ε) ε, dist t 0 < ε := fun t ht => by
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ht
  have hmono : StrictMonoOn φ' (Ioo (-ε) ε) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun t ht => ?_) fun t ht => ?_
    · exact (hall (hmem t ht)).2.1.continuousAt.continuousWithinAt
    · rw [interior_Ioo] at ht
      rw [(hall (hmem t ht)).2.1.deriv]
      exact (hall (hmem t ht)).2.2
  have hpos' : ∀ t ∈ Ioo 0 ε, 0 < φ' t := fun t ht => by
    simpa [h0] using hmono ⟨by linarith, hε⟩ ⟨by linarith [ht.1], ht.2⟩ ht.1
  have hφmono : StrictMonoOn φ (Ico 0 ε) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico _ _) (fun t ht => ?_) fun t ht => ?_
    · exact (hall (hmem t ⟨by linarith [ht.1], ht.2⟩)).1.continuousAt.continuousWithinAt
    · rw [interior_Ico] at ht
      rw [(hall (hmem t ⟨by linarith [ht.1], ht.2⟩)).1.deriv]
      exact hpos' t ht
  obtain ⟨η, hη, hmax'⟩ := Metric.eventually_nhds_iff.mp hmax
  obtain ⟨t, ht0, htε, htη⟩ : ∃ t : ℝ, 0 < t ∧ t < ε ∧ t < η :=
    ⟨(ε ⊓ η) / 2, by positivity, by linarith [inf_le_left (a := ε) (b := η)],
      by linarith [inf_le_right (a := ε) (b := η)]⟩
  have hlt := hφmono ⟨le_rfl, hε⟩ ⟨ht0.le, htε⟩ ht0
  have hle := hmax' (y := t) (by rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; exact htη)
  linarith

section Line
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The line `s ↦ x₀ + s ξ` has velocity `ξ`. -/
theorem hasDerivAt_add_smul (x₀ ξ : E) (t : ℝ) : HasDerivAt (fun s : ℝ => x₀ + s • ξ) ξ t := by
  simpa using ((hasDerivAt_id t).smul_const ξ).const_add x₀

/-- The derivative of a differentiable function along a line. -/
theorem HasDerivAt.comp_line {u : E → ℝ} {x₀ ξ : E} {t : ℝ}
    (hu : DifferentiableAt ℝ u (x₀ + t • ξ)) :
    HasDerivAt (fun s => u (x₀ + s • ξ)) (fderiv ℝ u (x₀ + t • ξ) ξ) t :=
  hu.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_add_smul x₀ ξ t)

/-- **Hessian at a local maximum.** A function `C²` at a local maximum `x₀` has
`D²u(x₀)(ξ, ξ) ≤ 0` for every direction `ξ`. -/
theorem IsLocalMax.fderiv_fderiv_nonpos {u : E → ℝ} {x₀ : E} (hmax : IsLocalMax u x₀)
    (hu : ContDiffAt ℝ 2 u x₀) (ξ : E) : fderiv ℝ (fderiv ℝ u) x₀ ξ ξ ≤ 0 := by
  have hline : Continuous fun s : ℝ => x₀ + s • ξ :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hline0 : Tendsto (fun s : ℝ => x₀ + s • ξ) (𝓝 0) (𝓝 x₀) := by
    simpa using hline.tendsto 0
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 u (x₀ + s • ξ) :=
    hline0.eventually (hu.eventually (by decide))
  have hd2 : ∀ y, ContDiffAt ℝ 2 u y → DifferentiableAt ℝ (fderiv ℝ u) y := fun y hy =>
    (hy.fderiv_right (m := 1) (by decide)).differentiableAt (by simp)
  refine IsLocalMax.deriv2_nonpos (φ := fun s => u (x₀ + s • ξ))
    (φ' := fun s => fderiv ℝ u (x₀ + s • ξ) ξ)
    (φ'' := fun s => fderiv ℝ (fderiv ℝ u) (x₀ + s • ξ) ξ ξ) ?_ ?_ ?_ ?_ |>.trans_eq' (by simp)
  · have hm0 : IsLocalMax u ((fun s : ℝ => x₀ + s • ξ) 0) := by simpa using hmax
    exact hm0.comp_continuous (g := fun s : ℝ => x₀ + s • ξ) (b := 0) hline.continuousAt
  · filter_upwards [hev] with s hs
    exact HasDerivAt.comp_line (hs.differentiableAt (by simp))
  · filter_upwards [hev] with s hs
    have h := ((hd2 _ hs).hasFDerivAt.clm_apply
      (hasFDerivAt_const ξ (x₀ + s • ξ))).comp_hasDerivAt s (hasDerivAt_add_smul x₀ ξ s)
    exact h.congr_deriv (by simp)
  · have hcont : ContinuousAt (fderiv ℝ (fderiv ℝ u)) x₀ :=
      ((hu.fderiv_right (m := 1) (by decide)).fderiv_right (m := 0) (by decide)).continuousAt
    exact ((hcont.comp_of_eq hline.continuousAt (by simp)).clm_apply continuousAt_const).clm_apply
      continuousAt_const

end Line

namespace EllipticPdes.Classical

section Hessian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The contraction `tr (A D²u(x))` of the Hessian of `u` at `x` against an endomorphism `A`,
that is `∑ᵢ D²u(x)(A vᵢ, vᵢ)` for any orthonormal basis `v`
(`traceHessian_eq_sum`). It is the second-order part of a non-divergence-form operator, and
`traceHessian 1 u` is the Laplacian. -/
noncomputable def traceHessian (A : E →L[ℝ] E) (u : E → ℝ) (x : E) : ℝ :=
  tensorIteratedFDerivTwo ℝ u x
    (TensorProduct.map A.toLinearMap LinearMap.id (canonicalCovariantTensor E))

/-- `tr (A D²u(x))` is `∑ᵢ D²u(x)(A vᵢ, vᵢ)` for every orthonormal basis `v`. -/
theorem traceHessian_eq_sum {ι : Type*} [Fintype ι] (v : OrthonormalBasis ι ℝ E) (A : E →L[ℝ] E)
    (u : E → ℝ) (x : E) :
    traceHessian A u x = ∑ i, fderiv ℝ (fderiv ℝ u) x (A (v i)) (v i) := by
  simp [traceHessian, canonicalCovariantTensor_eq_sum E v,
    tensorIteratedFDerivTwo_eq_iteratedFDeriv,
    iteratedFDeriv_two_apply, map_sum]

/-- `tr (A D²u(x))` in terms of the iterated derivative. -/
theorem traceHessian_eq_sum_iteratedFDeriv {ι : Type*} [Fintype ι] (v : OrthonormalBasis ι ℝ E)
    (A : E →L[ℝ] E) (u : E → ℝ) (x : E) :
    traceHessian A u x = ∑ i, iteratedFDeriv ℝ 2 u x ![A (v i), v i] := by
  simp [traceHessian, canonicalCovariantTensor_eq_sum E v,
    tensorIteratedFDerivTwo_eq_iteratedFDeriv,
    map_sum]

/-- `tr (A D²u)` is linear in `u` at a point where both functions are `C²`. -/
theorem traceHessian_add_smul (A : E →L[ℝ] E) {u v : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x)
    (hv : ContDiffAt ℝ 2 v x) (ε : ℝ) :
    traceHessian A (fun y => u y + ε * v y) x = traceHessian A u x + ε * traceHessian A v x := by
  have h : iteratedFDeriv ℝ 2 (fun y => u y + ε * v y) x
      = iteratedFDeriv ℝ 2 u x + ε • iteratedFDeriv ℝ 2 v x := by
    rw [← iteratedFDeriv_const_smul_apply' (a := ε) hv]
    exact iteratedFDeriv_add_apply hu (hv.const_smul ε)
  simp only [traceHessian_eq_sum_iteratedFDeriv (stdOrthonormalBasis ℝ E), h, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  simp

/-- `tr (A D²u)` vanishes on constants. -/
theorem traceHessian_const (A : E →L[ℝ] E) (K : ℝ) (x : E) :
    traceHessian A (fun _ => K) x = 0 := by
  simp [traceHessian_eq_sum_iteratedFDeriv (stdOrthonormalBasis ℝ E),
    iteratedFDeriv_const_of_ne two_ne_zero]

/-- **Trace inequality.** For a symmetric positive semidefinite `A` and a function whose Hessian
at `x` is negative semidefinite, `tr (A D²u(x)) ≤ 0`. In an eigenbasis of `A` the sum is
`∑ μᵢ D²u(x)(wᵢ, wᵢ)` with `μᵢ ≥ 0`. -/
theorem traceHessian_nonpos {A : E →L[ℝ] E} (hsymm : (A : E →ₗ[ℝ] E).IsSymmetric)
    (hpsd : ∀ ξ, 0 ≤ ⟪A ξ, ξ⟫) {u : E → ℝ} {x : E}
    (h : ∀ ξ, fderiv ℝ (fderiv ℝ u) x ξ ξ ≤ 0) : traceHessian A u x ≤ 0 := by
  rw [traceHessian_eq_sum (hsymm.eigenvectorBasis rfl)]
  refine Finset.sum_nonpos fun i _ => ?_
  set w := hsymm.eigenvectorBasis rfl i
  have hAw : A w = (hsymm.eigenvalues rfl i) • w := hsymm.apply_eigenvectorBasis rfl i
  have hμ : 0 ≤ hsymm.eigenvalues rfl i := by
    have := hpsd w
    rw [hAw, real_inner_smul_left, real_inner_self_eq_norm_sq,
      (hsymm.eigenvectorBasis rfl).norm_eq_one i] at this
    simpa using this
  rw [hAw, map_smul]
  exact mul_nonpos_of_nonneg_of_nonpos hμ (h w)

/-- `tr (A D²u)` is nonpositive at a local maximum of a `C²` function, for `A` symmetric and
positive semidefinite. -/
theorem traceHessian_nonpos_of_isLocalMax {A : E →L[ℝ] E} (hsymm : (A : E →ₗ[ℝ] E).IsSymmetric)
    (hpsd : ∀ ξ, 0 ≤ ⟪A ξ, ξ⟫) {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x)
    (hmax : IsLocalMax u x) : traceHessian A u x ≤ 0 :=
  traceHessian_nonpos hsymm hpsd (hmax.fderiv_fderiv_nonpos hu)

/-- **Non-divergence-form operator** `L u = -tr (A D²u) + D u (b) + c u`. -/
noncomputable def nondivOperator (A : E → E →L[ℝ] E) (b : E → E) (c : E → ℝ) (u : E → ℝ)
    (x : E) : ℝ :=
  -traceHessian (A x) u x + fderiv ℝ u x (b x) + c x * u x

/-- **Operator at an interior local maximum.** The gradient vanishes and the Hessian
contraction is nonpositive, so `L u ≥ c u` there. -/
theorem le_nondivOperator_of_isLocalMax {A : E → E →L[ℝ] E} {b : E → E} {c : E → ℝ} {x : E}
    (hsymm : (A x : E →ₗ[ℝ] E).IsSymmetric) (hpsd : ∀ ξ, 0 ≤ ⟪A x ξ, ξ⟫) {u : E → ℝ}
    (hu : ContDiffAt ℝ 2 u x) (hmax : IsLocalMax u x) : c x * u x ≤ nondivOperator A b c u x := by
  have := traceHessian_nonpos_of_isLocalMax hsymm hpsd hu hmax
  rw [nondivOperator, hmax.fderiv_eq_zero]
  simp only [zero_apply, add_zero]
  linarith

/-- **Linearity of the operator** at a point where both functions are `C²`. -/
theorem nondivOperator_add_smul (A : E → E →L[ℝ] E) (b : E → E) (c : E → ℝ) {u v : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) (ε : ℝ) :
    nondivOperator A b c (fun y => u y + ε * v y) x
      = nondivOperator A b c u x + ε * nondivOperator A b c v x := by
  have h1 := hu.differentiableAt (by simp)
  have h2 := hv.differentiableAt (by simp)
  simp only [nondivOperator, traceHessian_add_smul _ hu hv, fderiv_fun_add h1 (h2.const_mul ε),
    fderiv_const_mul h2 ε, add_apply, smul_apply,
    smul_eq_mul]
  ring

/-- The operator on a constant. -/
theorem nondivOperator_const (A : E → E →L[ℝ] E) (b : E → E) (c : E → ℝ) (K : ℝ) (x : E) :
    nondivOperator A b c (fun _ => K) x = c x * K := by
  simp [nondivOperator, traceHessian_const]

/-- The operator on a function minus a constant. -/
theorem nondivOperator_sub_const (A : E → E →L[ℝ] E) (b : E → E) (c : E → ℝ) {u : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) (K : ℝ) :
    nondivOperator A b c (fun y => u y - K) x = nondivOperator A b c u x - c x * K := by
  have h := nondivOperator_add_smul A b c hu (contDiffAt_const (c := (1 : ℝ))) (-K) (x := x)
  simp only [nondivOperator_const, mul_one] at h
  have e : (fun y => u y - K) = fun y => u y + -K := by ext; ring
  rw [e, h]
  ring

/-- The operator on a negative. -/
theorem nondivOperator_neg (A : E → E →L[ℝ] E) (b : E → E) (c : E → ℝ) {u : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) :
    nondivOperator A b c (fun y => -u y) x = -nondivOperator A b c u x := by
  have h := nondivOperator_add_smul A b c (contDiffAt_const (c := (0 : ℝ))) hu (-1) (x := x)
  simp only [nondivOperator_const, mul_zero, zero_add, neg_mul, one_mul] at h
  simpa using h

/-- The operator on a difference. -/
theorem nondivOperator_sub (A : E → E →L[ℝ] E) (b : E → E) (c : E → ℝ) {u v : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    nondivOperator A b c (fun y => u y - v y) x
      = nondivOperator A b c u x - nondivOperator A b c v x := by
  have h := nondivOperator_add_smul A b c hu hv (-1)
  have e : (fun y => u y + (-1) * v y) = fun y => u y - v y := by ext; ring
  rw [e] at h
  rw [h]
  ring

/-- The operator at a point depends only on the germ of the function. -/
theorem nondivOperator_congr_of_eventuallyEq (A : E → E →L[ℝ] E) (b : E → E) (c : E → ℝ)
    {u v : E → ℝ} {x : E} (h : u =ᶠ[𝓝 x] v) :
    nondivOperator A b c u x = nondivOperator A b c v x := by
  simp only [nondivOperator, traceHessian_eq_sum_iteratedFDeriv (stdOrthonormalBasis ℝ E),
    h.fderiv_eq, h.eq_of_nhds, (h.iteratedFDeriv ℝ 2).eq_of_nhds]

/-- Changing the zeroth-order coefficient changes the operator by the difference times the
function. -/
theorem nondivOperator_congr_zeroth (A : E → E →L[ℝ] E) (b : E → E) (c c' : E → ℝ) (u : E → ℝ)
    (x : E) : nondivOperator A b c' u x = nondivOperator A b c u x + (c' x - c x) * u x := by
  unfold nondivOperator
  ring


/-- The trace of `A` against a Hessian of rank one plus a multiple of the inner product:
if `D²u(x)(ξ, η) = α ⟪p, ξ⟫ ⟪q, η⟫ + β ⟪ξ, η⟫` then `tr (A D²u(x)) = α ⟪p, A q⟫ + β tr A`. -/
theorem traceHessian_eq_of_fderiv_fderiv {A : E →L[ℝ] E} {u : E → ℝ} {x : E} {α β : ℝ} {p q : E}
    (h : ∀ ξ η, fderiv ℝ (fderiv ℝ u) x ξ η = α * ⟪p, ξ⟫ * ⟪q, η⟫ + β * ⟪ξ, η⟫) :
    traceHessian A u x = α * ⟪p, A q⟫ + β * LinearMap.trace ℝ E (A : E →ₗ[ℝ] E) := by
  let v := stdOrthonormalBasis ℝ E
  have h1 : ⟪p, A q⟫ = ∑ i, ⟪p, A (v i)⟫ * ⟪q, v i⟫ := by
    conv_lhs => rw [← v.sum_repr' q]
    simp [map_sum, inner_sum, real_inner_smul_right, mul_comm, real_inner_comm]
  rw [traceHessian_eq_sum v, LinearMap.trace_eq_sum_inner _ v, h1, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h, real_inner_comm (v i) (A (v i))]
  simp only [ContinuousLinearMap.coe_coe]
  ring

end Hessian

section Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `A` is a symmetric, uniformly elliptic coefficient on `U` with constant `θ`:
`θ ‖ξ‖² ≤ ⟪A x ξ, ξ⟫` for all `x ∈ U`. -/
structure IsUniformlyElliptic (A : E → E →L[ℝ] E) (U : Set E) (θ : ℝ) : Prop where
  /-- The ellipticity constant is positive. -/
  pos : 0 < θ
  /-- The coefficient is symmetric. -/
  symm : ∀ x ∈ U, (A x : E →ₗ[ℝ] E).IsSymmetric
  /-- The quadratic form is bounded below by `θ ‖ξ‖²`. -/
  coercive : ∀ x ∈ U, ∀ ξ, θ * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫

namespace IsUniformlyElliptic

variable {A : E → E →L[ℝ] E} {U V : Set E} {θ : ℝ}

/-- A uniformly elliptic coefficient has a nonnegative quadratic form. -/
theorem psd (h : IsUniformlyElliptic A U θ) {x : E} (hx : x ∈ U) (ξ : E) : 0 ≤ ⟪A x ξ, ξ⟫ :=
  (mul_nonneg h.pos.le (sq_nonneg _)).trans (h.coercive x hx ξ)

/-- Uniform ellipticity restricts to a subset. -/
theorem mono (h : IsUniformlyElliptic A U θ) (hVU : V ⊆ U) : IsUniformlyElliptic A V θ :=
  ⟨h.pos, fun x hx => h.symm x (hVU hx), fun x hx => h.coercive x (hVU hx)⟩

/-- At a unit vector `e` the coefficient is at least `θ`. -/
theorem le_inner_self (h : IsUniformlyElliptic A U θ) {x : E} (hx : x ∈ U) {e : E}
    (he : ‖e‖ = 1) : θ ≤ ⟪A x e, e⟫ := by
  simpa [he] using h.coercive x hx e

end IsUniformlyElliptic

end Elliptic

section ExpInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The perturbation `x ↦ exp (λ ⟪e, x⟫)`. -/
def expInner (lam : ℝ) (e x : E) : ℝ := Real.exp (lam * ⟪e, x⟫)

/-- The perturbation is positive. -/
theorem expInner_pos (lam : ℝ) (e x : E) : 0 < expInner lam e x := Real.exp_pos _

/-- The perturbation is smooth. -/
theorem contDiff_expInner (lam : ℝ) (e : E) {n : WithTop ℕ∞} : ContDiff ℝ n (expInner lam e) :=
  Real.contDiff_exp.comp (contDiff_const.mul (contDiff_const.inner ℝ contDiff_id))

/-- The derivative of the perturbation. -/
theorem hasFDerivAt_expInner (lam : ℝ) (e x : E) :
    HasFDerivAt (expInner lam e) (expInner lam e x • (lam • innerSL ℝ e)) x := by
  have h1 : HasFDerivAt (fun y : E => lam * ⟪e, y⟫) (lam • innerSL ℝ e) x :=
    (innerSL ℝ e).hasFDerivAt.const_mul lam
  exact (Real.hasDerivAt_exp (lam * ⟪e, x⟫)).comp_hasFDerivAt x h1

/-- The derivative of the perturbation on a vector. -/
theorem fderiv_expInner_apply (lam : ℝ) (e x ξ : E) :
    fderiv ℝ (expInner lam e) x ξ = lam * expInner lam e x * ⟪e, ξ⟫ := by
  simp [(hasFDerivAt_expInner lam e x).fderiv]
  ring

/-- The second derivative of the perturbation. -/
theorem fderiv_fderiv_expInner_apply (lam : ℝ) (e x ξ η : E) :
    fderiv ℝ (fderiv ℝ (expInner lam e)) x ξ η = lam ^ 2 * expInner lam e x * ⟪e, ξ⟫ * ⟪e, η⟫ := by
  have hf : fderiv ℝ (expInner lam e) = fun y => expInner lam e y • (lam • innerSL ℝ e) :=
    funext fun y => (hasFDerivAt_expInner lam e y).fderiv
  rw [hf, ((hasFDerivAt_expInner lam e x).smul_const (lam • innerSL ℝ e)).fderiv]
  simp
  ring

variable [FiniteDimensional ℝ E]

/-- **Operator on the perturbation.** -/
theorem nondivOperator_expInner (A : E → E →L[ℝ] E) (b : E → E) (c : E → ℝ) (lam : ℝ) (e x : E) :
    nondivOperator A b c (expInner lam e) x
      = (-(lam ^ 2 * ⟪e, A x e⟫) + lam * ⟪e, b x⟫ + c x) * expInner lam e x := by
  rw [nondivOperator, traceHessian_eq_of_fderiv_fderiv (α := lam ^ 2 * expInner lam e x) (β := 0)
    (p := e) (q := e) fun ξ η => by simp [fderiv_fderiv_expInner_apply]]
  simp [fderiv_expInner_apply]
  ring

end ExpInner


end EllipticPdes.Classical

section Topology

/-- A bounded nonempty set in a nontrivial real normed space has nonempty frontier. -/
theorem Bornology.IsBounded.frontier_nonempty {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] {U : Set E} (hb : Bornology.IsBounded U) (hne : U.Nonempty) :
    (frontier U).Nonempty := by
  rw [Set.nonempty_iff_ne_empty, Ne, frontier_eq_empty_iff]
  rintro (h | h)
  · exact hne.ne_empty h
  · exact NormedSpace.unbounded_univ ℝ E (h ▸ hb)

/-- A function continuous on the compact closure of a nonempty open set and with no local
maximum in the set attains its maximum over the closure on the frontier. -/
theorem IsOpen.exists_mem_frontier_isMaxOn_of_not_isLocalMax {X : Type*} [TopologicalSpace X]
    {U : Set X} {w : X → ℝ} (hU : IsOpen U) (hcl : IsCompact (closure U)) (hne : U.Nonempty)
    (hw : ContinuousOn w (closure U)) (hno : ∀ z ∈ U, ¬ IsLocalMax w z) :
    ∃ z ∈ frontier U, ∀ x ∈ closure U, w x ≤ w z := by
  obtain ⟨z, hz, hmax⟩ := hcl.exists_isMaxOn (hne.mono subset_closure) hw
  refine ⟨z, ?_, fun x hx => hmax hx⟩
  rw [hU.frontier_eq]
  exact ⟨hz, fun hzU => hno z hzU (hmax.isLocalMax (mem_of_superset (hU.mem_nhds hzU)
    subset_closure))⟩

end Topology

section MatrixTrace

open Matrix

/-- **Trace inequality.** For `A` positive semidefinite and `-H` positive semidefinite,
`∑ᵢⱼ Aᵢⱼ Hᵢⱼ ≤ 0`. Through the spectral theorem `A = U D U*`, the sum is the trace of `A H`,
which is the trace of `D (U* H U)`, a sum of nonnegative eigenvalues times the nonpositive
diagonal entries of `U* H U`. -/
theorem Matrix.PosSemidef.sum_mul_le_zero {n : Type*} [Fintype n]
    {A H : Matrix n n ℝ} (hA : A.PosSemidef) (hH : (-H).PosSemidef) :
    ∑ i, ∑ j, A i j * H i j ≤ 0 := by
  classical
  have hHs : ∀ i j, H i j = H j i := fun i j => by
    have := congrFun (congrFun hH.1 i) j
    simp only [conjTranspose_eq_transpose_of_trivial, transpose_apply, Matrix.neg_apply] at this
    linarith
  have htr : ∑ i, ∑ j, A i j * H i j = trace (A * H) := by
    simp only [trace, diag_apply, mul_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hHs i j]
  set U : Matrix n n ℝ := (hA.1.eigenvectorUnitary : Matrix n n ℝ)
  have hspec : A = U * diagonal hA.1.eigenvalues * star U := by
    have := hA.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [RCLike.ofReal_real_eq_id, U] using this
  have hconj : (star U * (-H) * U).PosSemidef := by
    have := hH.conjTranspose_mul_mul_same U
    rwa [← star_eq_conjTranspose] at this
  have hdiag : ∀ k, (star U * H * U) k k ≤ 0 := fun k => by
    have h1 := hconj.diag_nonneg (i := k)
    rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_apply] at h1
    linarith
  rw [htr, show trace (A * H) = trace (diagonal hA.1.eigenvalues * (star U * H * U)) by
    conv_lhs => rw [hspec]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]]
  simp only [trace, diag_apply, diagonal_mul]
  exact Finset.sum_nonpos fun k _ => mul_nonpos_of_nonneg_of_nonpos (hA.eigenvalues_nonneg k)
    (hdiag k)

end MatrixTrace

namespace EllipticPdes.Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : E → E →L[ℝ] E} {b : E → E} {c : E → ℝ} {U : Set E} {θ B : ℝ}

namespace nondivOperator

/-- **The perturbation is a strict subsolution.** On a set where `A` is uniformly elliptic with
constant `θ` and `⟪b, e⟫ ≤ B` for a unit vector `e`, the function `exp (λ ⟪e, x⟫)` with
`λ = (B + 1) / θ` has `L v < 0` in the absence of a zeroth-order term. -/
theorem expInner_neg (hA : IsUniformlyElliptic A U θ) {e : E} (he : ‖e‖ = 1)
    (hB : 0 ≤ B) (hb : ∀ x ∈ U, ⟪b x, e⟫ ≤ B) {z : E} (hz : z ∈ U) :
    nondivOperator A b (fun _ => 0) (expInner ((B + 1) / θ) e) z < 0 := by
  rw [nondivOperator_expInner]
  have hθ := hA.pos
  have hlam : (B + 1) / θ * θ = B + 1 := div_mul_cancel₀ _ hθ.ne'
  have hlam0 : 0 < (B + 1) / θ := by positivity
  have h1 : θ ≤ ⟪e, A z e⟫ := by simpa [real_inner_comm] using hA.le_inner_self hz he
  have h2 : ⟪e, b z⟫ ≤ B := by simpa [real_inner_comm] using hb z hz
  refine mul_neg_of_neg_of_pos ?_ (expInner_pos _ _ _)
  nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg ((B + 1) / θ)),
    mul_le_mul_of_nonneg_left h2 hlam0.le]

/-- **Weak maximum principle** (Evans §6.4.1 Theorem 1(i), Gilbarg and Trudinger Theorem 3.1). Let
`U` be a bounded open nonempty subset of a finite-dimensional real
inner product space, `L` a non-divergence-form operator with symmetric uniformly elliptic
coefficient, no zeroth-order term and transport `b` with `⟪b, e⟫ ≤ B` along a unit vector `e`, and
`u` a function `C²` on `U` and continuous on its closure with `L u ≤ 0` on `U`. Then the maximum
of `u` over the closure is attained on the boundary. -/
theorem weak_maximum_principle (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty)
    (hA : IsUniformlyElliptic A U θ) {e : E} (he : ‖e‖ = 1) (hb : ∀ x ∈ U, ⟪b x, e⟫ ≤ B)
    {u : E → ℝ} (hu : ContDiffOn ℝ 2 u U) (huc : ContinuousOn u (closure U))
    (hsub : ∀ x ∈ U, nondivOperator A b (fun _ => 0) u x ≤ 0) :
    ∃ y ∈ frontier U, ∀ x ∈ closure U, u x ≤ u y := by
  have hcl := hUb.isCompact_closure
  set v := expInner ((max B 0 + 1) / θ) e with hv
  have hvd : ContDiff ℝ 2 v := contDiff_expInner _ _
  have hvc : Continuous v := hvd.continuous
  have hbB : ∀ x ∈ U, ⟪b x, e⟫ ≤ max B 0 := fun x hx => (hb x hx).trans (le_max_left _ _)
  -- for `ε > 0` the maximum of `u + ε v` over the closure lies on the frontier
  have key : ∀ ε > 0, ∃ z ∈ frontier U, ∀ x ∈ closure U, u x + ε * v x ≤ u z + ε * v z :=
    fun ε hε => hU.exists_mem_frontier_isMaxOn_of_not_isLocalMax hcl hUne
      (huc.add (continuousOn_const.mul hvc.continuousOn)) fun z hzU hloc => by
        have hu2 := hu.contDiffAt (hU.mem_nhds hzU)
        have hv2 : ContDiffAt ℝ 2 v z := hvd.contDiffAt
        have h1 := le_nondivOperator_of_isLocalMax (c := fun _ => (0 : ℝ)) (b := b)
          (hA.symm z hzU) (hA.psd hzU) (hu2.add (contDiffAt_const.mul hv2)) hloc
        rw [nondivOperator_add_smul A b _ hu2 hv2] at h1
        have h2 := expInner_neg hA he (le_max_right B 0) hbB hzU
        linarith [hsub z hzU, mul_neg_of_pos_of_neg hε h2]
  have hfr : IsCompact (frontier U) :=
    hcl.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨z₁, hz₁, -⟩ := key 1 one_pos
  obtain ⟨y, hyfr, hymax⟩ := hfr.exists_isMaxOn ⟨z₁, hz₁⟩ (huc.mono frontier_subset_closure)
  refine ⟨y, hyfr, fun x hx => ?_⟩
  obtain ⟨z₀, -, hz₀⟩ := hcl.exists_isMaxOn ⟨x, hx⟩ hvc.continuousOn
  have hM : 0 < v z₀ := expInner_pos _ _ _
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨z, hzfr, hz⟩ := key (η / v z₀) (div_pos hη hM)
  have h1 := hz x hx
  have h2 : u z ≤ u y := hymax hzfr
  have h3 : v z ≤ v z₀ := hz₀ (frontier_subset_closure hzfr)
  have h4 : η / v z₀ * v z ≤ η := by
    calc η / v z₀ * v z ≤ η / v z₀ * v z₀ := by gcongr
      _ = η := div_mul_cancel₀ _ hM.ne'
  have h5 : 0 < η / v z₀ * v x := mul_pos (div_pos hη hM) (expInner_pos _ _ _)
  linarith

/-- **Weak minimum principle for supersolutions** (Evans §6.4.1 Theorem 1(ii)): a supersolution
attains its minimum over the closure on the boundary. -/
theorem weak_minimum_principle (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty)
    (hA : IsUniformlyElliptic A U θ) {e : E} (he : ‖e‖ = 1) (hb : ∀ x ∈ U, ⟪b x, e⟫ ≤ B)
    {u : E → ℝ} (hu : ContDiffOn ℝ 2 u U) (huc : ContinuousOn u (closure U))
    (hsup : ∀ x ∈ U, 0 ≤ nondivOperator A b (fun _ => 0) u x) :
    ∃ y ∈ frontier U, ∀ x ∈ closure U, u y ≤ u x := by
  have hneg : ∀ x ∈ U, nondivOperator A b (fun _ => 0) (fun y => -u y) x ≤ 0 := fun x hx => by
    rw [nondivOperator_neg A b _ (hu.contDiffAt (hU.mem_nhds hx))]
    linarith [hsup x hx]
  obtain ⟨y, hy, hmax⟩ := weak_maximum_principle hU hUb hUne hA he hb hu.neg huc.neg hneg
  exact ⟨y, hy, fun x hx => by linarith [hmax x hx]⟩

/-- **Weak maximum principle with nonnegative zeroth-order coefficient** (Evans §6.4.1
Theorem 2(i), Gilbarg and Trudinger Corollary 3.2). With `c ≥ 0`, a
subsolution is bounded on the closure by the maximum of its positive part over the boundary. -/
theorem weak_maximum_principle_of_nonneg (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hUne : U.Nonempty) (hA : IsUniformlyElliptic A U θ) {e : E} (he : ‖e‖ = 1)
    (hb : ∀ x ∈ U, ⟪b x, e⟫ ≤ B) (hc : ∀ x ∈ U, 0 ≤ c x) {u : E → ℝ} (hu : ContDiffOn ℝ 2 u U)
    (huc : ContinuousOn u (closure U)) (hsub : ∀ x ∈ U, nondivOperator A b c u x ≤ 0) :
    ∃ y ∈ frontier U, ∀ x ∈ closure U, u x ≤ max (u y) 0 := by
  have : Nontrivial E := ⟨⟨e, 0, fun h => by simp [h] at he⟩⟩
  have hfr : IsCompact (frontier U) :=
    hUb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨y, hyfr, hymax⟩ := hfr.exists_isMaxOn (hUb.frontier_nonempty hUne)
    (huc.mono frontier_subset_closure)
  refine ⟨y, hyfr, fun x hx => ?_⟩
  by_contra hlt
  push Not at hlt
  set K := max (u y) 0 with hK
  set V := U ∩ {z | K < u z} with hV
  have hVo : IsOpen V := hu.continuousOn.isOpen_inter_preimage hU isOpen_Ioi
  have hVU : V ⊆ U := inter_subset_left
  have hxV : x ∈ closure V := by
    have hev : ∀ᶠ z in 𝓝[U] x, K < u z :=
      ((huc x hx).mono subset_closure).eventually (lt_mem_nhds hlt)
    rw [mem_closure_iff_nhdsWithin_neBot, hV, nhdsWithin_inter_of_mem' hev]
    exact mem_closure_iff_nhdsWithin_neBot.mp hx
  obtain ⟨y', hy'fr, hy'max⟩ := weak_maximum_principle hVo (hUb.subset hVU)
    (closure_nonempty_iff.mp ⟨x, hxV⟩) (hA.mono hVU)
    he (fun z hz => hb z (hVU hz)) (hu.mono hVU) (huc.mono (closure_mono hVU)) fun z hz => by
      have := nondivOperator_congr_zeroth A b c (fun _ => 0) u z
      have h3 : 0 ≤ c z * u z := mul_nonneg (hc z (hVU hz)) ((le_max_right _ _).trans hz.2.le)
      linarith [hsub z (hVU hz), nondivOperator_congr_zeroth A b (fun _ => 0) c u z]
  have hy'cl := (hVo.frontier_eq ▸ hy'fr : y' ∈ closure V \ V)
  have hy'K : u y' ≤ K := by
    by_cases hy'U : y' ∈ U
    · exact not_lt.mp fun h => hy'cl.2 ⟨hy'U, h⟩
    · refine (hymax ?_).trans (le_max_left _ _)
      rw [hU.frontier_eq]
      exact ⟨closure_mono hVU hy'cl.1, hy'U⟩
  linarith [hy'max x hxV]

/-- **Strict maximum principle** (first step of the proof of Gilbarg and Trudinger Theorem 3.1). A
strict subsolution, meaning `L u < 0` at
a point, has no local maximum there whenever `c u ≥ 0` at the point. -/
theorem not_isLocalMax_of_neg {x₀ : E} (hsymm : (A x₀ : E →ₗ[ℝ] E).IsSymmetric)
    (hpsd : ∀ ξ, 0 ≤ ⟪A x₀ ξ, ξ⟫) {u : E → ℝ} (hu : ContDiffAt ℝ 2 u x₀)
    (hcu : 0 ≤ c x₀ * u x₀) (hstrict : nondivOperator A b c u x₀ < 0) : ¬ IsLocalMax u x₀ :=
  fun hmax => absurd (le_nondivOperator_of_isLocalMax (b := b) (c := c) hsymm hpsd hu hmax)
    (not_le.mpr (hstrict.trans_le hcu))

/-- **Comparison principle** (Gilbarg and Trudinger Theorem 3.3). With
`c ≥ 0`, if `L u ≤ L v` on the set and `u ≤ v` on the boundary, then `u ≤ v` on the closure. -/
theorem comparison_principle (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty)
    (hA : IsUniformlyElliptic A U θ) {e : E} (he : ‖e‖ = 1) (hb : ∀ x ∈ U, ⟪b x, e⟫ ≤ B)
    (hc : ∀ x ∈ U, 0 ≤ c x) {u v : E → ℝ} (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U)
    (huc : ContinuousOn u (closure U)) (hvc : ContinuousOn v (closure U))
    (hL : ∀ x ∈ U, nondivOperator A b c u x ≤ nondivOperator A b c v x)
    (hbd : ∀ x ∈ frontier U, u x ≤ v x) : ∀ x ∈ closure U, u x ≤ v x := by
  obtain ⟨y, hy, hmax⟩ := weak_maximum_principle_of_nonneg hU hUb hUne hA he hb hc
    (hu.add (contDiffOn_const.mul hv)) (huc.add (continuousOn_const.mul hvc)) (u := fun z =>
      u z + (-1) * v z) fun x hx => by
    rw [nondivOperator_add_smul A b c (hu.contDiffAt (hU.mem_nhds hx))
      (hv.contDiffAt (hU.mem_nhds hx))]
    linarith [hL x hx]
  intro x hx
  have h1 := hmax x hx
  rw [max_eq_right (by linarith [hbd y hy])] at h1
  linarith

/-- **Bound by the boundary values** (Gilbarg and Trudinger Corollary 3.2, second clause). With
`c ≥ 0`, a solution of `L u = 0` on a bounded open set is bounded in absolute value on the
closure by the maximum of `|u|` over the boundary. -/
theorem abs_le_of_eq_zero (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hUne : U.Nonempty) (hA : IsUniformlyElliptic A U θ) {e : E} (he : ‖e‖ = 1)
    (hb : ∀ x ∈ U, ⟪b x, e⟫ ≤ B) (hc : ∀ x ∈ U, 0 ≤ c x) {u : E → ℝ} (hu : ContDiffOn ℝ 2 u U)
    (huc : ContinuousOn u (closure U)) (hsol : ∀ x ∈ U, nondivOperator A b c u x = 0) :
    ∃ y ∈ frontier U, ∀ x ∈ closure U, |u x| ≤ |u y| := by
  have : Nontrivial E := ⟨⟨e, 0, fun h => by simp [h] at he⟩⟩
  have hfr : IsCompact (frontier U) :=
    hUb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨y, hyfr, hymax⟩ := hfr.exists_isMaxOn (hUb.frontier_nonempty hUne)
    (huc.mono frontier_subset_closure).abs
  refine ⟨y, hyfr, fun x hx => ?_⟩
  obtain ⟨y₁, hy₁, h₁⟩ := weak_maximum_principle_of_nonneg hU hUb hUne hA he hb hc hu huc
    fun z hz => (hsol z hz).le
  obtain ⟨y₂, hy₂, h₂⟩ := weak_maximum_principle_of_nonneg hU hUb hUne hA he hb hc hu.neg huc.neg
    fun z hz => by rw [nondivOperator_neg A b c (hu.contDiffAt (hU.mem_nhds hz)), hsol z hz,
      neg_zero]
  have hx₁ : u x ≤ |u y| := (h₁ x hx).trans (max_le ((le_abs_self _).trans (hymax hy₁))
    (abs_nonneg _))
  have hx₂ : -u x ≤ |u y| := (h₂ x hx).trans (max_le ((neg_le_abs _).trans (hymax hy₂))
    (abs_nonneg _))
  exact abs_le.mpr ⟨by linarith, hx₁⟩

/-- **Weak minimum principle with nonnegative zeroth-order coefficient** (Evans §6.4.1
Theorem 2(ii)). With `c ≥ 0`, a supersolution is bounded below on the closure by the minimum of
its negative part over the boundary. -/
theorem weak_minimum_principle_of_nonneg (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hUne : U.Nonempty) (hA : IsUniformlyElliptic A U θ) {e : E} (he : ‖e‖ = 1)
    (hb : ∀ x ∈ U, ⟪b x, e⟫ ≤ B) (hc : ∀ x ∈ U, 0 ≤ c x) {u : E → ℝ} (hu : ContDiffOn ℝ 2 u U)
    (huc : ContinuousOn u (closure U)) (hsup : ∀ x ∈ U, 0 ≤ nondivOperator A b c u x) :
    ∃ y ∈ frontier U, ∀ x ∈ closure U, min (u y) 0 ≤ u x := by
  obtain ⟨y, hy, hmax⟩ := weak_maximum_principle_of_nonneg hU hUb hUne hA he hb hc hu.neg huc.neg
    fun x hx => by
      rw [nondivOperator_neg A b c (hu.contDiffAt (hU.mem_nhds hx))]
      linarith [hsup x hx]
  refine ⟨y, hy, fun x hx => ?_⟩
  have h := hmax x hx
  have e : min (u y) 0 = -max (-u y) 0 := by rw [← min_neg_neg, neg_neg, neg_zero]
  rw [e]
  linarith

/-- **Uniqueness for the Dirichlet problem** (Gilbarg and Trudinger Theorem 3.3). With `c ≥ 0`, two
functions
with the same image under `L` on the set and the same boundary values agree on the closure. -/
theorem dirichlet_unique (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty)
    (hA : IsUniformlyElliptic A U θ) {e : E} (he : ‖e‖ = 1) (hb : ∀ x ∈ U, ⟪b x, e⟫ ≤ B)
    (hc : ∀ x ∈ U, 0 ≤ c x) {u v : E → ℝ} (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U)
    (huc : ContinuousOn u (closure U)) (hvc : ContinuousOn v (closure U))
    (hL : ∀ x ∈ U, nondivOperator A b c u x = nondivOperator A b c v x)
    (hbd : ∀ x ∈ frontier U, u x = v x) : ∀ x ∈ closure U, u x = v x := fun x hx =>
  le_antisymm
    (comparison_principle hU hUb hUne hA he hb hc hu hv huc hvc (fun x hx => (hL x hx).le)
      (fun x hx => (hbd x hx).le) x hx)
    (comparison_principle hU hUb hUne hA he hb hc hv hu hvc huc (fun x hx => (hL x hx).ge)
      (fun x hx => (hbd x hx).ge) x hx)

end nondivOperator

/-- **Trace inequality** for matrices (`Fin d`-indexed form). -/
theorem sum_mul_nonpos_of_posSemidef {d : ℕ} {A H : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (hH : (-H).PosSemidef) : ∑ i, ∑ j, A i j * H i j ≤ 0 :=
  hA.sum_mul_le_zero hH

/-! ### Euclidean space with a coefficient matrix -/

open EllipticPdes.Sobolev (partialD partialD_apply)

variable {d : ℕ}

/-- **Hessian at an interior local maximum** on Euclidean space. -/
theorem sndFDeriv_nonpos_of_isLocalMax {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 2 u x₀) (hmax : IsLocalMax u x₀)
    (ξ : EuclideanSpace ℝ (Fin d)) : fderiv ℝ (fderiv ℝ u) x₀ ξ ξ ≤ 0 :=
  hmax.fderiv_fderiv_nonpos hu ξ

/-- **Non-divergence-form operator** `L u = -∑ aᵢⱼ ∂ᵢ∂ⱼ u + ∑ bᵢ ∂ᵢ u + c u` with a coefficient
matrix `a x` and transport `b x` on Euclidean space. -/
def nondivOp (a : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ)
    (b : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(∑ i, ∑ j, a x i j * partialD i (partialD j u) x) + ∑ i, b x i * partialD i u x + c x * u x

/-- The endomorphism of Euclidean space with the matrix `M`. -/
abbrev matrixCLM (M : Fin d → Fin d → ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (Matrix.of M)

/-- The coordinates of `matrixCLM M ξ`. -/
theorem matrixCLM_apply (M : Fin d → Fin d → ℝ) (ξ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    matrixCLM M ξ i = ∑ j, M i j * ξ j := rfl

/-- The quadratic form of `matrixCLM M` is the quadratic form of `M`. -/
theorem inner_matrixCLM (M : Fin d → Fin d → ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    ⟪matrixCLM M ξ, ξ⟫ = ∑ i, ∑ j, M i j * ξ i * ξ j := by
  simp only [PiLp.inner_apply, matrixCLM_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- A symmetric matrix gives a symmetric endomorphism. -/
theorem isSymmetric_matrixCLM {M : Fin d → Fin d → ℝ} (h : ∀ i j, M i j = M j i) :
    ((matrixCLM M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).IsSymmetric := fun ξ η => by
  simp only [ContinuousLinearMap.coe_coe, PiLp.inner_apply, matrixCLM_apply, RCLike.inner_apply,
    conj_trivial, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [h i j]
  ring

/-- The trace of `matrixCLM M` is the trace of `M`. -/
theorem trace_matrixCLM (M : Fin d → Fin d → ℝ) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (matrixCLM M : _ →ₗ[ℝ] _) = ∑ i, M i i := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin d) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [EuclideanSpace.inner_single_left, matrixCLM_apply, PiLp.single_apply]

/-- `matrixCLM M` maps the `i`-th basis vector to the `i`-th column. -/
theorem matrixCLM_single (M : Fin d → Fin d → ℝ) (i : Fin d) :
    matrixCLM M (EuclideanSpace.single i 1) = ∑ j, M j i • EuclideanSpace.single j 1 := by
  ext k
  simp [matrixCLM_apply, Finset.sum_apply, PiLp.single_apply, Pi.single_apply]

/-- `tr (matrixCLM M D²u(x)) = ∑ᵢⱼ Mᵢⱼ D²u(x)(eᵢ, eⱼ)`. -/
theorem traceHessian_matrixCLM (M : Fin d → Fin d → ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    traceHessian (matrixCLM M) u x
      = ∑ i, ∑ j, M i j * fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) := by
  rw [traceHessian_eq_sum (EuclideanSpace.basisFun (Fin d) ℝ), Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [EuclideanSpace.basisFun_apply, matrixCLM_single, map_sum, map_smul, sum_apply,
    smul_apply, smul_eq_mul]

/-- The second partial derivatives are the entries of the Hessian. -/
theorem partialD_partialD_eq {u : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ (fderiv ℝ u) x) (i j : Fin d) :
    partialD i (partialD j u) x
      = fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  have : partialD j u = fun y => fderiv ℝ u y (EuclideanSpace.single j 1) := rfl
  rw [partialD_apply, this, fderiv_clm_apply hu (differentiableAt_const _)]
  simp

/-- The first partials are the coordinates of the derivative. -/
theorem fderiv_toLp_eq_sum (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (v : Fin d → ℝ) : fderiv ℝ u x (WithLp.toLp 2 v) = ∑ i, v i * partialD i u x := by
  have : (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d)) = ∑ i, v i • EuclideanSpace.single i 1 := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  rw [this, map_sum]
  simp [partialD_apply]

/-- **The Euclidean operator is the coordinate-free one** for a function `C²` at the point. -/
theorem nondivOp_eq {a : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ}
    {b : EuclideanSpace ℝ (Fin d) → Fin d → ℝ} {c : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffAt ℝ 2 u x) :
    nondivOp a b c u x = nondivOperator (fun y => matrixCLM (a y))
      (fun y => WithLp.toLp 2 (b y)) c u x := by
  have hd2 : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by decide)).differentiableAt (by simp)
  simp only [nondivOp, nondivOperator, traceHessian_matrixCLM, fderiv_toLp_eq_sum,
    partialD_partialD_eq hd2]

/-- Pointwise form of `nondivOp_eq` on an open set where `u` is `C²`. -/
theorem nondivOp_eq_of_contDiffOn {a : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ}
    {b : EuclideanSpace ℝ (Fin d) → Fin d → ℝ} {c : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    nondivOp a b c u x = nondivOperator (fun y => matrixCLM (a y))
      (fun y => WithLp.toLp 2 (b y)) c u x :=
  nondivOp_eq (hu.contDiffAt (hU.mem_nhds hx))

/-- The Euclidean ellipticity hypotheses make the matrix an elliptic endomorphism field. -/
theorem isUniformlyElliptic_matrixCLM {U : Set (EuclideanSpace ℝ (Fin d))}
    {a : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ} {θ : ℝ} (hθ : 0 < θ)
    (hsymm : ∀ x ∈ U, ∀ i j, a x i j = a x j i)
    (hell : ∀ x ∈ U, ∀ ξ : Fin d → ℝ, θ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j) :
    IsUniformlyElliptic (fun x => matrixCLM (a x)) U θ :=
  ⟨hθ, fun x hx => isSymmetric_matrixCLM (hsymm x hx), fun x hx ξ => by
    rw [inner_matrixCLM, EuclideanSpace.norm_sq_eq]
    simpa using hell x hx (WithLp.ofLp ξ)⟩

/-- The coordinate bound `|bᵢ| ≤ B` gives `⟪b, e⟫ ≤ B` for the first basis vector `e`. -/
theorem exists_unit_inner_le (hd : 0 < d) {U : Set (EuclideanSpace ℝ (Fin d))}
    {b : EuclideanSpace ℝ (Fin d) → Fin d → ℝ} {B : ℝ} (hb : ∀ x ∈ U, ∀ i, |b x i| ≤ B) :
    ∃ e : EuclideanSpace ℝ (Fin d), ‖e‖ = 1 ∧
      ∀ x ∈ U, ⟪(WithLp.toLp 2 (b x) : EuclideanSpace ℝ (Fin d)), e⟫ ≤ B :=
  ⟨EuclideanSpace.single ⟨0, hd⟩ 1, by simp, fun x hx => by
    rw [EuclideanSpace.inner_single_right]
    simpa using (abs_le.mp (hb x hx ⟨0, hd⟩)).2⟩

/-- The Euclidean hypotheses on the coefficients give the coordinate-free ones: the matrix is
uniformly elliptic as an endomorphism field, and `⟪b, e⟫ ≤ B` for the first basis vector. -/
theorem euclid_data (hd : 0 < d) {U : Set (EuclideanSpace ℝ (Fin d))}
    {a : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ}
    {b : EuclideanSpace ℝ (Fin d) → Fin d → ℝ} {θ B : ℝ} (hθ : 0 < θ)
    (hsymm : ∀ x ∈ U, ∀ i j, a x i j = a x j i)
    (hell : ∀ x ∈ U, ∀ ξ : Fin d → ℝ, θ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hb : ∀ x ∈ U, ∀ i, |b x i| ≤ B) :
    IsUniformlyElliptic (fun x => matrixCLM (a x)) U θ ∧
      ∃ e : EuclideanSpace ℝ (Fin d), ‖e‖ = 1 ∧
        ∀ x ∈ U, ⟪(WithLp.toLp 2 (b x) : EuclideanSpace ℝ (Fin d)), e⟫ ≤ B :=
  ⟨isUniformlyElliptic_matrixCLM hθ hsymm hell, exists_unit_inner_le hd hb⟩

/-- The trace of the matrix endomorphism is at most `d` times a bound on the entries. -/
theorem trace_matrixCLM_le {M : Fin d → Fin d → ℝ} {A : ℝ} (hM : ∀ i j, |M i j| ≤ A) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (matrixCLM M : _ →ₗ[ℝ] _) ≤ d * A := by
  rw [trace_matrixCLM]
  calc ∑ i, M i i ≤ ∑ _i : Fin d, A := Finset.sum_le_sum fun i _ => (le_abs_self _).trans (hM i i)
    _ = d * A := by simp

/-- The Euclidean norm of a vector is at most `d` times a bound on its coordinates. -/
theorem norm_toLp_le {v : Fin d → ℝ} {B : ℝ} (hv : ∀ i, |v i| ≤ B) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖ ≤ d * B := by
  have : (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d)) = ∑ i, v i • EuclideanSpace.single i 1 := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  rw [this]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖v i • (EuclideanSpace.single i (1 : ℝ))‖ ≤ ∑ _i : Fin d, B :=
        Finset.sum_le_sum fun i _ => by simpa [norm_smul] using hv i
    _ = d * B := by simp

/-- **Weak maximum principle** (Evans §6.4.1 Theorem 1(i), Gilbarg and Trudinger Theorem 3.1). Let
`U` be a bounded open nonempty set, `L` a non-divergence-form
operator with symmetric uniformly elliptic coefficients, bounded transport coefficients and no
zeroth-order term, and `u` a function `C²` on `U` and continuous on its closure with `L u ≤ 0`
on `U`. Then the maximum of `u` over the closure is attained on the boundary. -/
theorem weak_maximum_principle (hd : 0 < d) {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty)
    {a : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ} {b : EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    {θ B : ℝ} (hθ : 0 < θ) (hsymm : ∀ x ∈ U, ∀ i j, a x i j = a x j i)
    (hell : ∀ x ∈ U, ∀ ξ : Fin d → ℝ, θ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hb : ∀ x ∈ U, ∀ i, |b x i| ≤ B)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffOn ℝ 2 u U)
    (huc : ContinuousOn u (closure U)) (hsub : ∀ x ∈ U, nondivOp a b (fun _ => 0) u x ≤ 0) :
    ∃ y ∈ frontier U, ∀ x ∈ closure U, u x ≤ u y := by
  obtain ⟨hA, e, he, hb'⟩ := euclid_data hd hθ hsymm hell hb
  exact nondivOperator.weak_maximum_principle hU hUb hUne hA he hb' hu huc fun x hx => by
    rw [← nondivOp_eq_of_contDiffOn hU hu hx]
    exact hsub x hx

/-- **Weak minimum principle for supersolutions** (Evans §6.4.1 Theorem 1(ii)). A
supersolution attains its minimum over the closure on the boundary. -/
theorem weak_minimum_principle (hd : 0 < d) {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty)
    {a : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ} {b : EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    {θ B : ℝ} (hθ : 0 < θ) (hsymm : ∀ x ∈ U, ∀ i j, a x i j = a x j i)
    (hell : ∀ x ∈ U, ∀ ξ : Fin d → ℝ, θ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hb : ∀ x ∈ U, ∀ i, |b x i| ≤ B)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffOn ℝ 2 u U)
    (huc : ContinuousOn u (closure U)) (hsup : ∀ x ∈ U, 0 ≤ nondivOp a b (fun _ => 0) u x) :
    ∃ y ∈ frontier U, ∀ x ∈ closure U, u y ≤ u x := by
  obtain ⟨hA, e, he, hb'⟩ := euclid_data hd hθ hsymm hell hb
  exact nondivOperator.weak_minimum_principle hU hUb hUne hA he hb' hu huc fun x hx => by
    rw [← nondivOp_eq_of_contDiffOn hU hu hx]
    exact hsup x hx

/-- **Weak maximum principle with nonnegative zeroth-order coefficient** (Evans §6.4.1
Theorem 2(i), Gilbarg and Trudinger Corollary 3.2). With `c ≥ 0`, a
subsolution is bounded on the closure by the maximum of its positive part over the boundary. -/
theorem weak_maximum_principle_of_nonneg (hd : 0 < d) {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty)
    {a : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ} {b : EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → ℝ}
    {θ B : ℝ} (hθ : 0 < θ) (hsymm : ∀ x ∈ U, ∀ i j, a x i j = a x j i)
    (hell : ∀ x ∈ U, ∀ ξ : Fin d → ℝ, θ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hb : ∀ x ∈ U, ∀ i, |b x i| ≤ B) (hc : ∀ x ∈ U, 0 ≤ c x)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffOn ℝ 2 u U)
    (huc : ContinuousOn u (closure U)) (hsub : ∀ x ∈ U, nondivOp a b c u x ≤ 0) :
    ∃ y ∈ frontier U, ∀ x ∈ closure U, u x ≤ max (u y) 0 := by
  obtain ⟨hA, e, he, hb'⟩ := euclid_data hd hθ hsymm hell hb
  exact nondivOperator.weak_maximum_principle_of_nonneg hU hUb hUne hA he hb' hc hu huc
    fun x hx => by
      rw [← nondivOp_eq_of_contDiffOn hU hu hx]
      exact hsub x hx

/-- **Weak minimum principle with nonnegative zeroth-order coefficient** (Evans §6.4.1
Theorem 2(ii)). With `c ≥ 0`, a supersolution is bounded below on the closure by the minimum
of its negative part over the boundary. -/
theorem weak_minimum_principle_of_nonneg (hd : 0 < d) {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty)
    {a : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ} {b : EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → ℝ}
    {θ B : ℝ} (hθ : 0 < θ) (hsymm : ∀ x ∈ U, ∀ i j, a x i j = a x j i)
    (hell : ∀ x ∈ U, ∀ ξ : Fin d → ℝ, θ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hb : ∀ x ∈ U, ∀ i, |b x i| ≤ B) (hc : ∀ x ∈ U, 0 ≤ c x)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffOn ℝ 2 u U)
    (huc : ContinuousOn u (closure U)) (hsup : ∀ x ∈ U, 0 ≤ nondivOp a b c u x) :
    ∃ y ∈ frontier U, ∀ x ∈ closure U, min (u y) 0 ≤ u x := by
  obtain ⟨hA, e, he, hb'⟩ := euclid_data hd hθ hsymm hell hb
  exact nondivOperator.weak_minimum_principle_of_nonneg hU hUb hUne hA he hb' hc hu huc
    fun x hx => by
      rw [← nondivOp_eq_of_contDiffOn hU hu hx]
      exact hsup x hx

/-- **Strict maximum principle** (first step of the proof of Gilbarg and Trudinger Theorem 3.1). A
strict subsolution, meaning
`L u < 0` at a point, has no local maximum at that point whenever `c u ≥ 0` there: in
particular when `c = 0`, when `c ≥ 0` and the maximum is nonnegative, and when the maximum is
zero. -/
theorem not_isLocalMax_of_nondivOp_neg {a : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ}
    {b : EuclideanSpace ℝ (Fin d) → Fin d → ℝ} {c : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hsymm : ∀ i j, a x₀ i j = a x₀ j i)
    (hpsd : ∀ ξ : Fin d → ℝ, 0 ≤ ∑ i, ∑ j, a x₀ i j * ξ i * ξ j)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffAt ℝ 2 u x₀) (hcu : 0 ≤ c x₀ * u x₀)
    (hstrict : nondivOp a b c u x₀ < 0) : ¬ IsLocalMax u x₀ :=
  nondivOperator.not_isLocalMax_of_neg (A := fun y => matrixCLM (a y))
    (b := fun y => WithLp.toLp 2 (b y)) (c := c) (isSymmetric_matrixCLM hsymm)
    (fun ξ => by simpa [inner_matrixCLM] using hpsd (WithLp.ofLp ξ)) hu hcu
    (by rwa [nondivOp_eq hu] at hstrict)

/-- **Comparison principle** (Gilbarg and Trudinger Theorem 3.3). With
`c ≥ 0`, if `L u ≤ L v` on the set and `u ≤ v` on the boundary, then `u ≤ v` on the closure. -/
theorem comparison_principle (hd : 0 < d) {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty)
    {a : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ} {b : EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → ℝ}
    {θ B : ℝ} (hθ : 0 < θ) (hsymm : ∀ x ∈ U, ∀ i j, a x i j = a x j i)
    (hell : ∀ x ∈ U, ∀ ξ : Fin d → ℝ, θ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hb : ∀ x ∈ U, ∀ i, |b x i| ≤ B) (hc : ∀ x ∈ U, 0 ≤ c x)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U)
    (huc : ContinuousOn u (closure U)) (hvc : ContinuousOn v (closure U))
    (hL : ∀ x ∈ U, nondivOp a b c u x ≤ nondivOp a b c v x)
    (hbd : ∀ x ∈ frontier U, u x ≤ v x) : ∀ x ∈ closure U, u x ≤ v x := by
  obtain ⟨hA, e, he, hb'⟩ := euclid_data hd hθ hsymm hell hb
  exact nondivOperator.comparison_principle hU hUb hUne hA he hb' hc hu hv huc hvc
    (fun x hx => by
      rw [← nondivOp_eq_of_contDiffOn hU hu hx, ← nondivOp_eq_of_contDiffOn hU hv hx]
      exact hL x hx) hbd

/-- **Bound by the boundary values** (Gilbarg and Trudinger Corollary 3.2, second clause). With
`c ≥ 0`, a solution of `L u = 0` on a bounded open set is bounded in absolute value on the
closure by the maximum of `|u|` over the boundary. -/
theorem abs_le_of_nondivOp_eq_zero (hd : 0 < d) {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty)
    {a : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ} {b : EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → ℝ}
    {θ B : ℝ} (hθ : 0 < θ) (hsymm : ∀ x ∈ U, ∀ i j, a x i j = a x j i)
    (hell : ∀ x ∈ U, ∀ ξ : Fin d → ℝ, θ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hb : ∀ x ∈ U, ∀ i, |b x i| ≤ B) (hc : ∀ x ∈ U, 0 ≤ c x)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffOn ℝ 2 u U)
    (huc : ContinuousOn u (closure U)) (hsol : ∀ x ∈ U, nondivOp a b c u x = 0) :
    ∃ y ∈ frontier U, ∀ x ∈ closure U, |u x| ≤ |u y| := by
  obtain ⟨hA, e, he, hb'⟩ := euclid_data hd hθ hsymm hell hb
  exact nondivOperator.abs_le_of_eq_zero hU hUb hUne hA he hb' hc hu huc fun x hx => by
    rw [← nondivOp_eq_of_contDiffOn hU hu hx]
    exact hsol x hx

/-- **Uniqueness for the Dirichlet problem** (Gilbarg and Trudinger Theorem 3.3). With `c ≥ 0`, two
functions with the same image under `L` on the set and the same boundary values agree on the
closure. -/
theorem dirichlet_unique (hd : 0 < d) {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty)
    {a : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ} {b : EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → ℝ}
    {θ B : ℝ} (hθ : 0 < θ) (hsymm : ∀ x ∈ U, ∀ i j, a x i j = a x j i)
    (hell : ∀ x ∈ U, ∀ ξ : Fin d → ℝ, θ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hb : ∀ x ∈ U, ∀ i, |b x i| ≤ B) (hc : ∀ x ∈ U, 0 ≤ c x)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U)
    (huc : ContinuousOn u (closure U)) (hvc : ContinuousOn v (closure U))
    (hL : ∀ x ∈ U, nondivOp a b c u x = nondivOp a b c v x)
    (hbd : ∀ x ∈ frontier U, u x = v x) : ∀ x ∈ closure U, u x = v x := by
  obtain ⟨hA, e, he, hb'⟩ := euclid_data hd hθ hsymm hell hb
  exact nondivOperator.dirichlet_unique hU hUb hUne hA he hb' hc hu hv huc hvc
    (fun x hx => by
      rw [← nondivOp_eq_of_contDiffOn hU hu hx, ← nondivOp_eq_of_contDiffOn hU hv hx]
      exact hL x hx) hbd

end EllipticPdes.Classical
end
end

open MeasureTheory Filter Topology

namespace PINNConvergence

theorem _root_.solution {d : ℕ} (hd : 2 ≤ d) (U : Set (Rd d))
    (μr μb : Measure (Rd d)) (cr Cr cb Cb : ℝ)
    (hA1 : DataDistAssumption U (frontier U) μr μb cr Cr cb Cb)
    (α : ℝ) (a : Fin d → Fin d → Rd d → ℝ) (b c : Fin d → Rd d → ℝ) (e f g : Rd d → ℝ)
    (lam0 Lam v : ℝ) (hA3 : EllipticAssumption α U a b c e f g lam0 Lam v)
    (hct : ∀ x ∈ U, ctilde b e x ≤ 0)
    (lr lb : ℝ) (hl : 0 < lr ∧ 0 < lb) (mb : ℕ → ℕ) (hmb : ∀ m, 1 ≤ mb m)
    (hrate : ∃ K : ℝ, ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ K * (mb m : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1)))
    (lrR lbR : ℕ → ℝ) (hR : RegWeightCondition d α lr lb cr Cr cb Cb mb lrR lbR)
    {Smp : Type*} [MeasurableSpace Smp] (P : Measure Smp) [IsProbabilityMeasure P]
    (XR : ∀ m : ℕ, Smp → Fin m → Rd d) (XB : ∀ m : ℕ, Smp → Fin (mb m) → Rd d)
    (hX : IsIIDSampling P μr μb mb XR XB)
    (σ : ℝ → ℝ) (hσ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) σ) (k : ℕ)
    (hσb : ∀ s ≤ k, (∃ M : ℝ, ∀ t, |iteratedDeriv s σ t| ≤ M) ∧
      ∃ K : NNReal, LipschitzWith K (iteratedDeriv s σ))
    (L : ℕ) (n : ℕ → ℕ) (hn : IsArch L n)
    (hA2 : NetClassAssumption σ 2 α U (frontier U) (ellipticOp a b c e) id f g lr lb mb XR XB
      (fun _ _ => nnClass σ d L n))
    (h : ℕ → Smp → Rd d → ℝ)
    (hmin : ∀ m : ℕ, 1 ≤ m → ∀ ω, h m ω ∈ nnClass σ d L n ∧ ∀ h' ∈ nnClass σ d L n,
      holderRegLoss α U (frontier U) (ellipticOp a b c e) id f g lr lb (lrR m) (lbR m)
          (XR m ω) (XB m ω) (h m ω) ≤
        holderRegLoss α U (frontier U) (ellipticOp a b c e) id f g lr lb (lrR m) (lbR m)
          (XR m ω) (XB m ω) h')
    (hbdd : ∀ ω, ∃ (M : ℝ) (W : ℕ → ∀ l, Matrix (Fin (n l)) (Fin (inWidth d n l)) ℝ)
      (bb : ℕ → ∀ l, Fin (n l) → ℝ), ∀ m : ℕ, 1 ≤ m →
        h m ω = nnEval σ d L n (W m) (bb m) ∧ ParamsBounded L (W m) (bb m) M) :
    ∀ u, IsClassicalSol U a b c e f g u →
      (∃ W bb, Set.EqOn (nnEval σ d L n W bb) u (closure U)) →
      ∀ᵐ ω ∂P, TendstoCk k U (fun m => h m ω) u := by
  classical
  intro u hu
  rintro ⟨Wu,bu,hrep⟩
  have hU := hA1.1.1
  have pd_prod (i : Fin d) (p q : Rd d → ℝ) (x : Rd d)
      (hp : DifferentiableAt ℝ p x) (hq : DifferentiableAt ℝ q x) :
      pd i (fun y => p y*q y) x = p x * pd i q x + q x * pd i p x := by
    simp [pd, fderiv_fun_mul hp hq]
  have pd_sum {n : ℕ} (i : Fin d) (p : Fin n → Rd d → ℝ) (x : Rd d)
      (hp : ∀ j, DifferentiableAt ℝ (p j) x) :
      pd i (fun y => ∑ j, p j y) x = ∑ j, pd i (p j) x := by
    simp [pd,fderiv_fun_sum (fun j _ => hp j)]
  have flux (i : Fin d) (a : Fin d → Rd d → ℝ) (b u : Rd d → ℝ) (x : Rd d)
      (ha : ∀ j, DifferentiableAt ℝ (a j) x) (hb : DifferentiableAt ℝ b x)
      (hu : DifferentiableAt ℝ u x) (hh : ∀ j, DifferentiableAt ℝ (pd j u) x) :
      pd i (fun y => ∑ j, a j y * pd j u y + b y * u y) x =
        (∑ j, (a j x * pd i (pd j u) x + pd j u x * pd i (a j) x)) +
        (b x * pd i u x + u x * pd i b x) := by
    as_aux_lemma =>
      have h j := (ha j).mul (hh j)
      have sumdiff := DifferentiableAt.fun_sum (u := Finset.univ) (fun j _ => h j)
      change fderiv ℝ _ x _ = _
      erw [fderiv_fun_add sumdiff (hb.mul hu),ContinuousLinearMap.add_apply]
      change pd i (fun y => ∑ j, a j y * pd j u y) x + pd i (fun y => b y*u y) x = _
      erw [pd_sum _ (fun j y => a j y * pd j u y) _ h,pd_prod _ _ _ _ hb hu]
      simp_rw [pd_prod _ _ _ _ (ha _) (hh _)]
  have expansion (a : Fin d → Fin d → Rd d → ℝ) (b c : Fin d → Rd d → ℝ)
      (e u : Rd d → ℝ) (x : Rd d) (hx : x ∈ U)
      (hs : ∀ y ∈ U, ∀ i j, a i j y = a j i y)
      (ha : ∀ i j, DifferentiableAt ℝ (a i j) x)
      (hb : ∀ i, DifferentiableAt ℝ (b i) x) (hu : DifferentiableAt ℝ u x)
      (hh : ∀ j, DifferentiableAt ℝ (pd j u) x) :
      ellipticOp a b c e u x =
        (∑ i, ∑ j, a i j x * pd i (pd j u) x) +
        (∑ i, btilde a b c i x * pd i u x) + ctilde b e x * u x := by
    as_aux_lemma =>
      have symm i j : pd i (a i j) x = pd i (a j i) x := by
        have eqn : a i j =ᶠ[𝓝 x] a j i :=
          Filter.mem_of_superset (hU.2.1.mem_nhds hx) (fun y hy => hs y hy i j)
        exact congrArg (fun L : Rd d →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) eqn.fderiv_eq
      have swap : (∑ i, ∑ j, pd j u x * pd i (a i j) x) =
          ∑ j, (∑ i, pd i (a j i) x) * pd j u x := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        rw [symm i j, mul_comm]
      unfold ellipticOp btilde ctilde
      simp_rw [flux _ _ _ _ _ (ha _) (hb _) hu hh]
      simp only [Finset.sum_add_distrib, add_mul]
      rw [swap, Finset.sum_mul (s := Finset.univ) (f := fun i => pd i (b i) x)]
      simp_rw [mul_comm (u x)]
      ring
  have normalForm (α : ℝ) (a : Fin d → Fin d → Rd d → ℝ) (b c : Fin d → Rd d → ℝ)
      (e f g u : Rd d → ℝ) (Lam : ℝ) (H : EllipticAssumption α U a b c e f g lam0 Lam v)
      (hu : ContDiffOn ℝ 2 u U) (x : Rd d) (hx : x ∈ U) :
      ellipticOp a b c e u x =
        (∑ i, ∑ j, a i j x * pd i (pd j u) x) +
        (∑ i, btilde a b c i x * pd i u x) + ctilde b e x * u x := by
    as_aux_lemma =>
      obtain ⟨_, _, _, _, hs, _, _, ha, hb, _⟩ := H
      have nh := hU.2.1.mem_nhds hx
      have hu' := hu.contDiffAt nh
      apply expansion a b c e u x hx hs
      · exact fun i j => (((ha i j).1).contDiffAt nh).differentiableAt (by norm_num)
      · exact fun i => (((hb i).1).contDiffAt nh).differentiableAt (by norm_num)
      · exact hu'.differentiableAt (by norm_num)
      · intro j
        have hd' : ContDiffAt ℝ 1 (fderiv ℝ u) x := hu'.fderiv_right (by norm_num)
        exact (hd'.clm_apply (g := fun _ => EuclideanSpace.single j 1) contDiffAt_const).differentiableAt (by norm_num)
  have normBound (j : ℕ) (v₀ : Rd d → ℝ) (x : Rd d) (hx : x ∈ U)
      (hv₀ : supNorm U (iteratedFDerivWithin ℝ j v₀ U) < ⊤) :
      ‖iteratedFDerivWithin ℝ j v₀ U x‖ ≤ (supNorm U (iteratedFDerivWithin ℝ j v₀ U)).toReal := by
    have ht : ‖iteratedFDerivWithin ℝ j v₀ U x‖ₑ ≤ supNorm U (iteratedFDerivWithin ℝ j v₀ U) :=
      le_iSup_of_le x (le_iSup_of_le hx le_rfl)
    simpa using ENNReal.toReal_mono hv₀.ne ht
  obtain ⟨_,_,hθ,hell,hsym,hc₀,_,ha₀,hb₀,_⟩ := id hA3
  let N (j : ℕ) (w : Rd d → ℝ) := (supNorm U (iteratedFDerivWithin ℝ j w U)).toReal
  let D (i : Fin d) := (∑ j, N 1 (a i j)) + N 0 (b i) + N 0 (c i)
  have drift (x : Rd d) (hx : x ∈ U) (i : Fin d) : |-(btilde a b c i x)| ≤ ∑ i, D i := by
    as_aux_lemma =>
      have bnd j : |pd j (a i j) x| ≤ N 1 (a i j) := by
        have ht := normBound 1 (a i j) x hx ((ha₀ i j).2.1 1 le_rfl)
        rw [iteratedFDerivWithin_of_isOpen _ hU.2.1 hx,norm_iteratedFDeriv_one] at ht
        have hn := (fderiv ℝ (a i j) x).le_opNorm (EuclideanSpace.single j (1 : ℝ))
        simp only [EuclideanSpace.norm_single,norm_one,mul_one] at hn
        exact hn.trans ht
      have hb' := normBound 0 (b i) x hx ((hb₀ i).2.1 0 (by decide))
      have hc' := normBound 0 (c i) x hx ((hc₀ i).2.1 0 le_rfl)
      rw [norm_iteratedFDerivWithin_zero,Real.norm_eq_abs] at hb' hc'
      rw [abs_neg]
      have hnD (j : Fin d) : 0 ≤ D j := add_nonneg (add_nonneg
        (Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
      refine le_trans ?_ (Finset.single_le_sum (f := D) (fun j _ => hnD j) (Finset.mem_univ i))
      unfold btilde D
      exact (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add
        ((Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => bnd j)) hb')) hc')
  have unique (w : Rd d → ℝ) (hw : IsClassicalSol U a b c e f g w) : Set.EqOn w u (closure U) := by
    as_aux_lemma =>
      let A' := fun x i j => a i j x
      let B' := fun x i => -(btilde a b c i x)
      let C' := fun x => -(ctilde b e x)
      have eqn (s : Rd d → ℝ) (hs : IsClassicalSol U a b c e f g s) (x) (hx : x ∈ U) :
          EllipticPdes.Classical.nondivOp A' B' C' s x = -f x := by
        rw [← hs.2.2.1 x hx, normalForm α a b c e f g s Lam hA3 hs.1 x hx]
        change -(∑ i, ∑ j, a i j x * pd i (pd j s) x) + (∑ i, -btilde a b c i x * pd i s x) +
          -ctilde b e x*s x = _
        simp only [neg_mul,Finset.sum_neg_distrib]
        ring
      have mono (s t : Rd d → ℝ) (hs : IsClassicalSol U a b c e f g s) (ht : IsClassicalSol U a b c e f g t) :=
        EllipticPdes.Classical.comparison_principle (by omega : 0 < d) hU.2.1 hU.1 hU.2.2.nonempty
          (a := A') (b := B') (c := C') hθ hsym hell drift (fun x hx => neg_nonneg.mpr (hct x hx))
          hs.1 ht.1 hs.2.1 ht.2.1 (fun x hx => le_of_eq ((eqn s hs x hx).trans (eqn t ht x hx).symm))
          (fun x hx => le_of_eq ((hs.2.2.2 x hx).trans (ht.2.2.2 x hx).symm))
      exact fun x hx => le_antisymm (mono w u hw hu x hx) (mono u w hu hw x hx)
  clear drift normBound D N hθ hell hsym pd_prod pd_sum flux expansion
  have h_cube_dist (ε : ℝ) (hε_pos : 0<ε) : ∀ (z₀ x y : Rd d), x ∈ cube z₀ ε → y ∈ cube z₀ ε →
      dist x y ≤ Real.sqrt d * ε := by
    intro z₀ x y hx hy
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    have h_coord : ∀ i : Fin d, ‖(x - y) i‖ ^ 2 ≤ ε ^ 2 := by
      intro i
      rw [PiLp.sub_apply, Real.norm_eq_abs]
      have hxi : |x i - z₀ i| ≤ ε / 2 := hx i
      have hyi : |y i - z₀ i| ≤ ε / 2 := hy i
      have h_abs : |x i - y i| ≤ ε := by
        calc |x i - y i| = |(x i - z₀ i) - (y i - z₀ i)| := by rw [sub_sub_sub_cancel_right]
          _ ≤ |x i - z₀ i| + |y i - z₀ i| := abs_sub _ _
          _ ≤ ε / 2 + ε / 2 := add_le_add hxi hyi
          _ = ε := add_halves ε
      exact pow_le_pow_left₀ (abs_nonneg _) h_abs 2
    calc Real.sqrt (∑ i : Fin d, ‖(x - y) i‖ ^ 2)
      _ ≤ Real.sqrt (∑ _i : Fin d, ε ^ 2) :=
          Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => h_coord i)
      _ = Real.sqrt ((d : ℝ) * ε ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = Real.sqrt d * Real.sqrt (ε ^ 2) := Real.sqrt_mul (Nat.cast_nonneg d) (ε ^ 2)
      _ = Real.sqrt d * ε := by rw [Real.sqrt_sq hε_pos.le]
  have identify {Q : Type} [PseudoMetricSpace Q] {q : Q} {p : ℕ → Q}
      (hp : Tendsto p atTop (𝓝 q)) {S : Set (Rd d)} {μ : Measure (Rd d)}
      {c₀ : ℝ} {t : ℕ} (ht : t ≠ 0) (hc : 0 < c₀) (part : HasCubePartitions S μ c₀ t)
      (F : Q → Rd d → ℝ) (hF : ContinuousOn (Function.uncurry F) (Set.univ ×ˢ S))
      (small : Tendsto (fun m => ∫⁻ y, ENNReal.ofReal ((F (p m) y)^2) ∂μ) atTop (𝓝 0)) :
      ∀ x ∈ S, F q x = 0 := by
    as_aux_lemma =>
      intro x hx
      by_contra bad
      let e := |F q x|/2
      have he : 0 < e := half_pos (abs_pos.mpr bad)
      obtain ⟨δ,hδ,hnear⟩ := Metric.continuousWithinAt_iff.mp (hF (q,x) ⟨Set.mem_univ _,hx⟩) e he
      have ep : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
      have h1 : ContinuousAt (fun r : ℝ => c₀*r^t) 0 := by fun_prop
      have h2 : ContinuousAt (fun r : ℝ => Real.sqrt d*r) 0 := by fun_prop
      obtain ⟨r,hr,hcr,hdr⟩ := (ep.and (((h1.eventually (gt_mem_nhds (by simp [ht] : c₀*0^t < 1))).filter_mono nhdsWithin_le_nhds).and
        ((h2.eventually (gt_mem_nhds (by simpa using hδ : Real.sqrt d*0 < δ))).filter_mono nhdsWithin_le_nhds))).exists
      obtain ⟨K,A,z,hm,_,hunion,hcell⟩ := part r hr hcr.le
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hunion ▸ hx)
      have sub : A i ⊆ S := hunion ▸ Set.subset_iUnion A i
      have pos : 0 < ENNReal.ofReal (e^2)*ENNReal.ofReal (c₀*r^t) := ENNReal.mul_pos_iff.mpr ⟨ENNReal.ofReal_pos.mpr (sq_pos_of_pos he), ENNReal.ofReal_pos.mpr (mul_pos hc (pow_pos hr t))⟩
      obtain ⟨m,hp',hs'⟩ := ((Metric.tendsto_nhds.mp hp δ hδ).and (small.eventually (gt_mem_nhds pos))).exists
      have point (y : Rd d) : (A i).indicator (fun _ => ENNReal.ofReal (e^2)) y ≤
          ENNReal.ofReal ((F (p m) y)^2) := by
        by_cases hy : y ∈ A i
        · have dy := h_cube_dist r hr (z i) y x ((hcell i).2.1 hy) ((hcell i).2.1 hi)
          have hh := hnear (x := (p m,y)) ⟨Set.mem_univ _,sub hy⟩ (show dist (p m,y) (q,x) < δ from max_lt hp' (dy.trans_lt hdr))
          change dist (F (p m) y) (F q x) < e at hh
          rw [Real.dist_eq, abs_sub_comm] at hh
          have tri := abs_sub_le (F q x) (F (p m) y) 0
          simp only [sub_zero] at tri
          have eb : e ≤ |F (p m) y| := by dsimp only [e] at hh ⊢; linarith only [hh,tri]
          simpa [hy] using ENNReal.ofReal_le_ofReal ((sq_le_sq₀ he.le (abs_nonneg _)).2 eb)
        · simp [hy]
      have integ := lintegral_mono (μ := μ) point
      rw [lintegral_indicator (hm i),lintegral_const,Measure.restrict_apply_univ] at integ
      exact (not_le_of_gt hs') ((mul_le_mul_right (hcell i).2.2 _).trans integ)
  have all_params (ω : Smp) :
      ∃ (M : ℝ) (W : ℕ → ∀ l, Matrix (Fin (n l)) (Fin (inWidth d n l)) ℝ)
        (bb : ℕ → ∀ l, Fin (n l) → ℝ),
        (∀ m, ParamsBounded L (W m) (bb m) M) ∧
        ∀ᶠ m in atTop, h m ω = nnEval σ d L n (W m) (bb m) := by
    obtain ⟨M,W,bb,hm⟩ := hbdd ω
    refine ⟨M,fun m => W (max 1 m),fun m => bb (max 1 m),fun m => (hm _ (le_max_left _ _)).2,?_⟩
    filter_upwards [eventually_ge_atTop 1] with m hm'
    simpa [max_eq_right hm'] using (hm m hm').1
  suffices hLoss : ∀ᵐ ω ∂P, Tendsto (fun m => pinnLossExp (ellipticOp a b c e) id f g lr lb μr μb (h m ω)) atTop (𝓝 0) by
    filter_upwards [hLoss] with ω hloss
    obtain ⟨M,W,bb,hm,heq⟩ := all_params ω
    let k' := k+2
    clear hbdd hmin hR hX hrate hmb hσb hrep Wu bu
    have hσ : ContDiff ℝ k' σ := hσ.of_le (WithTop.coe_le_coe.mpr le_top)
    have joint_jets {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
        (F : P → Rd d → ℝ) (j m : ℕ)
        (hF : ContDiff ℝ (m+j : ℕ) (Function.uncurry F)) :
        ContDiff ℝ m (fun z : P × Rd d => iteratedFDeriv ℝ j (F z.1) z.2) := by
      as_aux_lemma =>
        induction j generalizing m with
        | zero =>
          simp only [Nat.add_zero] at hF
          exact (continuousMultilinearCurryFin0 ℝ (Rd d) ℝ).symm.contDiff.comp hF
        | succ j ih =>
          have hprev := ih (m+1) (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hF)
          have hunc : ContDiff ℝ (m+1 : ℕ) (Function.uncurry
              (fun (z : P × Rd d) (x : Rd d) => iteratedFDeriv ℝ j (F z.1) x)) :=
            hprev.comp (contDiff_fst.fst.prodMk contDiff_snd)
          exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => Rd d) ℝ).symm.contDiff.comp
            (hunc.fderiv (n := (m:WithTop ℕ∞)) contDiff_snd (by simp))
    let P := ((l : Fin L) → Fin (n l) → Fin (inWidth d n l) → ℝ) × ((l : Fin L) → Fin (n l) → ℝ)
    let p (a : ℕ) : P := ⟨fun l => W a l,fun l => bb a l⟩
    let W' (q : P) (l : ℕ) : Matrix (Fin (n l)) (Fin (inWidth d n l)) ℝ :=
      if hl : l < L then q.1 ⟨l,hl⟩ else 0
    let b' (q : P) (l : ℕ) : Fin (n l) → ℝ := if hl : l < L then q.2 ⟨l,hl⟩ else 0
    let F (q : P) := nnEval σ d L n (W' q) (b' q)
    have last : L-1 < L := by have := hn.1; omega
    have same (a : ℕ) : F (p a) = nnEval σ d L n (W a) (bb a) := by
      funext x
      have aux (l : ℕ) (hl : l < L) : layerOut σ d n (W' (p a)) (b' (p a)) (WithLp.ofLp x) l =
          layerOut σ d n (W a) (bb a) (WithLp.ofLp x) l := by
        induction l with
        | zero => simp [layerOut,W',b',hl,p]
        | succ l ih => simp only [layerOut,ih (by omega)]
                       simp [W',b',hl,p]
      exact Finset.sum_congr rfl fun i _ => congrFun (aux _ last) i
    have smooth : ContDiff ℝ k' (Function.uncurry F) := by
      have wcoord (l : ℕ) (hl : l < L) (i : Fin (n l)) (a : Fin (inWidth d n l)) :
          ContDiff ℝ k' (fun z : P × Rd d => W' z.1 l i a) := by
        have eq (q : P) : W' q l = q.1 ⟨l,hl⟩ := dif_pos hl
        simp only [eq]
        dsimp only [P]
        exact (contDiff_apply_apply ℝ ℝ i a).comp (((ContinuousLinearMap.proj (R := ℝ) (φ := fun l : Fin L => Fin (n l) → Fin (inWidth d n l) → ℝ) ⟨l,hl⟩).contDiff).comp (contDiff_fst.comp contDiff_fst))
      have bcoord (l : ℕ) (hl : l < L) (i : Fin (n l)) :
          ContDiff ℝ k' (fun z : P × Rd d => b' z.1 l i) := by
        have eq (q : P) : b' q l = q.2 ⟨l,hl⟩ := dif_pos hl
        simp only [eq]
        dsimp only [P]
        exact (contDiff_apply ℝ ℝ i).comp (((ContinuousLinearMap.proj (R := ℝ) (φ := fun l : Fin L => Fin (n l) → ℝ) ⟨l,hl⟩).contDiff).comp (contDiff_snd.comp contDiff_fst))
      have aux (l : ℕ) (hl : l<L) (i : Fin (n l)) : ContDiff ℝ k' (fun z : P × Rd d =>
          layerOut σ d n (W' z.1) (b' z.1) (WithLp.ofLp z.2) l i) := by
        induction l with
        | zero =>
          simp only [layerOut,Pi.add_apply,Matrix.mulVec,dotProduct]
          exact (ContDiff.sum (s := Finset.univ) (fun a _ => (wcoord _ hl i a).mul ((@EuclideanSpace.proj (Fin d) ℝ _ a).contDiff.comp contDiff_snd))).add (bcoord _ hl i)
        | succ l ih =>
          simp only [layerOut,Pi.add_apply,Matrix.mulVec,dotProduct]
          apply ContDiff.add
          · apply ContDiff.sum
            intro a _
            apply ContDiff.mul
            · exact wcoord _ hl i a
            · exact hσ.comp (ih (by omega) a)
          · exact bcoord _ hl i
      exact ContDiff.sum (s := Finset.univ) fun i _ => aux _ last i
    have bounded (a : ℕ) : p a ∈ Metric.closedBall (0:P) (max M 0) := by
      rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
      have pos := le_max_right M 0
      constructor
      · apply (pi_norm_le_iff_of_nonneg pos).2
        intro l
        apply (pi_norm_le_iff_of_nonneg pos).2
        intro i
        apply (pi_norm_le_iff_of_nonneg pos).2
        intro t
        exact ((hm a l l.isLt).1 i t).trans (le_max_left _ _)
      · apply (pi_norm_le_iff_of_nonneg pos).2
        intro l
        apply (pi_norm_le_iff_of_nonneg pos).2
        intro i
        exact ((hm a l l.isLt).2 i).trans (le_max_left _ _)
    have partialSmooth (s : ℕ) (G : P → Rd d → ℝ) (hG : ContDiff ℝ (s+1 : ℕ) (Function.uncurry G))
        (i : Fin d) : ContDiff ℝ s (fun z : P × Rd d => pd i (G z.1) z.2) := by
      have hunc : ContDiff ℝ (s+1 : ℕ) (Function.uncurry (fun (z : P × Rd d) (x : Rd d) => G z.1 x)) :=
        hG.comp (contDiff_fst.fst.prodMk contDiff_snd)
      exact (hunc.fderiv (n := (s:WithTop ℕ∞)) contDiff_snd (by simp)).clm_apply contDiff_const
    have d1 (j : Fin d) := partialSmooth 1 F (smooth.of_le (by exact_mod_cast (show 1+1 ≤ k' by dsimp [k']; omega))) j
    have d2 (i j : Fin d) := partialSmooth 0 (fun q => pd j (F q)) (d1 j) i
    have fs (q : P) : ContDiff ℝ 2 (F q) :=
      (smooth.of_le (by exact_mod_cast (show 2 ≤ k' by dsimp [k']; omega))).comp (contDiff_const.prodMk contDiff_id)
    have residualContinuous : ContinuousOn (Function.uncurry (fun q x => ellipticOp a b c e (F q) x - f x)) (Set.univ ×ˢ U) := by
      as_aux_lemma =>
        have coeff (w : Rd d → ℝ) (hw : IsHolderCk 1 α U w) (j : Fin d) : ContinuousOn (pd j w) U := by
          intro x hx
          have hw' := (hw.1.contDiffAt (hU.2.1.mem_nhds hx)).fderiv_right (m := 0) (by norm_num)
          exact (hw'.continuousAt.clm_apply continuousAt_const).continuousWithinAt
        have pull {w : Rd d → ℝ} (hw : ContinuousOn w U) : ContinuousOn (fun z : P × Rd d => w z.2) (Set.univ ×ˢ U) :=
          hw.comp continuous_snd.continuousOn (fun z hz => hz.2)
        have driftc i : ContinuousOn (btilde a b c i) U :=
          ((continuousOn_finsetSum _ (fun j _ => coeff _ (ha₀ i j) j)).add (hb₀ i).1.continuousOn).add (hc₀ i).1.continuousOn
        have cz : ContinuousOn (ctilde b e) U :=
          (continuousOn_finsetSum _ (fun i _ => coeff _ (hb₀ i) i)).add hA3.2.2.2.2.2.2.1.1.continuousOn
        refine ContinuousOn.congr (f := fun z : P × Rd d =>
          (∑ i, ∑ j, a i j z.2 * pd i (pd j (F z.1)) z.2) +
          (∑ i, btilde a b c i z.2 * pd i (F z.1) z.2) +
          ctilde b e z.2 * F z.1 z.2 - f z.2) ?_ (fun z hz => congrArg (fun y => y - f z.2)
          (normalForm α a b c e f g (F z.1) Lam hA3 (fs _).contDiffOn z.2 hz.2))
        exact (((continuousOn_finsetSum _ (fun i _ => continuousOn_finsetSum _ (fun j _ =>
          (pull (ha₀ i j).1.continuousOn).mul (d2 i j).continuous.continuousOn))).add
          (continuousOn_finsetSum _ (fun i _ => (pull (driftc i)).mul (d1 i).continuous.continuousOn))).add
          ((pull cz).mul smooth.continuous.continuousOn)).sub (pull hA2.2.2.1.1.continuousOn)
    let I := fun m => ∫⁻ x, ENNReal.ofReal (((ellipticOp a b c e (F (p m))) x-f x)^2) ∂μr
    let J := fun m => ∫⁻ x, ENNReal.ofReal ((F (p m) x-g x)^2) ∂μb
    have small : Tendsto (fun m => ENNReal.ofReal lr*I m + ENNReal.ofReal lb*J m) atTop (𝓝 0) :=
      hloss.congr' (heq.mono fun m hh => by rw [hh,← same] <;> rfl)
    have unweight (v : ℝ) (hv : 0<v) (T : ℕ → ENNReal) (ht : ∀ m, ENNReal.ofReal v*T m ≤ ENNReal.ofReal lr*I m + ENNReal.ofReal lb*J m) :
        Tendsto T atTop (𝓝 0) := by
      have hs := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds small
        (Eventually.of_forall fun m => (zero_le : 0 ≤ ENNReal.ofReal v*T m)) (Eventually.of_forall ht)
      have hev := ENNReal.ofReal_ne_zero_iff.mpr hv
      simpa only [←mul_assoc,ENNReal.inv_mul_cancel hev ENNReal.ofReal_ne_top,one_mul,mul_zero] using
        ENNReal.Tendsto.const_mul (a := (ENNReal.ofReal v)⁻¹) hs (Or.inr (ENNReal.inv_ne_top.mpr hev))
    have Ismall := unweight lr hl.1 I (fun m => le_self_add)
    have Jsmall := unweight lb hl.2 J (fun m => le_add_self)
    suffices conv : TendstoCk k U (fun m => nnEval σ d L n (W m) (bb m)) u by
      intro j hj
      apply (conv j hj).congr
      filter_upwards [heq] with m eq x hx
      rw [eq]
    intro j hj
    have sj : ContDiff ℝ (0+j : ℕ) (Function.uncurry F) := smooth.of_le (by exact_mod_cast (by omega : 0+j ≤ k'))
    have jet := (joint_jets F j 0 sj).continuous
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    by_contra! hbad
    obtain ⟨φ,hφ,hφbad⟩ := extraction_of_frequently_atTop hbad
    choose x hx he using hφbad
    have compact := (isCompact_closedBall (0:P) (max M 0)).prod hU.1.isCompact_closure
    obtain ⟨⟨q,y⟩,_,ψ,hψ,hlim⟩ := compact.tendsto_subseq (x := fun i => (p (φ i),x i))
      (fun i => ⟨bounded _,subset_closure (hx i)⟩)
    have sub := hφ.tendsto_atTop.comp hψ.tendsto_atTop
    obtain ⟨_,_,_,_,_,_,_,hcr,_,hcb,_,partR,partB,_⟩ := id hA1
    have subp : Tendsto (fun i => p (φ (ψ i))) atTop (𝓝 q) := hlim.fst_nhds
    have pde := identify (Q := P) (S := U) (μ := μr) subp (by omega : d ≠ 0) hcr partR
      (fun q x => ellipticOp a b c e (F q) x - f x) residualContinuous (Ismall.comp sub)
    have boundary := identify (Q := P) (S := frontier U) (μ := μb) subp (by omega : d-1 ≠ 0) hcb partB (fun q x => F q x - g x)
      (smooth.continuous.continuousOn.sub (hA2.2.2.2.1.1.continuousOn.comp continuous_snd.continuousOn (fun z hz => hz.2))) (Jsmall.comp sub)
    have hqu : Set.EqOn (F q) u U := (unique _ ⟨(fs _).contDiffOn,(fs _).continuous.continuousOn,
      fun x hx => sub_eq_zero.mp (pde x hx), fun x hx => sub_eq_zero.mp (boundary x hx)⟩).mono subset_closure
    have h1 := jet.continuousAt.tendsto.comp hlim
    have h2 := jet.continuousAt.tendsto.comp ((tendsto_const_nhds (x := q)).prodMk_nhds hlim.snd_nhds)
    have h0 := h2.dist h1
    rw [dist_self] at h0
    obtain ⟨a,ha⟩ := (h0.eventually (gt_mem_nhds hε)).exists
    have ha' := he (ψ a)
    rw [← (hqu.iteratedFDerivWithin j (hx _)), ← same, iteratedFDerivWithin_of_isOpen j hU.2.1 (hx _),
      iteratedFDerivWithin_of_isOpen j hU.2.1 (hx _)] at ha'
    exact (not_lt_of_ge ha') ha
  have lossLimit {d : ℕ} (hd : 2 ≤ d) (U Gam : Set (Rd d))
    (μr μb : Measure (Rd d)) (cr Cr cb Cb : ℝ) (hA1 : DataDistAssumption U Gam μr μb cr Cr cb Cb)
    (α : ℝ) (k : ℕ) (Lop Bop : (Rd d → ℝ) → Rd d → ℝ) (f g : Rd d → ℝ)
    (lr lb : ℝ) (hl : 0 < lr ∧ 0 < lb) (mb : ℕ → ℕ) (hmb : ∀ m, 1 ≤ mb m)
    (hrate : ∃ K : ℝ, ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ K * (mb m : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1)))
    (lrR lbR : ℕ → ℝ) (hR : RegWeightCondition d α lr lb cr Cr cb Cb mb lrR lbR)
    (P : Measure Smp) [IsProbabilityMeasure P]
    (XR : ∀ m : ℕ, Smp → Fin m → Rd d) (XB : ∀ m : ℕ, Smp → Fin (mb m) → Rd d)
    (hX : IsIIDSampling P μr μb mb XR XB)
    (σ : ℝ → ℝ) (hσ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) σ) (H : ℕ → Smp → Set (Rd d → ℝ))
    (hA2 : NetClassAssumption σ k α U Gam Lop Bop f g lr lb mb XR XB H)
    (h : ℕ → Smp → Rd d → ℝ)
    (hmin : ∀ m : ℕ, 1 ≤ m → ∀ ω, h m ω ∈ H m ω ∧ ∀ h' ∈ H m ω,
      holderRegLoss α U Gam Lop Bop f g lr lb (lrR m) (lbR m) (XR m ω) (XB m ω) (h m ω) ≤
        holderRegLoss α U Gam Lop Bop f g lr lb (lrR m) (lbR m) (XR m ω) (XB m ω) h') :
      ∀ᵐ ω ∂P, Tendsto (fun m => pinnLossExp Lop Bop f g lr lb μr μb (h m ω)) atTop (𝓝 0) := by
    clear * - hd hA1 hA2 hrate hR hX hmin hmb hl
    have cmp (ω : Smp) : ∃ R B : ENNReal, R < ⊤ ∧ B < ⊤ ∧ ∀ m : ℕ, 1 ≤ m →
        holderRegLoss α U Gam Lop Bop f g lr lb (lrR m) (lbR m) (XR m ω) (XB m ω) (h m ω) ≤
        ENNReal.ofReal (lrR m)*R^2 + ENNReal.ofReal (lbR m)*B^2 := by
      obtain ⟨us,hm,hr,hb⟩ := hA2.2.2.2.2.2 ω
      refine ⟨_,_,hr,hb,?_⟩
      intro m hp
      apply ((hmin m hp ω).2 _ (hm m hp).1).trans
      simp only [holderRegLoss,(hm m hp).2,ENNReal.ofReal_zero,zero_add]
      apply add_le_add <;> apply mul_le_mul_right <;> apply pow_le_pow_left' <;>
        exact le_iSup_of_le m (le_iSup_of_le hp le_rfl)
    have ds : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have dt : 0 < (d : ℝ) - 1 := by
      have : (2:ℝ) ≤ d := by exact_mod_cast hd
      linarith only [this]
    let p := -α / (d : ℝ)
    let q := (d : ℝ) / ((d : ℝ)-1)
    have hp : p ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hA2.1.le) ds.le
    have hqp : q*p = -α/((d : ℝ)-1) := by dsimp [p,q]; field_simp <;> ring
    have compare (x y K : ℝ) (hx : 0<x) (hy : 0<y) (hxy : x ≤ K*y) :
        y^p ≤ (K^p)⁻¹*x^p := by
      have hK : 0<K := pos_of_mul_pos_left (hx.trans_le hxy) hy.le
      have hh := Real.rpow_le_rpow_of_nonpos hx hxy hp
      rw [Real.mul_rpow hK.le hy.le] at hh
      rw [inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos hK p),mul_comm]
      exact hh
    obtain ⟨K₁,H₁⟩ := hrate
    have rates (m : ℕ) (hm : 1 ≤ m) :
        (mb m : ℝ)^(-α/((d:ℝ)-1)) ≤ (K₁^p)⁻¹*(m:ℝ)^p := by
      have hm' : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hb' : 0 < (mb m:ℝ) := by exact_mod_cast (show 0 < mb m from hmb m)
      have hbq := Real.rpow_pos_of_pos hb' q
      simpa only [← Real.rpow_mul hb'.le,hqp] using compare _ _ _ hm' hbq (H₁ m hm)
    obtain ⟨_,_,_,_,_,_,_,hcr,hCr,hcb,hCb,partR,partB,_,_⟩ := id hA1
    let A := 3 * lr * Real.sqrt d ^ (2*α) * cr ^ (-(2*α)/(d:ℝ))
    let B := 3 * lb * Real.sqrt d ^ (2*α) * cb ^ (-(2*α)/((d:ℝ)-1))
    have Ap : 0 < A := by exact mul_pos (mul_pos (mul_pos (by norm_num) hl.1) (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr ds) _)) (Real.rpow_pos_of_pos hcr _)
    have Bp : 0 < B := by exact mul_pos (mul_pos (mul_pos (by norm_num) hl.2) (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr ds) _)) (Real.rpow_pos_of_pos hcb _)
    obtain ⟨low, K, upper⟩ := hR
    let failP (N : ℕ) := Real.sqrt N * (1 - 1 / Real.sqrt N)^N
    have fail_le (N : ℕ) (hN : 1 ≤ N) : failP N ≤ 362880 / (N:ℝ)^4 := by
      have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
      have hn : 0 < (N:ℝ) := zero_lt_one.trans_le hN1
      let s := Real.sqrt N
      have hs : 0<s := Real.sqrt_pos.mpr hn
      have h1 : 1 ≤ s := by simpa [s] using Real.sqrt_le_sqrt hN1
      have hsq : s^2 = N := Real.sq_sqrt hn.le
      have hsN : s ≤ N := by nlinarith only [hsq, mul_nonneg hs.le (sub_nonneg.mpr h1)]
      have hpow := Real.one_sub_div_pow_le_exp_neg hsN
      have hdiv : s/(N:ℝ) = 1/s := by rw [←hsq]; field_simp
      rw [hdiv,Real.exp_neg] at hpow
      have hfac := Real.pow_div_factorial_le_exp s hs.le 9
      norm_num [Nat.factorial] at hfac
      change s*_ ≤ _
      apply (mul_le_mul_of_nonneg_left hpow hs.le).trans
      rw [←div_eq_mul_inv,div_le_div_iff₀ (Real.exp_pos _) (by positivity),←hsq]
      nlinarith only [hfac]
    have q2 : q ≤ 2 := by
      apply (div_le_iff₀ dt).2
      have : (2:ℝ) ≤ d := by exact_mod_cast hd
      linarith only [this]
    have fail_mb (m : ℕ) (hm : 1 ≤ m) : failP (mb m) ≤ (362880 * K₁^2) / (m:ℝ)^2 := by
      have hmb1 : (1:ℝ) ≤ mb m := by exact_mod_cast hmb m
      have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m from hm)
      have hK := pos_of_mul_pos_left (hm'.trans_le (H₁ m hm)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      have hsq := (H₁ m hm).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hmb1 q2) hK.le)
      rw [Real.rpow_two] at hsq
      apply (fail_le _ (hmb m)).trans
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith only [(sq_le_sq₀ hm'.le (hm'.le.trans hsq)).2 hsq]
    have dataHolder {S : Set (Rd d)} {v : Rd d → ℝ} (hv : IsHolderCk 0 α S v) :
        holderConst α S v < ⊤ := by
      simpa only [holderConst, ← dist_eq_norm, dist_iteratedFDerivWithin_zero] using hv.2.2
    let rad (c : ℝ) (s N : ℕ) := Real.sqrt d * c ^ (-(1:ℝ)/s) * (N:ℝ)^(-(1:ℝ)/(2*s))
    let factor (N : ℕ) := 1 - Real.sqrt N * (1 - 1 / Real.sqrt N)^N
    let Good (S : Set (Rd d)) (c : ℝ) (s N : ℕ) := {xs : Fin N → Rd d |
      (∀ i, xs i ∈ S) ∧ ∀ x ∈ S, ∃ j, dist x (xs j) ≤ rad c s N}
    have h_cube_dist (ε : ℝ) (hε_pos : 0<ε) : ∀ (z₀ x y : Rd d), x ∈ cube z₀ ε → y ∈ cube z₀ ε →
        dist x y ≤ Real.sqrt d * ε := by
      intro z₀ x y hx hy
      rw [dist_eq_norm, EuclideanSpace.norm_eq]
      have h_coord : ∀ i : Fin d, ‖(x - y) i‖ ^ 2 ≤ ε ^ 2 := by
        intro i
        rw [PiLp.sub_apply, Real.norm_eq_abs]
        have hxi : |x i - z₀ i| ≤ ε / 2 := hx i
        have hyi : |y i - z₀ i| ≤ ε / 2 := hy i
        have h_abs : |x i - y i| ≤ ε := by
          calc |x i - y i| = |(x i - z₀ i) - (y i - z₀ i)| := by rw [sub_sub_sub_cancel_right]
            _ ≤ |x i - z₀ i| + |y i - z₀ i| := abs_sub _ _
            _ ≤ ε / 2 + ε / 2 := add_le_add hxi hyi
            _ = ε := add_halves ε
        exact pow_le_pow_left₀ (abs_nonneg _) h_abs 2
      calc Real.sqrt (∑ i : Fin d, ‖(x - y) i‖ ^ 2)
        _ ≤ Real.sqrt (∑ _i : Fin d, ε ^ 2) :=
            Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => h_coord i)
        _ = Real.sqrt ((d : ℝ) * ε ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = Real.sqrt d * Real.sqrt (ε ^ 2) := Real.sqrt_mul (Nat.cast_nonneg d) (ε ^ 2)
        _ = Real.sqrt d * ε := by rw [Real.sqrt_sq hε_pos.le]
    have prob {s : ℕ} (hs : 1 ≤ s) (X : Set (Rd d)) (μ : Measure (Rd d))
        (hμ1 : IsProbabilityMeasure μ) (hsupp : ∀ᵐ x ∂μ, x ∈ X)
        (c : ℝ) (hc : 0 < c) (hpart : HasCubePartitions X μ c s) (N : ℕ) (hN : 1 ≤ N) :
        ENNReal.ofReal (factor N) ≤ Measure.pi (fun _ : Fin N => μ) (Good X c s N) := by
      as_aux_lemma =>
        haveI : IsProbabilityMeasure μ := hμ1
        let ε : ℝ := c ^ (-(1 : ℝ) / s) * (N : ℝ) ^ (-(1 : ℝ) / (2 * s))
        have hs_pos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
        have hs_ne : (s : ℝ) ≠ 0 := hs_pos.ne'
        have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
        have hN_ge_one : (1 : ℝ) ≤ N := by exact_mod_cast hN
        have hsqrtN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
        have hsqrtN_ge_one : 1 ≤ Real.sqrt N := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt hN_ge_one
        have hε_pos : 0 < ε := mul_pos (Real.rpow_pos_of_pos hc _) (Real.rpow_pos_of_pos hN_pos _)
        have hp_eq : c * ε ^ s = 1 / Real.sqrt N := by
          rw [← Real.rpow_natCast ε s]
          dsimp [ε]
          rw [Real.mul_rpow (Real.rpow_nonneg hc.le _) (Real.rpow_nonneg hN_pos.le _),
            ← Real.rpow_mul hc.le, ← Real.rpow_mul hN_pos.le]
          have hexp1 : -(1 : ℝ) / s * s = -1 := div_mul_cancel₀ (-1) hs_ne
          have hexp2 : -(1 : ℝ) / (2 * s) * s = -(1 : ℝ) / 2 := by
            rw [← div_div, div_mul_cancel₀ _ hs_ne]
          rw [hexp1, hexp2, Real.rpow_neg_one, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul,
            neg_div, Real.rpow_neg hN_pos.le, ← Real.sqrt_eq_rpow, one_div]
        have hp_pos : 0 < c * ε ^ s := by
          rw [hp_eq]
          positivity
        have hp_le_one : c * ε ^ s ≤ 1 := by
          rw [hp_eq]
          exact div_le_one_of_le₀ hsqrtN_ge_one hsqrtN_pos.le
        obtain ⟨K, P, z, hP_meas, hP_disj, hP_union, hP_prop⟩ := hpart ε hε_pos hp_le_one
        have hK_mul : ENNReal.ofReal ((K : ℝ) * (c * ε ^ s)) ≤ 1 := by
          calc ENNReal.ofReal ((K : ℝ) * (c * ε ^ s))
            _ = ∑ _j : Fin K, ENNReal.ofReal (c * ε ^ s) := by
              simp [ENNReal.ofReal_mul (Nat.cast_nonneg K), nsmul_eq_mul]
            _ ≤ ∑ j : Fin K, μ (P j) := Finset.sum_le_sum fun j _ => (hP_prop j).2.2
            _ = μ (⋃ j ∈ (Finset.univ : Finset (Fin K)), P j) :=
                (measure_biUnion_finset (fun i _ j _ hij => hP_disj hij) (fun j _ => hP_meas j)).symm
            _ ≤ μ Set.univ := measure_mono (Set.subset_univ _)
            _ = 1 := measure_univ
        have hK_le : (K : ℝ) ≤ Real.sqrt N := by
          rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one, hp_eq, mul_one_div,
            div_le_one hsqrtN_pos] at hK_mul
          exact hK_mul
        let ν : Measure (Fin N → Rd d) := Measure.pi (fun _ : Fin N => μ)
        let B : Fin K → Set (Fin N → Rd d) := fun k => Set.pi Set.univ (fun _ : Fin N => (P k)ᶜ)
        have hB_meas : ∀ k : Fin K, MeasurableSet (B k) :=
          fun k => MeasurableSet.univ_pi fun _ => (hP_meas k).compl
        have hB_prob : ∀ k : Fin K, ν (B k) ≤ ENNReal.ofReal ((1 - c * ε ^ s) ^ N) := by
          intro k
          dsimp [ν, B]
          rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          have h_compl : μ ((P k)ᶜ) ≤ ENNReal.ofReal (1 - c * ε ^ s) := by
            rw [prob_compl_eq_one_sub (hP_meas k), ENNReal.ofReal_sub _ hp_pos.le, ENNReal.ofReal_one]
            exact tsub_le_tsub_left (hP_prop k).2.2 1
          rw [ENNReal.ofReal_pow (sub_nonneg.mpr hp_le_one)]
          gcongr
        have hB_union : ν (⋃ k : Fin K, B k) ≤
            ENNReal.ofReal (Real.sqrt N * (1 - 1 / Real.sqrt N) ^ N) := by
          have h1 : (⋃ k : Fin K, B k) = ⋃ k ∈ (Finset.univ : Finset (Fin K)), B k := by simp
          rw [h1]
          calc ν (⋃ k ∈ (Finset.univ : Finset (Fin K)), B k)
            _ ≤ ∑ k ∈ (Finset.univ : Finset (Fin K)), ν (B k) := measure_biUnion_finset_le _ _
            _ ≤ ∑ _k ∈ (Finset.univ : Finset (Fin K)), ENNReal.ofReal ((1 - c * ε ^ s) ^ N) :=
                Finset.sum_le_sum fun k _ => hB_prob k
            _ = ENNReal.ofReal ((K : ℝ) * (1 - c * ε ^ s) ^ N) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                  ENNReal.ofReal_mul (Nat.cast_nonneg K), ENNReal.ofReal_natCast]
            _ ≤ ENNReal.ofReal (Real.sqrt N * (1 - 1 / Real.sqrt N) ^ N) := by
                rw [hp_eq]
                exact ENNReal.ofReal_le_ofReal
                  (mul_le_mul_of_nonneg_right hK_le (pow_nonneg (sub_nonneg.mpr (hp_eq ▸ hp_le_one)) N))
        have h_sub : (⋃ k : Fin K, B k)ᶜ ⊆
            {xs : Fin N → Rd d | ∀ x ∈ X, ∃ j : Fin N, dist x (xs j) ≤
              Real.sqrt d * c ^ (-(1 : ℝ) / s) * (N : ℝ) ^ (-(1 : ℝ) / (2 * s))} := by
          intro xs hxs x hx
          rw [← hP_union, Set.mem_iUnion] at hx
          obtain ⟨k, hxk⟩ := hx
          rw [Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hxs
          have hxs_k : xs ∉ B k := hxs k
          dsimp [B] at hxs_k
          rw [Set.mem_univ_pi, not_forall] at hxs_k
          obtain ⟨j, hj⟩ := hxs_k
          rw [Set.mem_compl_iff, not_not] at hj
          refine ⟨j, ?_⟩
          rw [mul_assoc]
          exact h_cube_dist ε hε_pos (z k) x (xs j) ((hP_prop k).2.1 hxk) ((hP_prop k).2.1 hj)
        calc ENNReal.ofReal (1 - Real.sqrt N * (1 - 1 / Real.sqrt N) ^ N)
          _ = 1 - ENNReal.ofReal (Real.sqrt N * (1 - 1 / Real.sqrt N) ^ N) := by
              rw [← ENNReal.ofReal_one]
              exact ENNReal.ofReal_sub 1 (mul_nonneg (Real.sqrt_nonneg N)
                (pow_nonneg (sub_nonneg.mpr (hp_eq ▸ hp_le_one)) N))
          _ ≤ 1 - ν (⋃ k : Fin K, B k) := tsub_le_tsub_left hB_union 1
          _ = ν ((⋃ k : Fin K, B k)ᶜ) := (prob_compl_eq_one_sub (MeasurableSet.iUnion hB_meas)).symm
          _ ≤ ν {xs | ∀ x ∈ X, ∃ j, dist x (xs j) ≤
                Real.sqrt d * c ^ (-(1 : ℝ) / s) * (N : ℝ) ^ (-(1 : ℝ) / (2 * s))} :=
              measure_mono h_sub
          _ = ν (Good X c s N) := by
            apply measure_congr
            have hall : ∀ᵐ xs ∂ν, ∀ i, xs i ∈ X := ae_all_iff.2 fun i =>
              Measure.tendsto_eval_ae_ae (μ := fun _ : Fin N => μ) (i := i) hsupp
            filter_upwards [hall] with xs hx
            exact propext ⟨fun h => ⟨hx,h⟩, And.right⟩
    have measGood (S : Set (Rd d)) (hS : MeasurableSet S) (c : ℝ) (s N : ℕ) :
        MeasurableSet (Good S c s N) := by
      have hm : MeasurableSet {v : Fin N → Rd d | ∀ i, v i ∈ S} :=
        by rw [Set.ofPred_forall]; exact MeasurableSet.iInter fun i => (measurable_pi_apply i) hS
      apply hm.inter
      have he : {v : Fin N → Rd d | ∀ x ∈ S, ∃ j, dist x (v j) ≤ rad c s N} =
          ⋂ x ∈ S, ⋃ j : Fin N, {v | dist x (v j) ≤ rad c s N} := by ext; simp
      change MeasurableSet {v : Fin N → Rd d | ∀ x ∈ S, ∃ j, dist x (v j) ≤ rad c s N}
      rw [he]
      exact (isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_iUnion_of_finite fun j =>
        isClosed_le (continuous_const.dist (continuous_apply j)) continuous_const).measurableSet
    have eventualGood (S : Set (Rd d)) (hS : MeasurableSet S) (μ : Measure (Rd d))
        [IsProbabilityMeasure μ] (hsupp : ∀ᵐ x ∂μ, x ∈ S) (c : ℝ) (hc : 0<c)
        (s : ℕ) (hs : 1 ≤ s) (part : HasCubePartitions S μ c s) (n : ℕ → ℕ)
        (hn : ∀ m, 1 ≤ m → 1 ≤ n m) (X : ∀ m, Smp → Fin (n m) → Rd d)
        (law : ∀ m, 1 ≤ m → AEMeasurable (X m) P ∧ P.map (X m) = Measure.pi (fun _ => μ))
        (T : ℝ) (bd : ∀ m, 1 ≤ m → failP (n m) ≤ T/(m:ℝ)^2) :
        ∀ᵐ ω ∂P, ∀ᶠ m in atTop, X m ω ∈ Good S c s (n m) := by
      as_aux_lemma =>
        let bad (m : ℕ) := if 1 ≤ m then X m ⁻¹' (Good S c s (n m))ᶜ else ∅
        have miss (m : ℕ) : P (bad m) ≤ ENNReal.ofReal (T/(m:ℝ)^2) := by
          by_cases hm : 1 ≤ m
          · have HG := measGood S hS c s (n m)
            simp only [bad,if_pos hm]
            rw [← Measure.map_apply_of_aemeasurable (law m hm).1 HG.compl,(law m hm).2,
              prob_compl_eq_one_sub HG]
            have hh := prob hs S μ inferInstance hsupp c hc part (n m) (hn m hm)
            apply (tsub_le_tsub_left hh 1).trans
            apply tsub_le_iff_right.mpr
            have hf : 0 ≤ failP (n m) := by
              have h1 : (1:ℝ) ≤ n m := by exact_mod_cast hn m hm
              have hr : 1 ≤ Real.sqrt (n m) := by simpa using Real.sqrt_le_sqrt h1
              exact mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (sub_nonneg.mpr
                (div_le_one_of_le₀ hr (Real.sqrt_nonneg _))) _)
            dsimp only [factor]
            change _ ≤ ENNReal.ofReal (T/(m:ℝ)^2) + ENNReal.ofReal (1-failP (n m))
            calc
              _ = ENNReal.ofReal (failP (n m) + (1-failP (n m))) := by simp
              _ ≤ _ := ENNReal.ofReal_add_le.trans (add_le_add (ENNReal.ofReal_le_ofReal (bd m hm)) le_rfl)
          · simp [bad,hm]
        have su : Summable (fun m : ℕ => T/(m:ℝ)^2) := by
          simpa [div_eq_mul_inv] using (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).mul_left T
        filter_upwards [MeasureTheory.ae_eventually_notMem
          ((ENNReal.tsum_le_tsum miss).trans_lt su.tsum_ofReal_lt_top).ne] with ω hω
        filter_upwards [hω,eventually_ge_atTop 1] with m hm h1
        simpa [bad,h1] using hm
    obtain ⟨hU,hG,_,pr,pb,⟨ρr,_,hr,_⟩,⟨ρb,_,hb,_⟩,_⟩ := id hA1
    letI : IsProbabilityMeasure μr := pr
    letI : IsProbabilityMeasure μb := pb
    have sr : ∀ᵐ x ∂μr, x ∈ U := hr ▸ (withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem hU.1.2.1.measurableSet)
    have sb : ∀ᵐ x ∂μb, x ∈ Gam := hb ▸ (withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem hG.measurableSet)
    have allR := eventualGood U hU.1.2.1.measurableSet μr sr cr hcr d (by omega) partR id
      (fun _ hm => hm) XR (by
        intro m hm
        obtain ⟨hM,hMap⟩ := hX m hm
        refine ⟨hM.fst,?_⟩
        simpa [Function.comp_def,hMap] using (AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hM).symm)
      362880 (by
        intro m hm
        have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
        apply (fail_le m hm).trans
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (pow_le_pow_right₀ h1 (by decide : 2 ≤ 4)))
    have allB := eventualGood Gam hG.measurableSet μb sb cb hcb (d-1) (by omega) partB mb
      (fun m _ => hmb m) XB (by
        intro m hm
        obtain ⟨hM,hMap⟩ := hX m hm
        refine ⟨hM.snd,?_⟩
        simpa [Function.comp_def,hMap] using (AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hM).symm)
      _ fail_mb
    have osc (S : Set (Rd d)) (v : Rd d → ℝ) (hv : holderConst α S v < ⊤)
        (x y : Rd d) (hx : x ∈ S) (hy : y ∈ S) (r : ℝ) (hr : ‖x-y‖ ≤ r) :
        |v x-v y| ≤ (holderConst α S v).toReal * r ^ α := by
      by_cases he : x = y
      · subst y
        simp only [sub_self, abs_zero]
        exact mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ((norm_nonneg _).trans hr) _)
      have hq : ENNReal.ofReal (‖v x-v y‖ / ‖x-y‖ ^ α) ≤ holderConst α S v :=
        le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le y (le_iSup_of_le hy (le_iSup_of_le he le_rfl))))
      have hh := (ENNReal.toReal_mono hv.ne hq)
      rw [ENNReal.toReal_ofReal (div_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)), Real.norm_eq_abs] at hh
      exact ((div_le_iff₀ (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr he)) _)).mp hh).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hr hA2.1.le) ENNReal.toReal_nonneg)
    have cover (h : Rd d → ℝ)
      (hLh : holderConst α U (Lop h) < ⊤) (hBh : holderConst α Gam (Bop h) < ⊤)
      (hf : holderConst α U f < ⊤) (hg : holderConst α Gam g < ⊤)
      {mr mb : ℕ} (hmr : 1 ≤ mr) (hmb : 1 ≤ mb) (xr : Fin mr → Rd d) (xb : Fin mb → Rd d)
      (hxr : ∀ i, xr i ∈ U) (hxb : ∀ j, xb j ∈ Gam) (er eb : ℝ) (her : 0 < er) (heb : 0 < eb)
      (hcovr : ∀ x ∈ U, ∃ i, ‖x - xr i‖ ≤ er) (hcovb : ∀ x ∈ Gam, ∃ j, ‖x - xb j‖ ≤ eb) :
      let Cm := 3 * max (Cr * mr * er ^ d) (Cb * mb * eb ^ (d - 1))
      pinnLossExp Lop Bop f g lr lb μr μb h ≤
        ENNReal.ofReal (Cm * (pinnLossEmp Lop Bop f g lr lb xr xb h +
            3 * lr * er ^ (2 * α) / Cm * (holderConst α U (Lop h)).toReal ^ 2 +
            3 * lb * eb ^ (2 * α) / Cm * (holderConst α Gam (Bop h)).toReal ^ 2) +
          3 * lr * er ^ (2 * α) * (holderConst α U f).toReal ^ 2 +
          3 * lb * eb ^ (2 * α) * (holderConst α Gam g).toReal ^ 2) := by
      as_aux_lemma =>
        have single (S : Set (Rd d)) (hS : MeasurableSet S) (μ : Measure (Rd d)) [IsProbabilityMeasure μ]
            (hs : ∀ᵐ x ∂μ, x ∈ S) (v w : Rd d → ℝ) (hv : holderConst α S v < ⊤) (hw : holderConst α S w < ⊤)
            {m : ℕ} (z : Fin m → Rd d) (hz : ∀ i, z i ∈ S) (r D : ℝ) (hr : 0 < r) (hD : 0 ≤ D)
            (cov : ∀ x ∈ S, ∃ i, ‖x-z i‖ ≤ r) (mass : ∀ i, μ (Metric.closedBall (z i) r ∩ S) ≤ ENNReal.ofReal D) :
            (∫⁻ x, ENNReal.ofReal ((v x-w x)^2) ∂μ) ≤ ENNReal.ofReal
              (3*D*(∑ i, (v (z i)-w (z i))^2) + 3*r^(2*α)*((holderConst α S v).toReal^2+(holderConst α S w).toReal^2)) := by
          let A := fun i => Metric.closedBall (z i) r ∩ S
          let q := fun i => 3*(v (z i)-w (z i))^2
          let E := 3*r^(2*α)*((holderConst α S v).toReal^2+(holderConst α S w).toReal^2)
          have hE : 0 ≤ E := by dsimp [E]; positivity
          have hq (i) : 0 ≤ q i := mul_nonneg (by norm_num) (sq_nonneg _)
          let F := fun i => (A i).indicator (fun _ => ENNReal.ofReal (q i))
          have hm i : MeasurableSet (A i) := Metric.isClosed_closedBall.measurableSet.inter hS
          have hF i : Measurable (F i) := measurable_const.indicator (hm i)
          have point : ∀ᵐ x ∂μ, ENNReal.ofReal ((v x-w x)^2) ≤ (∑ i, F i x) + ENNReal.ofReal E := by
            filter_upwards [hs] with x hx
            obtain ⟨i, hi⟩ := cov x hx
            have ho := osc S v hv x (z i) hx (hz i) r hi
            have hp := osc S w hw x (z i) hx (hz i) r hi
            have h1 := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg hr.le α))).2 ho
            have h2 := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg hr.le α))).2 hp
            rw [sq_abs] at h1 h2
            have h3 : (v x-w x)^2 ≤ q i+E := by
              dsimp [q,E]
              rw [mul_comm (2:ℝ) α, Real.rpow_mul hr.le, Real.rpow_two]
              nlinarith only [h1,h2,sq_nonneg ((v x-v (z i))-(v (z i)-w (z i))), sq_nonneg ((v x-v (z i))+(w x-w (z i))), sq_nonneg ((v (z i)-w (z i))+(w x-w (z i)))]
            have hin : x ∈ A i := ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hi,hx⟩
            calc
              _ ≤ ENNReal.ofReal (q i+E) := ENNReal.ofReal_le_ofReal h3
              _ = F i x + ENNReal.ofReal E := by simp [F, hin, ENNReal.ofReal_add (hq i) hE]
              _ ≤ _ := add_le_add_left (Finset.single_le_sum (fun j _ => (bot_le : 0 ≤ F j x)) (Finset.mem_univ i)) _
          calc
            _ ≤ _ := lintegral_mono_ae point
            _ = (∑ i, ENNReal.ofReal (q i) * μ (A i)) + ENNReal.ofReal E := by
              rw [lintegral_add_left (Finset.measurable_fun_sum _ fun i _ => hF i), lintegral_finsetSum _ fun i _ => hF i]
              simp [F, lintegral_indicator (hm _)]
            _ ≤ (∑ i, ENNReal.ofReal (q i) * ENNReal.ofReal D) + ENNReal.ofReal E := by gcongr with i; exact mass i
            _ = _ := by
              simp_rw [← ENNReal.ofReal_mul (hq _)]
              rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hq i) hD), ← ENNReal.ofReal_add (Finset.sum_nonneg fun i _ => mul_nonneg (hq i) hD) hE]
              congr 1
              simp [q,E,Finset.mul_sum, mul_comm, mul_assoc, mul_left_comm]
        have ballr := hA1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have ballb := hA1.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        have hlr := hl.1.le
        have hlb := hl.2.le
        have R := single U hU.1.2.1.measurableSet μr sr _ _ hLh hf xr hxr er (Cr*er^d) her (mul_nonneg hCr.le (pow_nonneg her.le _)) hcovr (fun i => ballr er her _ (hxr i))
        have B := single Gam hG.measurableSet μb sb _ _ hBh hg xb hxb eb (Cb*eb^(d-1)) heb (mul_nonneg hCb.le (pow_nonneg heb.le _)) hcovb (fun i => ballb eb heb _ (hxb i))
        dsimp only
        unfold pinnLossExp
        apply (add_le_add (mul_le_mul_right R _) (mul_le_mul_right B _)).trans
        rw [← ENNReal.ofReal_mul hlr, ← ENNReal.ofReal_mul hlb, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        unfold pinnLossEmp
        let C := 3 * max (Cr * mr * er ^ d) (Cb * mb * eb ^ (d-1))
        have mrp : (0:ℝ) < mr := by exact_mod_cast (by omega : 0 < mr)
        have mbp : (0:ℝ) < mb := by exact_mod_cast (by omega : 0 < mb)
        have hrC : 3*(Cr*mr*er^d) ≤ C := mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
        have hbC : 3*(Cb*mb*eb^(d-1)) ≤ C := mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
        have Cp : 0 < C := (mul_pos (by norm_num) (mul_pos (mul_pos hCr mrp) (pow_pos her d))).trans_le hrC
        change _ ≤ C * (_ + _ / C * _ + _ / C * _) + _ + _
        have one (w n v D F H G : ℝ) (hn : 0 < n) (hw : 0 ≤ w) (hv : 0 ≤ v)
            (hD : 3 * D * n ≤ C) :
            w*(3*D*v+3*F*(H+G)) ≤ C*(w/n*v) + C*(3*w*F/C*H) + 3*w*F*G := by
          have hh := mul_le_mul_of_nonneg_right ((le_div_iff₀ hn).2 hD) (mul_nonneg hw hv)
          rw [← mul_assoc C (3*w*F/C), mul_div_cancel₀ _ Cp.ne']
          simp only [div_eq_mul_inv] at hh ⊢
          linarith only [hh]
        have t := one lr mr _ (Cr*er^d) (er^(2*α)) ((holderConst α U (Lop h)).toReal^2) ((holderConst α U f).toReal^2) mrp hlr
          (Finset.sum_nonneg (s := Finset.univ) fun (i : Fin mr) _ => sq_nonneg (Lop h (xr i)-f (xr i)))
          (by simpa only [mul_assoc,mul_comm (er^d) (mr:ℝ)] using hrC)
        have u := one lb mb _ (Cb*eb^(d-1)) (eb^(2*α)) ((holderConst α Gam (Bop h)).toReal^2) ((holderConst α Gam g).toReal^2) mbp hlb
          (Finset.sum_nonneg (s := Finset.univ) fun (i : Fin mb) _ => sq_nonneg (Bop h (xb i)-g (xb i)))
          (by simpa only [mul_assoc,mul_comm (eb^(d-1)) (mb:ℝ)] using hbC)
        linarith only [t,u]
    let scaleK (c : ℝ) (s : ℕ) := Real.sqrt d ^ (2*α) * c ^ (-(2*α)/s)
    have ds' : ((d-1:ℕ):ℝ) = (d:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    have scales (c : ℝ) (s N : ℕ) (hc : 0<c) (hs : 1 ≤ s) (hn : 1 ≤ N) :
        0 < rad c s N ∧ (N:ℝ)*rad c s N^s = 1/c * Real.sqrt d^s * Real.sqrt N ∧
        rad c s N^(2*α) = scaleK c s * (N:ℝ)^(-α/s) := by
      as_aux_lemma =>
        have sp : (0:ℝ)<s := by exact_mod_cast (by omega : 0<s)
        have np : (0:ℝ)<N := by exact_mod_cast (by omega : 0<N)
        dsimp [rad,scaleK]
        refine ⟨by positivity, ?_, ?_⟩
        · rw [mul_pow,mul_pow,← Real.rpow_natCast (c^_) s, ← Real.rpow_natCast ((N:ℝ)^_) s,
            ← Real.rpow_mul hc.le, ← Real.rpow_mul np.le]
          rw [div_mul_cancel₀ _ sp.ne', show -(1:ℝ)/(2*s)*s = -(1/2:ℝ) by field_simp <;> ring,
            Real.rpow_neg_one, Real.rpow_neg np.le, ← Real.sqrt_eq_rpow]
          have hnz := (Real.sqrt_pos.mpr np).ne'
          field_simp
          nlinarith only [Real.sq_sqrt np.le]
        · rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul hc.le, ← Real.rpow_mul np.le]
          congr 2 <;> field_simp <;> ring
    have hf := dataHolder hA2.2.2.1
    have hg := dataHolder hA2.2.2.2.1
    have hlr := hl.1
    have hlb := hl.2
    filter_upwards [allR, allB] with ω covR covB
    obtain ⟨R,B₀,hrf,hbf,hcmp⟩ := cmp ω
    let E (m : ℕ) := pinnLossExp Lop Bop f g lr lb μr μb (h m ω)
    let coeff := |K| * max A (B*(K₁^p)⁻¹) * (R.toReal^2+B₀.toReal^2) +
      A * (holderConst α U f).toReal^2 + B*(K₁^p)⁻¹*(holderConst α Gam g).toReal^2
    have bound : ∀ᶠ m in atTop, E m ≤ ENNReal.ofReal (coeff * (m:ℝ)^p) := by
      as_aux_lemma =>
        filter_upwards [covR,covB,eventually_ge_atTop 1] with m ⟨xr,rc⟩ ⟨xb,bc⟩ hm
        have hmm := hmb m
        have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m from hm)
        have hb' : 0 < (mb m:ℝ) := by exact_mod_cast (show 0 < mb m from hmm)
        let C := constCm d cr Cr cb Cb m (mb m)
        have Cp : 0 < C := mul_pos (by norm_num) (lt_of_lt_of_le
          (mul_pos (mul_pos (div_pos hCr hcr) (pow_pos (Real.sqrt_pos.mpr ds) d)) (Real.sqrt_pos.mpr hm')) (le_max_left _ _))
        obtain ⟨er,mcR,rR⟩ := scales cr d m hcr (by omega) hm
        obtain ⟨eb,mcB,rB⟩ := scales cb (d-1) (mb m) hcb (by omega) hmm
        rw [ds'] at rB
        have cm : 3*max (Cr*m*rad cr d m^d) (Cb*mb m*rad cb (d-1) (mb m)^(d-1)) = C := by
          rw [mul_assoc,mul_assoc,mcR,mcB]
          simp [C,constCm,div_eq_mul_inv,mul_assoc]
        have hreg := (hA2.2.2.2.2.1 m ω _ (hmin m hm ω).1)
        have hLf := dataHolder hreg.2.2.2.1
        have hBf := dataHolder hreg.2.2.2.2
        have pop := cover (h m ω) hLf hBf hf hg hm hmm _ _ xr xb _ _ er eb
          (by simpa only [dist_eq_norm,id_eq] using rc) (by simpa only [dist_eq_norm] using bc)
        dsimp only at pop
        rw [cm,rR,rB] at pop
        have loPos := low m hm
        have hrr : 0 < lrR m := lt_of_lt_of_le (show 0 < A/C*(m:ℝ)^p from mul_pos (div_pos Ap Cp) (Real.rpow_pos_of_pos hm' _)) loPos.1
        have hbb : 0 < lbR m := lt_of_lt_of_le (show 0 < B/C*(mb m:ℝ)^(-α/((d:ℝ)-1)) from mul_pos (div_pos Bp Cp) (Real.rpow_pos_of_pos hb' _)) loPos.2
        let X := (m:ℝ)^p
        let Y := (mb m:ℝ)^(-α/((d:ℝ)-1))
        have hx : 0<X := Real.rpow_pos_of_pos hm' _
        have hy : 0<Y := Real.rpow_pos_of_pos hb' _
        have hscaleR : 3*lr*scaleK cr d = A := by dsimp [A,scaleK]; ring
        have hscaleB : 3*lb*scaleK cb (d-1) = B := by dsimp [B,scaleK]; rw [ds']; ring
        let emp := pinnLossEmp Lop Bop f g lr lb (XR m ω) (XB m ω) (h m ω)
        have en : 0 ≤ emp := add_nonneg
          (mul_nonneg (div_nonneg hl.1.le (Nat.cast_nonneg _)) (Finset.sum_nonneg fun i _ => sq_nonneg _))
          (mul_nonneg (div_nonneg hl.2.le (Nat.cast_nonneg _)) (Finset.sum_nonneg fun i _ => sq_nonneg _))
        have ft (a : ℝ) (z : ENNReal) (hz : z < ⊤) : ENNReal.ofReal a * z^2 ≠ ⊤ :=
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top hz.ne)
        have obj := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ft _ _ hrf, ft _ _ hbf⟩) (hcmp m hm)
        rw [holderRegLoss, ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ft _ _ hLf⟩) (ft _ _ hBf),
          ENNReal.toReal_add ENNReal.ofReal_ne_top (ft _ _ hLf), ENNReal.toReal_add (ft _ _ hrf) (ft _ _ hbf)] at obj
        dsimp only [emp] at en
        simp only [ENNReal.toReal_mul,
          ENNReal.toReal_pow,ENNReal.toReal_ofReal en,ENNReal.toReal_ofReal hrr.le,
          ENNReal.toReal_ofReal hbb.le] at obj
        have lo := low m hm
        change A/C*X ≤ lrR m ∧ B/C*Y ≤ lbR m at lo
        have up := upper m hm
        change max _ _ ≤ K*max (A/C*X) (B/C*Y) at up
        have ry := rates m hm
        change Y ≤ (K₁^p)⁻¹*X at ry
        let M := max A (B*(K₁^p)⁻¹)
        have cmul : C*max (lrR m) (lbR m) ≤ |K| *M*X := by
          have hi := up.trans (mul_le_mul_of_nonneg_right (le_abs_self K)
            ((mul_nonneg (div_nonneg Ap.le Cp.le) hx.le : 0 ≤ A/C*X).trans (le_max_left _ _)))
          apply (mul_le_mul_of_nonneg_left hi Cp.le).trans
          rw [mul_left_comm, mul_max_of_nonneg _ _ Cp.le, ← mul_assoc, ←mul_assoc C,
            mul_div_cancel₀ A Cp.ne', mul_div_cancel₀ B Cp.ne', mul_assoc (abs K) M X]
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          apply max_le (mul_le_mul_of_nonneg_right (le_max_left _ _) hx.le)
          exact (mul_le_mul_of_nonneg_left ry Bp.le).trans
            (by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hx.le)
        apply pop.trans
        apply ENNReal.ofReal_le_ofReal
        simp only [←mul_assoc, hscaleR,hscaleB]
        change C*(emp+A*X/C*_+B*Y/C*_)+A*X*_+B*Y*_ ≤ _
        have l₁ : A*X/C ≤ lrR m := by simpa [div_mul_eq_mul_div] using lo.1
        have l₂ : B*Y/C ≤ lbR m := by simpa [div_mul_eq_mul_div] using lo.2
        have ob : emp + A*X/C*(holderConst α U (Lop (h m ω))).toReal^2 +
            B*Y/C*(holderConst α Gam (Bop (h m ω))).toReal^2 ≤ lrR m*R.toReal^2+lbR m*B₀.toReal^2 :=
          (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right l₁ (sq_nonneg _)))
            (mul_le_mul_of_nonneg_right l₂ (sq_nonneg _))).trans obj
        have om := (mul_le_mul_of_nonneg_left ob Cp.le).trans (mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_right (le_max_left (lrR m) (lbR m)) (sq_nonneg _))
            (mul_le_mul_of_nonneg_right (le_max_right (lrR m) (lbR m)) (sq_nonneg _))) Cp.le)
        rw [←mul_add (max (lrR m) (lbR m)),←mul_assoc C (max (lrR m) (lbR m))] at om
        have ob' := om.trans (mul_le_mul_of_nonneg_right cmul (add_nonneg (sq_nonneg _) (sq_nonneg _)))
        have b' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ry Bp.le)
          (sq_nonneg (holderConst α Gam g).toReal)
        exact (add_le_add (add_le_add ob' le_rfl) b').trans_eq (by dsimp only [coeff,M,X]; ring)
    have Xlim : Tendsto (fun m : ℕ => (m:ℝ)^p) atTop (𝓝 0) := by
      simpa [p,neg_div,Function.comp_def] using (tendsto_rpow_neg_atTop (div_pos hA2.1 ds)).comp tendsto_natCast_atTop_atTop
    have Elim : Tendsto E atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds _ (Eventually.of_forall fun _ => zero_le) bound
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.mul Xlim : Tendsto _ _ (𝓝 (coeff*0)))
    exact Elim
  exact lossLimit hd U (frontier U) μr μb cr Cr cb Cb hA1 α 2 (ellipticOp a b c e) id f g lr lb hl mb hmb hrate lrR lbR hR P XR XB hX σ hσ (fun _ _ => nnClass σ d L n) hA2 h hmin

end PINNConvergence

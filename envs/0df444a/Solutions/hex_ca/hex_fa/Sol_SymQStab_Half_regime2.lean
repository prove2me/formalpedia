-- Prove2me | solution 1 for SymQStab.Half.regime2
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T01:15:52.243786+00:00
-- url     : https://prove2.me/submissions/cb1ad013-4728-4f21-9d82-bd8f272c5377

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Definitions.hex_d8.hex_81.Def_SymQStabRegime2CertificateData
import Theorems.hex_1e.hex_6e.Thm_QStab_Cont_Cert_regime2_checked_table
import Theorems.hex_23.hex_6d.Thm_QStab_Cont_Cert_regime2_checked_cells_00
import Theorems.hex_b3.hex_66.Thm_QStab_Cont_Cert_regime2_checked_cells_08
import Theorems.hex_3e.hex_90.Thm_QStab_Cont_Cert_regime2_checked_cells_16
import Theorems.hex_3c.hex_3a.Thm_QStab_Cont_Cert_regime2_checked_cells_24
import Theorems.hex_62.hex_98.Thm_QStab_Cont_Cert_regime2_checked_cells_32
import Theorems.hex_43.hex_6d.Thm_QStab_Cont_Cert_regime2_checked_cells_40
import Theorems.hex_f3.hex_5f.Thm_QStab_Cont_Cert_regime2_checked_cells_48
import Theorems.hex_ee.hex_cb.Thm_QStab_Cont_Cert_regime2_checked_cells_56
import Theorems.hex_33.hex_f0.Thm_QStab_Cont_Cert_regime2_checked_cells_64
import Theorems.hex_89.hex_c5.Thm_QStab_Cont_Cert_regime2_checked_cells_72
import Theorems.hex_6e.hex_ae.Thm_QStab_Cont_Cert_regime2_checked_cells_80
import Theorems.hex_a7.hex_f7.Thm_QStab_Cont_Cert_regime2_checked_cells_88
import Theorems.hex_53.hex_85.Thm_QStab_Cont_Cert_regime2_checked_cells_96

/-!
The supporting proofs below are adapted from the Apache-2.0 Lean formalization
of Javanmard, Mirrokni, and Woodruff (arXiv:2612.11578), release v1.0.0,
commit d891d0d792fccc54fb9d4cd7a61ac6756678141d of
https://github.com/google-research/symmetric-q-stability-lean.

The imported Mathlib dependencies and the QStab sections used by the proof are
assembled here with verified computational dependencies for Prove2Me. The application to the platform
statement uses the overlap hypothesis as the starting bound at `27 / 50`.
The original copyright notices and Apache-2.0 license follow.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false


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
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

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
-/

-- Source module: QStab.Spec
section

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# QStab: specification (trusted statement file)

Statements of the half-order (`q = 1/2`) dictator inequality for balanced bounded functions on the discrete cube,
as proved in

* (M) the manuscript *"Tsallis q-stability below one"* (v6), Section 7 (`|ρ| ≤ 1/4`), with
* (C) its verified corrections (`corrections_and_improvements.tex`), Proposition `small`, Lemma `hull`,
  Theorem `flow`, Proposition `induction` and Theorem `half` (`|ρ| ≤ R_old`), and
* (U) the final paper of the AI-assisted research loop, Theorem `universal` (`|ρ| ≤ R_*`).

This file contains only definitions and the headline statements, each as a `def … : Prop`. The proofs live in
other files; `QStab/Headline.lean` proves each headline with a theorem whose type is literally the `Prop` below.

## The model

* A point of the cube `{-1, 1}^N` is `x : Fin N → Bool`, with `true` read as `+1` and `false` as `-1`; every
  `N ≥ 0` is allowed.
* The uniform average is `expect f = 2^{-N} Σ_x f x`.
* `f` is *balanced* if `Σ_x f x = 0` and *bounded* if `|f x| ≤ 1` for all `x`. (In the papers' notation
  `g = (1 + f)/2` is a balanced `[0,1]`-valued function; Boolean `f` correspond to `{0,1}`-valued `g`.)
* The noise operator is the Bonami–Beckner operator, given by its kernel: each coordinate of `y` agrees with the
  corresponding coordinate of `x` with probability `(1 + ρ)/2`, independently:
  `T_ρ f (x) = Σ_y (∏_i k_ρ(x_i, y_i)) f(y)` with `k_ρ(a, b) = (1+ρ)/2` if `a = b` and `(1-ρ)/2` otherwise.
  (Equivalently `T_ρ χ_S = ρ^{|S|} χ_S` on Walsh characters; this is proved outside the specification.)
* `D(t) = √(1 + √(1 - t²))`. For `|t| ≤ 1` this equals `√((1+t)/2) + √((1-t)/2)`, so
  `E D(T_ρ f) = E[√(T_ρ g) + √(1 - T_ρ g)]` and `D(|ρ|) = D_{1/2}(|ρ|)` in the papers' notation.
* The half-order deficit is `Δ_ρ(f) = E D(T_ρ f) - D(|ρ|)`.
* A dictator is `f = ±x_i`, i.e. `f x = 1` if `x i = true` and `-1` otherwise, or its negative.

## The headlines

For a radius `R`, `DictatorInequality R` says `Δ_ρ(f) ≥ 0` for every `N`, every balanced bounded `f` and every
`ρ` with `|ρ| ≤ R`; `EqualityOnlyDictators R` says that for `0 < |ρ| ≤ R` a balanced bounded `f` has
`Δ_ρ(f) = 0` if and only if it is a dictator. The radii are `1/4`, `R_old = √(1 - ((11139/10000)² - 1)²)`
(≈ 0.9705814) and `R_* = √974422714959 / 10⁶` (≈ 0.9871285), and two intermediate radii
`√(1 - (r² - 1)²)` with `r = 109/100` (≈ 0.98215) and `r = 108/100` (≈ 0.98606).
-/

namespace QStab.Spec

/-! ## The cube, averages, balanced and bounded functions -/

/-- The uniform average `E f = 2^{-N} Σ_{x ∈ {-1,1}^N} f(x)` of a real function on the cube. -/
noncomputable def expect {N : ℕ} (f : (Fin N → Bool) → ℝ) : ℝ :=
  (∑ x, f x) / 2 ^ N

/-- `f` is balanced: `E f = 0`, i.e. `Σ_x f x = 0`. -/
def IsBalanced {N : ℕ} (f : (Fin N → Bool) → ℝ) : Prop :=
  ∑ x, f x = 0

/-- `f` is bounded: all values lie in `[-1, 1]`. -/
def IsBounded {N : ℕ} (f : (Fin N → Bool) → ℝ) : Prop :=
  ∀ x, |f x| ≤ 1

/-- `f` is a dictator: `f = x_i` or `f = -x_i` for some coordinate `i`, where `x_i = 1` if `x i = true` and
`x_i = -1` if `x i = false`. -/
def IsDictator {N : ℕ} (f : (Fin N → Bool) → ℝ) : Prop :=
  ∃ i : Fin N, (∀ x, f x = if x i then 1 else -1) ∨ (∀ x, f x = if x i then -1 else 1)

/-! ## The noise operator -/

/-- The Bonami–Beckner noise kernel `∏_i k_ρ(x_i, y_i)`, where `k_ρ(a, b) = (1 + ρ)/2` if `a = b` and
`(1 - ρ)/2` otherwise. For `ρ ∈ [-1, 1]` this is the probability that a `ρ`-correlated copy of `x` equals `y`. -/
noncomputable def noiseKernel {N : ℕ} (ρ : ℝ) (x y : Fin N → Bool) : ℝ :=
  ∏ i, if x i = y i then (1 + ρ) / 2 else (1 - ρ) / 2

/-- The noise operator `T_ρ f (x) = Σ_y noiseKernel ρ x y · f(y)` (the expectation of `f` at a `ρ`-correlated
copy of `x`). -/
noncomputable def noiseOp {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) : ℝ :=
  ∑ y, noiseKernel ρ x y * f y

/-! ## The half-order functional -/

/-- `D(t) = √(1 + √(1 - t²))`; for `|t| ≤ 1` it equals `√((1+t)/2) + √((1-t)/2)`. (`Real.sqrt` of a negative
number is `0`; in every headline, the hypotheses ensure that both arguments supplied to `D` lie in `[-1,1]`.) -/
noncomputable def D (t : ℝ) : ℝ :=
  Real.sqrt (1 + Real.sqrt (1 - t ^ 2))

/-- The half-order deficit `Δ_ρ(f) = E D(T_ρ f) - D(|ρ|)`. -/
noncomputable def deficit {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) : ℝ :=
  expect (fun x => D (noiseOp ρ f x)) - D |ρ|

/-! ## The radii -/

/-- `R_old = √(1 - ((11139/10000)² - 1)²) ≈ 0.97058140` (the endpoint of (C), Theorem `half`; it is the
correlation `ρ` with `D(ρ) = 11139/10000`). -/
noncomputable def R_old : ℝ :=
  Real.sqrt (1 - ((11139 / 10000 : ℝ) ^ 2 - 1) ^ 2)

/-- `R_* = √974422714959 / 10⁶ ≈ 0.98712852` (the endpoint of (U), Theorem `universal`; it is the correlation
`ρ` with `D(ρ) = 1077/1000`). -/
noncomputable def R_star : ℝ :=
  Real.sqrt 974422714959 / 10 ^ 6

/-- `√(1 - ((109/100)² - 1)²) ≈ 0.98215`: the correlation `ρ` with `D(ρ) = 109/100` (intermediate radius). -/
noncomputable def R_109 : ℝ :=
  Real.sqrt (1 - ((109 / 100 : ℝ) ^ 2 - 1) ^ 2)

/-- `√(1 - ((108/100)² - 1)²) ≈ 0.98606`: the correlation `ρ` with `D(ρ) = 108/100` (intermediate radius). -/
noncomputable def R_108 : ℝ :=
  Real.sqrt (1 - ((108 / 100 : ℝ) ^ 2 - 1) ^ 2)

/-! ## The two statement schemes -/

/-- The dictator inequality up to radius `R`: for every `N`, every balanced bounded `f : {-1,1}^N → [-1,1]`
and every `ρ` with `|ρ| ≤ R`, `E D(T_ρ f) ≥ D(|ρ|)`, i.e. `Δ_ρ(f) ≥ 0`. -/
def DictatorInequality (R : ℝ) : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBounded f → |ρ| ≤ R → 0 ≤ deficit ρ f

/-- The equality cases up to radius `R`: for every `N`, every balanced bounded `f` and every `ρ` with
`0 < |ρ| ≤ R`, `Δ_ρ(f) = 0` holds if and only if `f` is a dictator. -/
def EqualityOnlyDictators (R : ℝ) : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBounded f → 0 < |ρ| → |ρ| ≤ R → (deficit ρ f = 0 ↔ IsDictator f)

/-! ## Headlines -/

/-- **S1** ((M) Section 7 with (C) Proposition `small` and Lemma `hull`): the dictator inequality for
`|ρ| ≤ 1/4`. -/
def HalfOrderQuarter : Prop :=
  DictatorInequality (1 / 4)

/-- **S1e**: for `0 < |ρ| ≤ 1/4`, equality holds only for dictators. -/
def HalfOrderQuarterEquality : Prop :=
  EqualityOnlyDictators (1 / 4)

/-- **S2** ((C) Theorem `half`): the dictator inequality for `|ρ| ≤ R_old`. -/
def HalfOrderOld : Prop :=
  DictatorInequality R_old

/-- **S2e**: for `0 < |ρ| ≤ R_old`, equality holds only for dictators. -/
def HalfOrderOldEquality : Prop :=
  EqualityOnlyDictators R_old

/-- **S3a** (intermediate): the dictator inequality for `|ρ| ≤ R_109`. -/
def HalfOrder109 : Prop :=
  DictatorInequality R_109

/-- **S3a-e**: for `0 < |ρ| ≤ R_109`, equality holds only for dictators. -/
def HalfOrder109Equality : Prop :=
  EqualityOnlyDictators R_109

/-- **S3b** (intermediate): the dictator inequality for `|ρ| ≤ R_108`. -/
def HalfOrder108 : Prop :=
  DictatorInequality R_108

/-- **S3b-e**: for `0 < |ρ| ≤ R_108`, equality holds only for dictators. -/
def HalfOrder108Equality : Prop :=
  EqualityOnlyDictators R_108

/-- **S3** ((U) Theorem `universal`): the dictator inequality for `|ρ| ≤ R_*`. -/
def HalfOrderStar : Prop :=
  DictatorInequality R_star

/-- **S3e**: for `0 < |ρ| ≤ R_*`, equality holds only for dictators. -/
def HalfOrderStarEquality : Prop :=
  EqualityOnlyDictators R_star

/-! ## Sanity checks (more in `QStab/SpecSanity.lean`) -/

/-- `D(0) = √2` and `D(1) = 1`. -/
example : D 0 = Real.sqrt 2 ∧ D 1 = 1 := by
  constructor
  · norm_num [D]
  · norm_num [D]

/-- The radii are ordered: `1/4 < R_old < R_109 < R_108 < R_* < 1`. -/
example : (1 / 4 : ℝ) < R_old ∧ R_old < R_109 ∧ R_109 < R_108 ∧ R_108 < R_star ∧ R_star < 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [R_old, Real.lt_sqrt (by norm_num)]; norm_num
  · rw [R_old, R_109]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [R_109, R_108]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [R_108, R_star, lt_div_iff₀ (by norm_num),
      show (10 : ℝ) ^ 6 = Real.sqrt (10 ^ 12) by
        rw [show (10 : ℝ) ^ 12 = (10 ^ 6) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [R_star, div_lt_one (by norm_num), Real.sqrt_lt' (by norm_num)]; norm_num

/-- `R_old` is approximately `0.97058`, and `R_*` approximately `0.98713`. -/
example : (97058 / 100000 : ℝ) < R_old ∧ R_old < 97059 / 100000 ∧
    (98712 / 100000 : ℝ) < R_star ∧ R_star < 98713 / 100000 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [R_old, Real.lt_sqrt (by norm_num)]; norm_num
  · rw [R_old, Real.sqrt_lt' (by norm_num)]; norm_num
  · rw [R_star, lt_div_iff₀ (by norm_num), Real.lt_sqrt (by norm_num)]; norm_num
  · rw [R_star, div_lt_iff₀ (by norm_num), Real.sqrt_lt' (by norm_num)]; norm_num

/-- On the cube `{-1,1}^1` the coordinate function `x_0` is a dictator, and on `{-1,1}^0` nothing is. -/
example : IsDictator (N := 1) (fun x => if x 0 then 1 else -1) ∧
    ∀ f : (Fin 0 → Bool) → ℝ, ¬ IsDictator f := by
  refine ⟨⟨0, Or.inl fun _ => rfl⟩, fun f ⟨i, _⟩ => i.elim0⟩

end QStab.Spec

end

-- Source module: QStab.Basic.Defs
section

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# QStab: internal definitions (not trusted)

Definitions used by the proofs. The trusted statements are in `QStab/Spec.lean`; this file generalises the cube
`Fin N → Bool` of the Spec to `ι → Bool` for a finite type `ι` (so that coordinates can be split off without
reindexing) and introduces the objects of the papers: Walsh characters, Fourier coefficients, sections and
compressions, the functions `φ`, `ω`, the moment majorants `E_k`, `P_k`, and the bulk function `G` of (M) Sec. 7.5.

Owner: lead. Workers must not edit this file (ask the lead to add definitions).
-/

namespace QStab

open Finset

/-! ## The cube over a finite index type -/

section Cube

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `±1` value of a Boolean coordinate: `true ↦ 1`, `false ↦ -1`. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- Uniform expectation over the cube `ι → Bool`. -/
noncomputable def E (f : (ι → Bool) → ℝ) : ℝ :=
  (∑ x, f x) / 2 ^ Fintype.card ι

/-- One factor of the noise kernel: `(1 + ρ)/2` if `a = b`, `(1 - ρ)/2` otherwise. -/
noncomputable def kfac (ρ : ℝ) (a b : Bool) : ℝ :=
  if a = b then (1 + ρ) / 2 else (1 - ρ) / 2

/-- The noise operator `T_ρ f (x) = Σ_y ∏_i kfac ρ (x i) (y i) · f y` (same formula as `Spec.noiseOp`). -/
noncomputable def T (ρ : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  ∑ y, (∏ i, kfac ρ (x i) (y i)) * f y

/-- The Walsh character `χ_S(x) = ∏_{i ∈ S} x_i`. -/
def chi (S : Finset ι) (x : ι → Bool) : ℝ :=
  ∏ i ∈ S, sgn (x i)

/-- The Fourier coefficient `f̂(S) = E[f χ_S]`. -/
noncomputable def fc (f : (ι → Bool) → ℝ) (S : Finset ι) : ℝ :=
  E (fun x => f x * chi S x)

/-- The level-one weight `W_1(f) = Σ_i f̂({i})²`. -/
noncomputable def W1 (f : (ι → Bool) → ℝ) : ℝ :=
  ∑ i, fc f {i} ^ 2

/-- `f` is Boolean (`±1`-valued). -/
def IsBoolean (f : (ι → Bool) → ℝ) : Prop :=
  ∀ x, f x = 1 ∨ f x = -1

/-- `f` takes values in `[-1, 1]`. -/
def IsBounded (f : (ι → Bool) → ℝ) : Prop :=
  ∀ x, |f x| ≤ 1

/-- `f` is a dictator `±x_i`. -/
def IsDictator (f : (ι → Bool) → ℝ) : Prop :=
  ∃ i : ι, (∀ x, f x = sgn (x i)) ∨ (∀ x, f x = -sgn (x i))

/-- The variance `Var X = E X² - (E X)²`. -/
noncomputable def Var (f : (ι → Bool) → ℝ) : ℝ :=
  E (fun x => f x ^ 2) - E f ^ 2

/-- The section `s_i f = (f|_{x_i = 1} + f|_{x_i = -1}) / 2` (a function on the whole cube, independent of
`x_i`). -/
noncomputable def secS (i : ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  (f (Function.update x i true) + f (Function.update x i false)) / 2

/-- The section `d_i f = (f|_{x_i = 1} - f|_{x_i = -1}) / 2`. -/
noncomputable def secD (i : ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  (f (Function.update x i true) - f (Function.update x i false)) / 2

/-- The compression `S_i f = s_i f + x_i |d_i f|` ((M) Sec. 7.2). -/
noncomputable def compress (i : ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  secS i f x + sgn (x i) * |secD i f x|

/-- Reflection of the coordinates in the mask `m`: `x ↦ x xor m`. -/
def reflectMask (m : ι → Bool) (x : ι → Bool) : ι → Bool :=
  fun i => xor (x i) (m i)

end Cube

/-! ## Scalar functions -/

/-- `φ(x) = 1 - D(x)/√2` ((M) Sec. 7.1). -/
noncomputable def phi (x : ℝ) : ℝ :=
  1 - Spec.D x / Real.sqrt 2

/-- `ω(t) = √(1 + √(1 - t))`, so that `D(x) = ω(x²)` ((M) Sec. 7.5). -/
noncomputable def omega (t : ℝ) : ℝ :=
  Real.sqrt (1 + Real.sqrt (1 - t))

/-- `ω'(t) = -1 / (4 √(1-t) √(1 + √(1-t)))` for `t < 1`. -/
noncomputable def omegaDeriv (t : ℝ) : ℝ :=
  -1 / (4 * Real.sqrt (1 - t) * Real.sqrt (1 + Real.sqrt (1 - t)))

/-- Series coefficients `c₁ = 1/8`, `c₂ = 5/128`, `c₃ = 21/1024` of `φ` ((M) Lemma 7.1). -/
def c1 : ℚ := 1 / 8
/-- `c₂ = 5/128`. -/
def c2 : ℚ := 5 / 128
/-- `c₃ = 21/1024`. -/
def c3 : ℚ := 21 / 1024

/-- The series tail `τ₃ = 1 - 1/√2 - c₁ - c₂ - c₃` ((M) Sec. 7.5). -/
noncomputable def tau3 : ℝ :=
  1 - 1 / Real.sqrt 2 - c1 - c2 - c3

/-- The rational upper bound `1 - 7071067/10⁷ - c₁ - c₂ - c₃` for `τ₃` used by `small_noise.py`. -/
def tauU : ℚ :=
  1 - 7071067 / 10 ^ 7 - c1 - c2 - c3

/-! ## The low-influence cap ((M) Lemma 7.5) -/

/-- `N_H = 4042912500`. -/
def NH : ℚ := 4042912500

/-- The coefficients `e₀, …, e₆` of (M) Sec. 7.4. -/
def ecoef : Fin 7 → ℚ :=
  ![3487476486, -214438410, 1507452800, 1459014320, -4285317120, -2928765440, 5060755456]

/-- `K_β(t) = e₀ + e₁ t + e₂ t² + β t (e₃ + e₄ t) + (e₅ + e₆ β) t³`. -/
def Kpoly (β t : ℝ) : ℝ :=
  ecoef 0 + ecoef 1 * t + ecoef 2 * t ^ 2 + β * t * (ecoef 3 + ecoef 4 * t) + (ecoef 5 + ecoef 6 * β) * t ^ 3

/-! ## The bulk function of (M) Sec. 7.5, as corrected by (C) Prop. `small` -/

/-- `E₂(a, W) = 3W² - 2a⁴`. -/
def E2 (a W : ℝ) : ℝ := 3 * W ^ 2 - 2 * a ^ 4

/-- `E₃(a, W) = 15W³ - 30Wa⁴ + 16a⁶`. -/
def E3 (a W : ℝ) : ℝ := 15 * W ^ 3 - 30 * W * a ^ 4 + 16 * a ^ 6

/-- The double factorials `(4k-3)!!` for `k = 2, 3`: `5!! = 15`, `9!! = 945`. -/
def dfac (k : ℕ) : ℝ := if k = 2 then 15 else 945

/-- `P_k = E_k + 2kρ²√((4k-3)!! W^{2k-1}(1-W)) + Σ_{j=2}^{2k} C(2k,j) ℓ^{2k-j} r^j` with
`ℓ = E_k^{1/(2k)}` and `r = (2k-1)ρ√(1-W)` ((M) Lemma 7.4; `k ∈ {2, 3}`). -/
noncomputable def Pk (k : ℕ) (Ek ρ W : ℝ) : ℝ :=
  Ek + 2 * k * ρ ^ 2 * Real.sqrt (dfac k * W ^ (2 * k - 1) * (1 - W)) +
    ∑ j ∈ Finset.Icc 2 (2 * k),
      ((2 * k).choose j : ℝ) * (Ek ^ ((1 : ℝ) / (2 * k))) ^ (2 * k - j) *
        ((2 * k - 1) * ρ * Real.sqrt (1 - W)) ^ j

/-- The bulk function `G(a, W)` of (M) Sec. 7.5 at `ρ_* = 1/4`, with the series tail `τ₃` replaced by its
rational upper bound `tauU` (as in `small_noise.py`):
`G = c₁(1-ρ_*²)(1-W) + Σ_{k=2,3} c_k ρ_*^{2k-2} min{0, 1-P_k} - tauU ρ_*⁴ P₃`. -/
noncomputable def Gbulk (a W : ℝ) : ℝ :=
  (c1 : ℝ) * (1 - (1 / 4 : ℝ) ^ 2) * (1 - W) +
    (c2 : ℝ) * (1 / 4 : ℝ) ^ 2 * min 0 (1 - Pk 2 (E2 a W) (1 / 4) W) +
    (c3 : ℝ) * (1 / 4 : ℝ) ^ 4 * min 0 (1 - Pk 3 (E3 a W) (1 / 4) W) -
    (tauU : ℝ) * (1 / 4 : ℝ) ^ 4 * Pk 3 (E3 a W) (1 / 4) W

/-- The feasible domain `𝒟` of (M) Sec. 7.5 as used by `small_noise.py` (with `c' = 1435/10000 < c_⋆` in the
FKN-type constraint and the low-influence cap in the form produced by (M) Lemma 7.5's proof). -/
def Dbulk : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ 9 / 10 ∧ p.1 ^ 2 ≤ p.2 ∧ p.2 ≤ 1 ∧
    p.2 ≤ 1 - p.1 + p.1 ^ 2 ∧ p.2 ≤ p.1 ^ 2 + Real.sqrt (3 * (1 - p.1) ^ 3) ∧
    (1435 / 10000 : ℝ) * p.2 * (p.2 - p.1 ^ 2) ≤ 1 - p.2 ∧
    (0 < p.2 → 3 * p.1 ^ 2 ≤ p.2 →
      ∃ t ∈ Set.Icc (0 : ℝ) (p.1 ^ 2 / p.2), Real.sqrt p.2 ≤ Kpoly (p.1 ^ 2 / p.2) t / NH)}

end QStab

end

-- Source module: QStab.Fourier.Basic
section

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# Fourier analysis on the cube and the noise operator (blueprint F1, F2)

Contracts (owned by the worker assigned to this file; statements frozen by the lead):
the bridge to the Spec, basic properties of `T`, the Walsh expansion, Parseval, the action of `T` on characters,
injectivity of `T_ρ` for `ρ ≠ 0`, reflections, and dictators.

Paper references: (M) Sec. 1.1 and Sec. 3 (standard facts), (M) Sec. 7.2 (reflections).

## Proof plan

* `kfac ρ a b = (1 + ρ sgn a sgn b)/2`, hence (`Finset.prod_one_add`)
  `∏_i kfac ρ (x i) (y i) = 2^{-n} Σ_S ρ^{|S|} χ_S(x) χ_S(y)` (`kernel_expand`), and therefore
  `T_ρ f = Σ_S ρ^{|S|} f̂(S) χ_S` (`T_eq_sum_fc`).
* At `ρ = 1` the kernel is the indicator of `x = y` (`kernel_one`), so `T_1 f = f`, which gives the Walsh
  expansion.
* Orthonormality: `χ_S χ_U = ∏_i (…)` is a product of coordinate functions, so its sum over the cube is the
  product of the coordinate sums (`Fintype.prod_sum`), each of which is `2` or `0`.
* Everything else (Plancherel, `T χ_S = ρ^{|S|} χ_S`, `(T f)^ = ρ^{|S|} f̂`, injectivity) follows by linearity.
* Reflections are involutive bijections of the cube; the kernel is invariant under simultaneous reflection.
-/

namespace QStab

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Bridge to the Spec -/

/-- The Spec's noise operator is `T` on `ι = Fin N`. -/
theorem spec_noiseOp_eq {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    Spec.noiseOp ρ f x = T ρ f x := by
  rfl

/-- The Spec's average is `E` on `ι = Fin N`. -/
theorem spec_expect_eq {N : ℕ} (f : (Fin N → Bool) → ℝ) : Spec.expect f = E f := by
  rw [Spec.expect, E, Fintype.card_fin]

/-- Spec balancedness is `E f = 0`. -/
theorem spec_isBalanced_iff {N : ℕ} (f : (Fin N → Bool) → ℝ) : Spec.IsBalanced f ↔ E f = 0 := by
  rw [Spec.IsBalanced, E, div_eq_zero_iff]
  constructor
  · exact fun h => Or.inl h
  · rintro (h | h)
    · exact h
    · exact absurd h (pow_ne_zero _ two_ne_zero)

/-- Spec dictators are internal dictators. -/
theorem spec_isDictator_iff {N : ℕ} (f : (Fin N → Bool) → ℝ) : Spec.IsDictator f ↔ IsDictator f := by
  have h : ∀ b : Bool, (if b then (-1 : ℝ) else 1) = -sgn b := by
    intro b; cases b <;> simp [sgn]
  constructor
  · rintro ⟨i, hi | hi⟩
    · exact ⟨i, Or.inl hi⟩
    · exact ⟨i, Or.inr fun x => by rw [hi x, h]⟩
  · rintro ⟨i, hi | hi⟩
    · exact ⟨i, Or.inl hi⟩
    · exact ⟨i, Or.inr fun x => by rw [hi x, h]⟩

/-! ## Basic properties of `E` and `T` -/

theorem E_add (f g : (ι → Bool) → ℝ) : E (fun x => f x + g x) = E f + E g := by
  simp only [E, Finset.sum_add_distrib, add_div]

theorem E_smul (c : ℝ) (f : (ι → Bool) → ℝ) : E (fun x => c * f x) = c * E f := by
  simp only [E, ← Finset.mul_sum, mul_div_assoc]

/-- The cube has `2 ^ |ι|` points. -/
theorem card_cube : Fintype.card (ι → Bool) = 2 ^ Fintype.card ι := by
  rw [Fintype.card_fun, Fintype.card_bool]

theorem E_const (c : ℝ) : E (fun _ : ι → Bool => c) = c := by
  rw [E, Finset.sum_const, Finset.card_univ, card_cube, nsmul_eq_mul]
  push_cast
  exact mul_div_cancel_left₀ c (pow_ne_zero _ two_ne_zero)

theorem E_mono {f g : (ι → Bool) → ℝ} (h : ∀ x, f x ≤ g x) : E f ≤ E g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

/-- Strict monotonicity of `E`. -/
theorem E_lt_of_le_of_lt {f g : (ι → Bool) → ℝ} (h : ∀ x, f x ≤ g x) (x₀ : ι → Bool) (h₀ : f x₀ < g x₀) :
    E f < E g :=
  div_lt_div_of_pos_right (Finset.sum_lt_sum (fun x _ => h x) ⟨x₀, Finset.mem_univ _, h₀⟩)
    (by positivity)

/-- `E` of a finite sum of functions. -/
theorem E_sum {α : Type*} (s : Finset α) (F : α → (ι → Bool) → ℝ) :
    E (fun x => ∑ a ∈ s, F a x) = ∑ a ∈ s, E (F a) := by
  unfold E
  rw [Finset.sum_comm, Finset.sum_div]

theorem T_add (ρ : ℝ) (f g : (ι → Bool) → ℝ) (x : ι → Bool) :
    T ρ (fun y => f y + g y) x = T ρ f x + T ρ g x := by
  simp only [T, mul_add, Finset.sum_add_distrib]

theorem T_smul (ρ c : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    T ρ (fun y => c * f y) x = c * T ρ f x := by
  simp only [T, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- One coordinate of the kernel sums to one. -/
theorem sum_kfac (ρ : ℝ) (a : Bool) : ∑ b : Bool, kfac ρ a b = 1 := by
  cases a <;> simp [kfac] <;> ring

theorem kfac_comm (ρ : ℝ) (a b : Bool) : kfac ρ a b = kfac ρ b a := by
  cases a <;> cases b <;> rfl

/-- The noise kernel has unit mass: for every real `ρ`, the weights sum to one. (When `|ρ| ≤ 1` the weights are also
nonnegative, so that the kernel is a probability kernel; nonnegativity is not asserted here.) -/
theorem kernel_sum_one (ρ : ℝ) (x : ι → Bool) : ∑ y : ι → Bool, ∏ i, kfac ρ (x i) (y i) = 1 := by
  have h := Fintype.prod_sum (fun (i : ι) (b : Bool) => kfac ρ (x i) b)
  simp only [sum_kfac, Finset.prod_const_one] at h
  exact h.symm

/-- `T_ρ` fixes constants. -/
theorem T_const (ρ c : ℝ) (x : ι → Bool) : T ρ (fun _ => c) x = c := by
  simp only [T, ← Finset.sum_mul, kernel_sum_one, one_mul]

/-- `T_ρ` preserves expectations. -/
theorem E_T (ρ : ℝ) (f : (ι → Bool) → ℝ) : E (T ρ f) = E f := by
  unfold E T
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_mul]
  have : ∑ x : ι → Bool, ∏ i, kfac ρ (x i) (y i) = 1 := by
    rw [← kernel_sum_one ρ y]
    exact Finset.sum_congr rfl fun x _ => Finset.prod_congr rfl fun i _ => kfac_comm ρ _ _
  rw [this, one_mul]

/-- For `|ρ| ≤ 1`, `T_ρ` maps `[-1,1]`-valued functions to `[-1,1]`-valued functions. -/
theorem abs_T_le_one {ρ : ℝ} (hρ : |ρ| ≤ 1) {f : (ι → Bool) → ℝ} (hf : IsBounded f) (x : ι → Bool) :
    |T ρ f x| ≤ 1 := by
  have hk : ∀ a b, 0 ≤ kfac ρ a b := by
    intro a b
    have := abs_le.mp hρ
    unfold kfac
    split_ifs <;> linarith
  have hK : ∀ y : ι → Bool, 0 ≤ ∏ i, kfac ρ (x i) (y i) :=
    fun y => Finset.prod_nonneg fun i _ => hk _ _
  calc |T ρ f x| = |∑ y, (∏ i, kfac ρ (x i) (y i)) * f y| := rfl
    _ ≤ ∑ y, |(∏ i, kfac ρ (x i) (y i)) * f y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y : ι → Bool, ∏ i, kfac ρ (x i) (y i) := by
        refine Finset.sum_le_sum fun y _ => ?_
        rw [abs_mul, abs_of_nonneg (hK y)]
        exact mul_le_of_le_one_right (hK y) (hf y)
    _ = 1 := kernel_sum_one ρ x

theorem kfac_neg (ρ : ℝ) (a b : Bool) : kfac (-ρ) a b = kfac ρ (!a) b := by
  cases a <;> cases b <;> simp [kfac] <;> ring

/-- `T_{-ρ} f (x) = T_ρ f (-x)`. -/
theorem T_neg (ρ : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    T (-ρ) f x = T ρ f (fun i => !x i) := by
  simp only [T, kfac_neg]

omit [Fintype ι] [DecidableEq ι] in
theorem reflectMask_reflectMask (m x : ι → Bool) : reflectMask m (reflectMask m x) = x := by
  funext i
  simp only [reflectMask, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

/-- Reflections in a mask permute the cube. -/
theorem sum_comp_reflectMask (m : ι → Bool) (g : (ι → Bool) → ℝ) :
    ∑ x, g (reflectMask m x) = ∑ x, g x :=
  Fintype.sum_bijective (reflectMask m) (Function.Involutive.bijective (reflectMask_reflectMask m))
    _ _ (fun _ => rfl)

/-- Reflections in a mask preserve the uniform measure. -/
theorem E_comp_reflectMask (m : ι → Bool) (g : (ι → Bool) → ℝ) :
    E (fun x => g (reflectMask m x)) = E g := by
  unfold E
  rw [sum_comp_reflectMask]

/-- The map `x ↦ -x` preserves the uniform measure. -/
theorem E_comp_not (g : (ι → Bool) → ℝ) : E (fun x => g (fun i => !x i)) = E g := by
  rw [← E_comp_reflectMask (fun _ => true) g]
  congr 1
  funext x
  congr 1
  funext i
  simp [reflectMask]

theorem kfac_xor (ρ : ℝ) (a b c : Bool) : kfac ρ (xor a c) (xor b c) = kfac ρ a b := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Reflections commute with `T`. -/
theorem T_comp_reflectMask (ρ : ℝ) (m : ι → Bool) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    T ρ (fun y => f (reflectMask m y)) x = T ρ f (reflectMask m x) := by
  unfold T
  refine Eq.trans ?_ (sum_comp_reflectMask m _)
  refine Finset.sum_congr rfl fun y _ => ?_
  dsimp only
  congr 1
  exact Finset.prod_congr rfl fun i _ => (kfac_xor ρ (x i) (y i) (m i)).symm

/-! ## Walsh expansion -/

omit [Fintype ι] [DecidableEq ι] in
theorem chi_empty (x : ι → Bool) : chi ∅ x = 1 := by
  simp [chi]

omit [Fintype ι] [DecidableEq ι] in
theorem chi_singleton (i : ι) (x : ι → Bool) : chi {i} x = sgn (x i) := by
  simp [chi]

theorem sgn_eq_or (b : Bool) : sgn b = 1 ∨ sgn b = -1 := by
  cases b <;> simp [sgn]

/-- `χ_S` as a product over all coordinates. -/
theorem chi_eq_prod_univ (S : Finset ι) (x : ι → Bool) :
    chi S x = ∏ i, (if i ∈ S then sgn (x i) else 1) := by
  rw [Finset.prod_ite_mem, Finset.univ_inter, chi]

/-- `Σ_x χ_S(x) χ_U(x) = 2^n [S = U]`. -/
theorem sum_chi_mul_chi (S U : Finset ι) :
    ∑ x : ι → Bool, chi S x * chi U x = if S = U then 2 ^ Fintype.card ι else 0 := by
  have h : ∀ x : ι → Bool, chi S x * chi U x =
      ∏ i, ((if i ∈ S then sgn (x i) else 1) * (if i ∈ U then sgn (x i) else 1)) := by
    intro x
    rw [chi_eq_prod_univ, chi_eq_prod_univ, Finset.prod_mul_distrib]
  have h2 := Fintype.prod_sum
    (fun (i : ι) (b : Bool) => (if i ∈ S then sgn b else 1) * (if i ∈ U then sgn b else 1))
  simp only [h]
  rw [← h2]
  have hcoord : ∀ i, ∑ b : Bool, (if i ∈ S then sgn b else 1) * (if i ∈ U then sgn b else 1) =
      if (i ∈ S ↔ i ∈ U) then 2 else 0 := by
    intro i
    by_cases hS : i ∈ S <;> by_cases hU : i ∈ U <;> norm_num [hS, hU, Fintype.sum_bool, sgn]
  simp only [hcoord]
  split_ifs with hSU
  · subst hSU
    simp
  · obtain ⟨i, hi⟩ : ∃ i, ¬(i ∈ S ↔ i ∈ U) :=
      not_forall.mp fun h => hSU (Finset.ext h)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- Orthonormality: `E[χ_S χ_T] = [S = T]`. -/
theorem E_chi_mul_chi (S U : Finset ι) :
    E (fun x => chi S x * chi U x) = if S = U then 1 else 0 := by
  unfold E
  rw [sum_chi_mul_chi]
  split_ifs
  · exact div_self (pow_ne_zero _ two_ne_zero)
  · exact zero_div _

/-- `f̂` of a character. -/
theorem fc_chi (S U : Finset ι) : fc (chi S) U = if S = U then 1 else 0 :=
  E_chi_mul_chi S U

theorem kfac_eq (ρ : ℝ) (a b : Bool) : kfac ρ a b = (1 + ρ * (sgn a * sgn b)) / 2 := by
  cases a <;> cases b <;> norm_num [kfac, sgn] <;> ring

omit [DecidableEq ι] in
/-- Walsh expansion of the noise kernel:
`∏_i kfac ρ (x i) (y i) = 2^{-n} Σ_S ρ^{|S|} χ_S(x) χ_S(y)`. -/
theorem kernel_expand (ρ : ℝ) (x y : ι → Bool) :
    ∏ i, kfac ρ (x i) (y i) =
      (∑ S : Finset ι, ρ ^ S.card * chi S x * chi S y) / 2 ^ Fintype.card ι := by
  simp only [kfac_eq]
  rw [Finset.prod_div_distrib, Finset.prod_one_add, Finset.powerset_univ]
  congr 1
  · refine Finset.sum_congr rfl fun S _ => ?_
    simp only [chi, Finset.prod_mul_distrib, Finset.prod_const]
    ring
  · rw [Finset.prod_const, Finset.card_univ]

/-- Fourier formula for the noise operator: `T_ρ f = Σ_S ρ^{|S|} f̂(S) χ_S`. -/
theorem T_eq_sum_fc (ρ : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    T ρ f x = ∑ S : Finset ι, ρ ^ S.card * fc f S * chi S x := by
  simp only [T, kernel_expand, fc, E, Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun y _ => ?_
  ring

omit [DecidableEq ι] in
/-- At `ρ = 1` the kernel is the indicator of the diagonal. -/
theorem kernel_one (x y : ι → Bool) : ∏ i, kfac 1 (x i) (y i) = if x = y then 1 else 0 := by
  split_ifs with h
  · subst h
    norm_num [kfac]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [kfac, hi])

/-- `T_1` is the identity. -/
theorem T_one (f : (ι → Bool) → ℝ) (x : ι → Bool) : T 1 f x = f x := by
  simp [T, kernel_one]

/-- The Walsh expansion `f = Σ_S f̂(S) χ_S`. -/
theorem fourier_expansion (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    f x = ∑ S : Finset ι, fc f S * chi S x := by
  calc f x = T 1 f x := (T_one f x).symm
    _ = ∑ S : Finset ι, 1 ^ S.card * fc f S * chi S x := T_eq_sum_fc 1 f x
    _ = ∑ S : Finset ι, fc f S * chi S x := by simp

/-- Plancherel: `E[f g] = Σ_S f̂(S) ĝ(S)`. -/
theorem plancherel (f g : (ι → Bool) → ℝ) :
    E (fun x => f x * g x) = ∑ S : Finset ι, fc f S * fc g S := by
  have h : (fun x => f x * g x) = fun x => ∑ S : Finset ι, fc f S * (g x * chi S x) := by
    funext x
    conv_lhs => rw [fourier_expansion f x]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun S _ => by ring
  rw [h, E_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [E_smul]
  rfl

/-- `T_ρ χ_S = ρ^{|S|} χ_S`. -/
theorem T_chi (ρ : ℝ) (S : Finset ι) (x : ι → Bool) : T ρ (chi S) x = ρ ^ S.card * chi S x := by
  rw [T_eq_sum_fc]
  simp [fc_chi]

/-- `(T_ρ f)^(S) = ρ^{|S|} f̂(S)`. -/
theorem fc_T (ρ : ℝ) (f : (ι → Bool) → ℝ) (S : Finset ι) : fc (T ρ f) S = ρ ^ S.card * fc f S := by
  have h : (fun x => T ρ f x * chi S x) =
      fun x => ∑ U : Finset ι, ρ ^ U.card * fc f U * (chi U x * chi S x) := by
    funext x
    rw [T_eq_sum_fc, Finset.sum_mul]
    exact Finset.sum_congr rfl fun U _ => by ring
  show E (fun x => T ρ f x * chi S x) = _
  rw [h, E_sum]
  simp only [E_smul, E_chi_mul_chi]
  simp

/-- `f̂(∅) = E f`. -/
theorem fc_empty (f : (ι → Bool) → ℝ) : fc f ∅ = E f := by
  simp [fc, chi]

/-- For Boolean `f`, `Σ_S f̂(S)² = 1`. -/
theorem sum_fc_sq_of_isBoolean {f : (ι → Bool) → ℝ} (hf : IsBoolean f) :
    ∑ S : Finset ι, fc f S ^ 2 = 1 := by
  have h1 : (fun x => f x * f x) = fun _ => (1 : ℝ) := by
    funext x
    rcases hf x with h | h <;> rw [h] <;> norm_num
  have := plancherel f f
  rw [h1, E_const] at this
  simp only [sq]
  exact this.symm

/-- For bounded `f`, `Σ_S f̂(S)² ≤ 1`. -/
theorem sum_fc_sq_le_one_of_isBounded {f : (ι → Bool) → ℝ} (hf : IsBounded f) :
    ∑ S : Finset ι, fc f S ^ 2 ≤ 1 := by
  have h1 : ∀ x, f x * f x ≤ 1 := by
    intro x
    have h := hf x
    rw [← abs_mul_abs_self]
    nlinarith [abs_nonneg (f x)]
  have h2 := plancherel f f
  simp only [sq, ← h2]
  calc E (fun x => f x * f x) ≤ E (fun _ => (1 : ℝ)) := E_mono h1
    _ = 1 := E_const 1

/-- `T_ρ` is injective for `ρ ≠ 0`. -/
theorem T_injective {ρ : ℝ} (hρ : ρ ≠ 0) {f g : (ι → Bool) → ℝ} (h : ∀ x, T ρ f x = T ρ g x) :
    f = g := by
  have hfg : ∀ S, fc f S = fc g S := by
    intro S
    have h1 : fc (T ρ f) S = fc (T ρ g) S := by
      have : T ρ f = T ρ g := funext h
      rw [this]
    rw [fc_T, fc_T] at h1
    exact mul_left_cancel₀ (pow_ne_zero _ hρ) h1
  funext x
  rw [fourier_expansion f x, fourier_expansion g x]
  exact Finset.sum_congr rfl fun S _ => by rw [hfg S]

/-! ## Dictators -/

/-- `T_ρ x_i = ρ x_i`. -/
theorem T_sgn (ρ : ℝ) (i : ι) (x : ι → Bool) : T ρ (fun y => sgn (y i)) x = ρ * sgn (x i) := by
  have h : (fun y : ι → Bool => sgn (y i)) = chi {i} := by
    funext y
    rw [chi_singleton]
  rw [h, T_chi, chi_singleton, Finset.card_singleton, pow_one]

/-- `E x_i = 0`. -/
theorem E_sgn (i : ι) : E (fun x : ι → Bool => sgn (x i)) = 0 := by
  have h := E_chi_mul_chi ({i} : Finset ι) ∅
  simp only [chi_singleton, chi_empty, mul_one] at h
  rw [h, if_neg (Finset.singleton_ne_empty i)]

/-- Dictators are Boolean and balanced. -/
theorem IsDictator.isBoolean_and_balanced {f : (ι → Bool) → ℝ} (hf : IsDictator f) :
    IsBoolean f ∧ E f = 0 := by
  obtain ⟨i, hi | hi⟩ := hf
  · have hfe : f = fun x => sgn (x i) := funext hi
    subst hfe
    exact ⟨fun x => sgn_eq_or (x i), E_sgn i⟩
  · have hfe : f = fun x => -sgn (x i) := funext hi
    subst hfe
    refine ⟨fun x => ?_, ?_⟩
    · rcases sgn_eq_or (x i) with h | h <;> simp [h]
    · have h1 : E (fun x : ι → Bool => -sgn (x i)) = E (fun x => (-1) * sgn (x i)) := by
        congr 1
        funext x
        ring
      rw [h1, E_smul, E_sgn, mul_zero]

/-- A Boolean function with `f̂({i}) = 1` is the dictator `x_i`. -/
theorem eq_sgn_of_fc_singleton_eq_one {f : (ι → Bool) → ℝ} (hf : IsBoolean f) {i : ι}
    (h : fc f {i} = 1) : ∀ x, f x = sgn (x i) := by
  have hle : ∀ x, f x * chi {i} x ≤ 1 := by
    intro x
    rw [chi_singleton]
    rcases hf x with h1 | h1 <;> rcases sgn_eq_or (x i) with h2 | h2 <;> rw [h1, h2] <;> norm_num
  intro x
  by_contra hne
  have hlt : f x * chi {i} x < 1 := by
    rw [chi_singleton]
    rcases hf x with h1 | h1 <;> rcases sgn_eq_or (x i) with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · rw [h1, h2]; norm_num
    · rw [h1, h2]; norm_num
    · exact absurd (h1.trans h2.symm) hne
  have h3 := E_lt_of_le_of_lt (g := fun _ => (1 : ℝ)) hle x hlt
  rw [E_const] at h3
  unfold fc at h
  linarith

end QStab

end

-- Source module: QStab.Analysis.DFun
section

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# The scalar functions `D`, `φ`, `ω` (blueprint F3, A6)

Contracts: elementary properties of `D(t) = √(1 + √(1 - t²))`, the series bounds for `φ = 1 - D/√2`
((M) Lemma 7.1), and the quadratic minorant of `ω(t) = √(1 + √(1 - t))` ((M) Lemma 7.7) with the numerical
constant `κ(1/16) ≤ 27/100` ((C) `scalar_checks.py`: `κ(1/16) < 0.262147831353`).

## Proof notes

* **Series bounds.** Instead of the binomial series we use the algebraic description of `w = φ(x)`:
  for `|x| ≤ 1` put `u = √(1 - x²)` and `v = D(x)/√2 = √((1+u)/2) = 1 - w`. Then `u = 2v² - 1` and
  `x² = 1 - u² = 4w(2-w)(1-w)² =: y(w)`, with `0 ≤ w ≤ 1 - 1/√2 < 3/10` (`phi_facts`).
  With `P(y) = c₁y + c₂y² + c₃y³` one has the polynomial identities
  `w - P(y(w)) = w⁴ R(w)` and `P(y(w)) + τ₃ y(w)³ - w = w³ (A(w) - 32√2 M(w))`, where
  `M = (2-w)³(1-w)⁶`, `A = (835/16) M - w R` and `τ₃ = 835/1024 - √2/2`. The lower bound is `R ≥ 0` on
  `[0, 3/10]`. For the upper bound, `A² - 2048 M² = (2(1-w)² - 1) Q(w)` with `2(1-w)² - 1 = u ≥ 0`, so
  `A ≥ 0` and `Q ≥ 0` on `[0, 3/10]` give `A ≥ 32√2 M`. The positivity of `R`, `A`, `Q` on `[0, 3/10]`
  is certified by their Bernstein expansions (all coefficients positive), checked by `ring`.
* **Quadratic minorant.** With `a = √(1-μ)`, `b = √(1-t)`, `A = √(1+a) = ω(μ)`, `B = √(1+b) = ω(t)`:
  `4aA (ω(t) - [ω(μ) + ω'(μ)(t-μ) - κ(t-μ)²]) = (A - B)² F` with
  `F = 4κ aA (A+B)²(a+b)² - (3A² + 2AB + B² - 2)`, and `F ≥ 0` for `a ≥ 121/125` (which follows from `μ ≤ 1/16`) and
  `κ = 27/100` (`omega_key_poly`; at `t = 1` the condition `F ≥ 0` is exactly `κ(μ) ≤ κ`).
-/

namespace QStab

open Real

/-! ## `D` -/

theorem D_neg (t : ℝ) : Spec.D (-t) = Spec.D t := by
  simp only [Spec.D, neg_sq]

theorem D_abs (t : ℝ) : Spec.D |t| = Spec.D t := by
  simp only [Spec.D, sq_abs]

theorem D_zero : Spec.D 0 = Real.sqrt 2 := by
  norm_num [Spec.D]

theorem D_nonneg (t : ℝ) : 0 ≤ Spec.D t := by
  exact Real.sqrt_nonneg _

theorem D_le_sqrt_two (t : ℝ) : Spec.D t ≤ Real.sqrt 2 := by
  unfold Spec.D
  apply Real.sqrt_le_sqrt
  have : Real.sqrt (1 - t ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]
    nlinarith [sq_nonneg t]
  linarith

/-- `D(t) < √2` for `0 < |t| ≤ 1`. -/
theorem D_lt_sqrt_two {t : ℝ} (h0 : 0 < |t|) (h1 : |t| ≤ 1) : Spec.D t < Real.sqrt 2 := by
  unfold Spec.D
  have ht2 : 0 < t ^ 2 := by rw [← sq_abs]; positivity
  have ht2' : 0 ≤ 1 - t ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
  apply Real.sqrt_lt_sqrt (by positivity)
  have : Real.sqrt (1 - t ^ 2) < 1 := by
    calc Real.sqrt (1 - t ^ 2) < Real.sqrt 1 := Real.sqrt_lt_sqrt ht2' (by linarith)
      _ = 1 := Real.sqrt_one
  linarith

/-- `D(t) = √((1+t)/2) + √((1-t)/2)` on `[-1, 1]`. -/
theorem D_eq_add_sqrt {t : ℝ} (h1 : |t| ≤ 1) :
    Spec.D t = Real.sqrt ((1 + t) / 2) + Real.sqrt ((1 - t) / 2) := by
  obtain ⟨hl, hr⟩ := abs_le.mp h1
  have ha : 0 ≤ (1 + t) / 2 := by linarith
  have hb : 0 ≤ (1 - t) / 2 := by linarith
  have hA := Real.sq_sqrt ha
  have hB := Real.sq_sqrt hb
  have hP : Real.sqrt ((1 + t) / 2) * Real.sqrt ((1 - t) / 2) = Real.sqrt (1 - t ^ 2) / 2 := by
    rw [← Real.sqrt_mul ha, show (1 + t) / 2 * ((1 - t) / 2) = (1 - t ^ 2) / 2 ^ 2 by ring,
      Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by norm_num)]
  unfold Spec.D
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
  linear_combination (-1 : ℝ) * hA + (-1 : ℝ) * hB + (-2 : ℝ) * hP

/-- `D` is strictly concave on `[-1, 1]`. -/
theorem D_strictConcaveOn : StrictConcaveOn ℝ (Set.Icc (-1) 1) Spec.D := by
  -- `t ↦ √((1 + c t)/2)` is strictly concave on `[-1, 1]` for `c = ±1` (`√` composed with an
  -- injective affine map), and `D` is the sum of the two on `[-1, 1]`.
  have key : ∀ c : ℝ, (c = 1 ∨ c = -1) →
      StrictConcaveOn ℝ (Set.Icc (-1) 1) (fun t : ℝ => Real.sqrt ((1 + c * t) / 2)) := by
    intro c hc
    refine ⟨convex_Icc _ _, ?_⟩
    intro x hx y hy hxy a b ha hb hab
    have hcx : 0 ≤ (1 + c * x) / 2 := by
      rcases hc with rfl | rfl <;> linarith [hx.1, hx.2]
    have hcy : 0 ≤ (1 + c * y) / 2 := by
      rcases hc with rfl | rfl <;> linarith [hy.1, hy.2]
    have hne : (1 + c * x) / 2 ≠ (1 + c * y) / 2 := by
      intro h
      apply hxy
      rcases hc with rfl | rfl <;> linarith
    have := Real.strictConcaveOn_sqrt.2 (Set.mem_Ici.2 hcx) (Set.mem_Ici.2 hcy) hne ha hb hab
    simp only [smul_eq_mul] at this ⊢
    have e : (1 + c * (a * x + b * y)) / 2 = a * ((1 + c * x) / 2) + b * ((1 + c * y) / 2) := by
      linear_combination (-1 / 2 : ℝ) * hab
    rw [e]
    exact this
  have h := (key 1 (Or.inl rfl)).add (key (-1) (Or.inr rfl))
  refine h.congr ?_
  intro t ht
  simp only [Pi.add_apply, one_mul, neg_one_mul, ← sub_eq_add_neg]
  exact (D_eq_add_sqrt (abs_le.mpr ⟨ht.1, ht.2⟩)).symm

/-- `D` is antitone on `[0, 1]`. -/
theorem D_antitoneOn : AntitoneOn Spec.D (Set.Icc 0 1) := by
  intro a ha b hb hab
  unfold Spec.D
  apply Real.sqrt_le_sqrt
  have : Real.sqrt (1 - b ^ 2) ≤ Real.sqrt (1 - a ^ 2) := by
    apply Real.sqrt_le_sqrt
    nlinarith [mul_nonneg (sub_nonneg.2 hab) (add_nonneg ha.1 hb.1)]
  linarith

/-- `D(x) = ω(x²)`. -/
theorem D_eq_omega_sq (x : ℝ) : Spec.D x = omega (x ^ 2) := by
  rfl

/-! ## Series bounds for `φ` ((M) Lemma 7.1) -/

/-- Algebraic description of `w = φ(x)` for `|x| ≤ 1`: `0 ≤ w ≤ 3/10`, `x² = 4w(2-w)(1-w)²`, and
`2(1-w)² - 1 = √(1 - x²) ≥ 0`. -/
private lemma phi_facts {x : ℝ} (hx : |x| ≤ 1) :
    0 ≤ phi x ∧ phi x ≤ 3 / 10 ∧ x ^ 2 = 4 * phi x * (2 - phi x) * (1 - phi x) ^ 2 ∧
      0 ≤ 2 * (1 - phi x) ^ 2 - 1 := by
  have hx2 : x ^ 2 ≤ 1 := by
    nlinarith [sq_abs x, abs_nonneg x]
  have hu0 : 0 ≤ Real.sqrt (1 - x ^ 2) := Real.sqrt_nonneg _
  have hu2 : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by linarith)
  have hu1 : Real.sqrt (1 - x ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]; nlinarith [sq_nonneg x]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hv0 : 0 ≤ Spec.D x / Real.sqrt 2 := by unfold Spec.D; positivity
  have hv2 : (Spec.D x / Real.sqrt 2) ^ 2 = (1 + Real.sqrt (1 - x ^ 2)) / 2 := by
    rw [div_pow, hs2]
    unfold Spec.D
    rw [Real.sq_sqrt (by positivity)]
  have hphi : phi x = 1 - Spec.D x / Real.sqrt 2 := rfl
  rw [hphi]
  generalize Real.sqrt (1 - x ^ 2) = u at hu0 hu2 hu1 hv2
  generalize Spec.D x / Real.sqrt 2 = v at hv0 hv2
  have hv1 : v ≤ 1 := by nlinarith
  have hv7 : 7 / 10 ≤ v := by nlinarith
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · have hu : u = 2 * v ^ 2 - 1 := by linarith
    subst hu
    linear_combination hu2
  · nlinarith

/-- `R(w) ≥ 0` on `[0, 3/10]`, where `w - P(y(w)) = w⁴ R(w)` (Bernstein expansion on `[0, 3/10]`). -/
private lemma phi_R_nonneg {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 3 / 10) :
    0 ≤ (429/8 : ℝ) - (1859/8 : ℝ) * w + (7657/16 : ℝ) * w ^ 2 - (1187/2 : ℝ) * w ^ 3 +
      (7613/16 : ℝ) * w ^ 4 - (1995/8 : ℝ) * w ^ 5 + (1323/16 : ℝ) * w ^ 6 - (63/4 : ℝ) * w ^ 7 +
      (21/16 : ℝ) * w ^ 8 := by
  have hb : 0 ≤ 3 / 10 - w := by linarith
  have key : (429/8 : ℝ) - (1859/8 : ℝ) * w + (7657/16 : ℝ) * w ^ 2 - (1187/2 : ℝ) * w ^ 3 +
      (7613/16 : ℝ) * w ^ 4 - (1995/8 : ℝ) * w ^ 5 + (1323/16 : ℝ) * w ^ 6 - (63/4 : ℝ) * w ^ 7 +
      (21/16 : ℝ) * w ^ 8 =
      (1787500000/2187 : ℝ) * (3/10 - w) ^ 8 +
      (11976250000/2187 : ℝ) * w * (3/10 - w) ^ 7 +
      (11739812500/729 : ℝ) * w ^ 2 * (3/10 - w) ^ 6 +
      (59381225000/2187 : ℝ) * w ^ 3 * (3/10 - w) ^ 5 +
      (62786781875/2187 : ℝ) * w ^ 4 * (3/10 - w) ^ 4 +
      (14211559375/729 : ℝ) * w ^ 5 * (3/10 - w) ^ 3 +
      (72629159725/8748 : ℝ) * w ^ 6 * (3/10 - w) ^ 2 +
      (4434308170/2187 : ℝ) * w ^ 7 * (3/10 - w) +
      (845253083/3888 : ℝ) * w ^ 8 := by ring
  rw [key]
  generalize 3 / 10 - w = z at hb ⊢
  positivity

/-- `A(w) ≥ 0` on `[0, 3/10]`, where `A = (835/16) M - w R` (Bernstein expansion on `[0, 3/10]`). -/
private lemma phi_A_nonneg {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 3 / 10) :
    0 ≤ (835/2 : ℝ) - (25479/8 : ℝ) * w + (21131/2 : ℝ) * w ^ 2 - (80613/4 : ℝ) * w ^ 3 +
      (24391 : ℝ) * w ^ 4 - (155359/8 : ℝ) * w ^ 5 + (10165 : ℝ) * w ^ 6 - (6741/2 : ℝ) * w ^ 7 +
      (642 : ℝ) * w ^ 8 - (107/2 : ℝ) * w ^ 9 := by
  have hb : 0 ≤ 3 / 10 - w := by linarith
  have key : (835/2 : ℝ) - (25479/8 : ℝ) * w + (21131/2 : ℝ) * w ^ 2 - (80613/4 : ℝ) * w ^ 3 +
      (24391 : ℝ) * w ^ 4 - (155359/8 : ℝ) * w ^ 5 + (10165 : ℝ) * w ^ 6 - (6741/2 : ℝ) * w ^ 7 +
      (642 : ℝ) * w ^ 8 - (107/2 : ℝ) * w ^ 9 =
      (417500000000/19683 : ℝ) * (3/10 - w) ^ 9 +
      (311337500000/2187 : ℝ) * w * (3/10 - w) ^ 8 +
      (308785000000/729 : ℝ) * w ^ 2 * (3/10 - w) ^ 7 +
      (4809725750000/6561 : ℝ) * w ^ 3 * (3/10 - w) ^ 6 +
      (1777848400000/2187 : ℝ) * w ^ 4 * (3/10 - w) ^ 5 +
      (436389961250/729 : ℝ) * w ^ 5 * (3/10 - w) ^ 4 +
      (1918996700000/6561 : ℝ) * w ^ 6 * (3/10 - w) ^ 3 +
      (199755744350/2187 : ℝ) * w ^ 7 * (3/10 - w) ^ 2 +
      (12041167960/729 : ℝ) * w ^ 8 * (3/10 - w) +
      (51771557959/39366 : ℝ) * w ^ 9 := by ring
  rw [key]
  generalize 3 / 10 - w = z at hb ⊢
  positivity

/-- `Q(w) ≥ 0` on `[0, 3/10]`, where `A² - 2048 M² = (2(1-w)² - 1) Q` (Bernstein expansion on
`[0, 3/10]`). -/
private lemma phi_Q_nonneg {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 3 / 10) :
    0 ≤ (172937/4 : ℝ) - (4162829/8 : ℝ) * w + (187959953/64 : ℝ) * w ^ 2 -
      (165205393/16 : ℝ) * w ^ 3 + (809882325/32 : ℝ) * w ^ 4 - (366729351/8 : ℝ) * w ^ 5 +
      (2029704625/32 : ℝ) * w ^ 6 - (136676881/2 : ℝ) * w ^ 7 + (57897459 : ℝ) * w ^ 8 -
      (154682901/4 : ℝ) * w ^ 9 + (1297945209/64 : ℝ) * w ^ 10 - (132123603/16 : ℝ) * w ^ 11 +
      (81844083/32 : ℝ) * w ^ 12 - (2328755/4 : ℝ) * w ^ 13 + (1468907/16 : ℝ) * w ^ 14 -
      (35827/4 : ℝ) * w ^ 15 + (3257/8 : ℝ) * w ^ 16 := by
  have hb : 0 ≤ 3 / 10 - w := by linarith
  have key : (172937/4 : ℝ) - (4162829/8 : ℝ) * w + (187959953/64 : ℝ) * w ^ 2 -
      (165205393/16 : ℝ) * w ^ 3 + (809882325/32 : ℝ) * w ^ 4 - (366729351/8 : ℝ) * w ^ 5 +
      (2029704625/32 : ℝ) * w ^ 6 - (136676881/2 : ℝ) * w ^ 7 + (57897459 : ℝ) * w ^ 8 -
      (154682901/4 : ℝ) * w ^ 9 + (1297945209/64 : ℝ) * w ^ 10 - (132123603/16 : ℝ) * w ^ 11 +
      (81844083/32 : ℝ) * w ^ 12 - (2328755/4 : ℝ) * w ^ 13 + (1468907/16 : ℝ) * w ^ 14 -
      (35827/4 : ℝ) * w ^ 15 + (3257/8 : ℝ) * w ^ 16 =
      (432342500000000000000/43046721 : ℝ) * (3/10 - w) ^ 16 +
      (5356419125000000000000/43046721 : ℝ) * w * (3/10 - w) ^ 15 +
      (10369457904687500000000/14348907 : ℝ) * w ^ 2 * (3/10 - w) ^ 14 +
      (112417182865000000000000/43046721 : ℝ) * w ^ 3 * (3/10 - w) ^ 13 +
      (282918735775468750000000/43046721 : ℝ) * w ^ 4 * (3/10 - w) ^ 12 +
      (175259530575237500000000/14348907 : ℝ) * w ^ 5 * (3/10 - w) ^ 11 +
      (746350443875220312500000/43046721 : ℝ) * w ^ 6 * (3/10 - w) ^ 10 +
      (825453214724892125000000/43046721 : ℝ) * w ^ 7 * (3/10 - w) ^ 9 +
      (79868616538645412500000/4782969 : ℝ) * w ^ 8 * (3/10 - w) ^ 8 +
      (494467699787564742500000/43046721 : ℝ) * w ^ 9 * (3/10 - w) ^ 7 +
      (267776585787323470015625/43046721 : ℝ) * w ^ 10 * (3/10 - w) ^ 6 +
      (37650600804518582862500/14348907 : ℝ) * w ^ 11 * (3/10 - w) ^ 5 +
      (72753261120075681408125/86093442 : ℝ) * w ^ 12 * (3/10 - w) ^ 4 +
      (8645750485199775287500/43046721 : ℝ) * w ^ 13 * (3/10 - w) ^ 3 +
      (1906581766625535079025/57395628 : ℝ) * w ^ 14 * (3/10 - w) ^ 2 +
      (147012786720223500815/43046721 : ℝ) * w ^ 15 * (3/10 - w) +
      (56612230175225945167/344373768 : ℝ) * w ^ 16 := by ring
  rw [key]
  generalize 3 / 10 - w = z at hb ⊢
  positivity

/-- From `A² - 2048 M² = m Q` with `A, m, Q ≥ 0`: `32 √2 M ≤ A`. -/
private lemma phi_sqrt_two_step {Ap Mp m Qp : ℝ} (hA : 0 ≤ Ap) (hm : 0 ≤ m) (hQ : 0 ≤ Qp)
    (hid : Ap ^ 2 - 2048 * Mp ^ 2 = m * Qp) : 32 * Real.sqrt 2 * Mp ≤ Ap := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq : (32 * Real.sqrt 2 * Mp) ^ 2 ≤ Ap ^ 2 := by
    have : (32 * Real.sqrt 2 * Mp) ^ 2 = 2048 * Mp ^ 2 := by
      rw [mul_pow, mul_pow, hs2]; ring
    rw [this]
    nlinarith [mul_nonneg hm hQ]
  exact le_of_sq_le_sq hsq hA

/-- `τ₃ = 835/1024 - √2/2`. -/
theorem tau3_eq_sqrt_two : tau3 = 835 / 1024 - Real.sqrt 2 / 2 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 2 := by positivity
  have h12 : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
    rw [div_eq_div_iff hs0.ne' two_ne_zero]
    nlinarith [hs2]
  unfold tau3
  rw [h12]
  simp only [c1, c2, c3]
  push_cast
  ring

/-- Lower bound by the first three (positive) terms of the series `φ(x) = Σ_k c_k x^{2k}`. -/
theorem phi_ge_partial {x : ℝ} (hx : |x| ≤ 1) :
    (c1 : ℝ) * x ^ 2 + c2 * x ^ 4 + c3 * x ^ 6 ≤ phi x := by
  obtain ⟨hw0, hw1, hxw, -⟩ := phi_facts hx
  have hR := phi_R_nonneg hw0 hw1
  have h4 : x ^ 4 = (x ^ 2) ^ 2 := by ring
  have h6 : x ^ 6 = (x ^ 2) ^ 3 := by ring
  rw [h4, h6, hxw]
  generalize phi x = w at hw0 hw1 hR ⊢
  simp only [c1, c2, c3]
  push_cast
  -- `w - P(y(w)) = w⁴ R(w)`
  linear_combination mul_nonneg (pow_nonneg hw0 4) hR

/-- Upper bound with the tail `Σ_{k ≥ 4} c_k x^{2k} ≤ τ₃ x⁶`. -/
theorem phi_le_partial_add_tail {x : ℝ} (hx : |x| ≤ 1) :
    phi x ≤ (c1 : ℝ) * x ^ 2 + c2 * x ^ 4 + c3 * x ^ 6 + tau3 * x ^ 6 := by
  obtain ⟨hw0, hw1, hxw, hm⟩ := phi_facts hx
  have hA := phi_A_nonneg hw0 hw1
  have hQ := phi_Q_nonneg hw0 hw1
  have h4 : x ^ 4 = (x ^ 2) ^ 2 := by ring
  have h6 : x ^ 6 = (x ^ 2) ^ 3 := by ring
  rw [h4, h6, hxw, tau3_eq_sqrt_two]
  generalize phi x = w at hw0 hw1 hA hQ hm ⊢
  simp only [c1, c2, c3]
  push_cast
  have hK := phi_sqrt_two_step (Mp := (2 - w) ^ 3 * (1 - w) ^ 6) hA hm hQ (by ring)
  -- `P(y(w)) + τ₃ y(w)³ - w = w³ (A(w) - 32√2 M(w))`
  linear_combination mul_nonneg (pow_nonneg hw0 3) (sub_nonneg.2 hK)

/-- `0 ≤ τ₃ ≤ tauU`. -/
theorem tau3_nonneg_le_tauU : 0 ≤ tau3 ∧ tau3 ≤ tauU := by
  have hlo : (14142135 / 10 ^ 7 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hhi : Real.sqrt 2 ≤ 835 / 512 := by
    rw [Real.sqrt_le_iff]; constructor <;> norm_num
  rw [tau3_eq_sqrt_two]
  constructor
  · linarith
  · simp only [tauU, c1, c2, c3]
    push_cast
    linarith

/-! ## The quadratic minorant of `ω` ((M) Lemma 7.7) -/

/-- `ω` decreases with slope at least `1/(4√2)`: for `0 ≤ μ ≤ ν ≤ 1`, `ω(μ) - ω(ν) ≥ (ν - μ)/(4√2)`. -/
theorem omega_sub_ge {μ ν : ℝ} (hμ : 0 ≤ μ) (hμν : μ ≤ ν) (hν : ν ≤ 1) :
    (ν - μ) / (4 * Real.sqrt 2) ≤ omega μ - omega ν := by
  -- With `a = √(1-μ) ≥ b = √(1-ν)`, `A = √(1+a)`, `B = √(1+b)`:
  -- `ν - μ = (A - B)(A + B)(a + b)` and `(A + B)(a + b) ≤ 2√2 · 2`.
  unfold omega
  have ha2 : Real.sqrt (1 - μ) ^ 2 = 1 - μ := Real.sq_sqrt (by linarith)
  have hb2 : Real.sqrt (1 - ν) ^ 2 = 1 - ν := Real.sq_sqrt (by linarith)
  have ha0 : 0 ≤ Real.sqrt (1 - μ) := Real.sqrt_nonneg _
  have hb0 : 0 ≤ Real.sqrt (1 - ν) := Real.sqrt_nonneg _
  have hba : Real.sqrt (1 - ν) ≤ Real.sqrt (1 - μ) := Real.sqrt_le_sqrt (by linarith)
  have ha1 : Real.sqrt (1 - μ) ≤ 1 := by rw [Real.sqrt_le_one]; linarith
  generalize Real.sqrt (1 - μ) = a at *
  generalize Real.sqrt (1 - ν) = b at *
  have hA2 : Real.sqrt (1 + a) ^ 2 = 1 + a := Real.sq_sqrt (by linarith)
  have hB2 : Real.sqrt (1 + b) ^ 2 = 1 + b := Real.sq_sqrt (by linarith)
  have hA0 : 0 ≤ Real.sqrt (1 + a) := Real.sqrt_nonneg _
  have hB0 : 0 ≤ Real.sqrt (1 + b) := Real.sqrt_nonneg _
  have hBA : Real.sqrt (1 + b) ≤ Real.sqrt (1 + a) := Real.sqrt_le_sqrt (by linarith)
  have hAs : Real.sqrt (1 + a) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by linarith)
  have hs0 : 0 < Real.sqrt 2 := by positivity
  generalize Real.sqrt (1 + a) = A at *
  generalize Real.sqrt (1 + b) = B at *
  rw [div_le_iff₀ (by positivity)]
  have hdiff : ν - μ = (A - B) * ((A + B) * (a + b)) := by
    have e1 : ν - μ = a ^ 2 - b ^ 2 := by linarith
    have e2 : a = A ^ 2 - 1 := by linarith
    have e3 : b = B ^ 2 - 1 := by linarith
    rw [e1, e2, e3]; ring
  rw [hdiff]
  have h1 : (A + B) * (a + b) ≤ 4 * Real.sqrt 2 := by
    have hAB : A + B ≤ 2 * Real.sqrt 2 := by linarith
    have hab : a + b ≤ 2 := by linarith
    calc (A + B) * (a + b) ≤ (2 * Real.sqrt 2) * (a + b) :=
          mul_le_mul_of_nonneg_right hAB (by linarith)
      _ ≤ (2 * Real.sqrt 2) * 2 := mul_le_mul_of_nonneg_left hab (by positivity)
      _ = 4 * Real.sqrt 2 := by ring
  exact mul_le_mul_of_nonneg_left h1 (by linarith)

/-- The key polynomial inequality behind the quadratic minorant: with `a ≥ 121/125`, `b = B² - 1 ≥ 0`,
`A ≥ 7/5`, `4κ a A (A+B)² (a+b)² ≥ 3A² + 2AB + B² - 2` for `κ = 27/100`. -/
private lemma omega_key_poly {a b A B : ℝ} (ha_low : 121 / 125 ≤ a) (hb0 : 0 ≤ b)
    (hA0 : 0 ≤ A) (hA_low : 7 / 5 ≤ A) (hB1 : 1 ≤ B) (eb : b = B ^ 2 - 1) :
    0 ≤ 4 * (27 / 100) * a * A * (A + B) ^ 2 * (a + b) ^ 2 - (3 * A ^ 2 + 2 * A * B + B ^ 2 - 2) := by
  have ha0 : 0 ≤ a := by linarith
  have ha3 : (121 / 125 : ℝ) ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ (by norm_num) ha_low 3
  have ha2 : (121 / 125 : ℝ) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by norm_num) ha_low 2
  -- first bracket: the `t = 1` endpoint, i.e. `κ(μ) ≤ 27/100`
  have k1 : 0 ≤ 4 * (27 / 100) * a ^ 3 * A * (A + 1) - (3 * A - 1) := by
    have h := mul_le_mul_of_nonneg_right ha3 (by positivity : (0 : ℝ) ≤ 4 * (27 / 100) * A * (A + 1))
    nlinarith [mul_nonneg (sub_nonneg.2 hA_low) (sub_nonneg.2 hA_low)]
  -- second bracket
  have k2 : 0 ≤ 4 * (27 / 100) * a ^ 3 * A * (2 * A + B + 1) - 2 * A := by
    have h1 : (24 / 5 : ℝ) ≤ 2 * A + B + 1 := by linarith
    have h2 : (121 / 125 : ℝ) ^ 3 * (24 / 5) ≤ a ^ 3 * (2 * A + B + 1) :=
      mul_le_mul ha3 h1 (by norm_num) (by positivity)
    have h3 : 0 ≤ 4 * (27 / 100) * (a ^ 3 * (2 * A + B + 1)) - 2 := by nlinarith
    have h4 := mul_nonneg hA0 h3
    linarith
  -- third bracket
  have k3 : 0 ≤ 8 * (27 / 100) * a ^ 2 * A * (A + B) ^ 2 - 1 := by
    have hAB : (12 / 5 : ℝ) ≤ A + B := by linarith
    have hAB2 : (12 / 5 : ℝ) ^ 2 ≤ (A + B) ^ 2 := pow_le_pow_left₀ (by norm_num) hAB 2
    have h1 : (121 / 125 : ℝ) ^ 2 * (7 / 5) ≤ a ^ 2 * A :=
      mul_le_mul ha2 hA_low (by norm_num) (by positivity)
    have h2 : (121 / 125 : ℝ) ^ 2 * (7 / 5) * (12 / 5) ^ 2 ≤ a ^ 2 * A * (A + B) ^ 2 :=
      mul_le_mul h1 hAB2 (by norm_num) (by positivity)
    nlinarith
  have dec : 4 * (27 / 100) * a * A * (A + B) ^ 2 * (a + b) ^ 2 - (3 * A ^ 2 + 2 * A * B + B ^ 2 - 2) =
      (A + 1) * (4 * (27 / 100) * a ^ 3 * A * (A + 1) - (3 * A - 1)) +
      (B - 1) * (4 * (27 / 100) * a ^ 3 * A * (2 * A + B + 1) - 2 * A) +
      b * (8 * (27 / 100) * a ^ 2 * A * (A + B) ^ 2 - 1) +
      4 * (27 / 100) * a * A * (A + B) ^ 2 * b ^ 2 := by
    rw [eb]; ring
  rw [dec]
  have t1 := mul_nonneg (by linarith : (0 : ℝ) ≤ A + 1) k1
  have t2 := mul_nonneg (by linarith : (0 : ℝ) ≤ B - 1) k2
  have t3 := mul_nonneg hb0 k3
  have t4 : 0 ≤ 4 * (27 / 100) * a * A * (A + B) ^ 2 * b ^ 2 := by positivity
  linarith

/-- The quadratic minorant with `κ(1/16) ≤ 27/100`: for `0 ≤ μ ≤ 1/16` and `0 ≤ t ≤ 1`,
`ω(t) ≥ ω(μ) + ω'(μ)(t - μ) - (27/100)(t - μ)²`. -/
theorem omega_quadratic_minorant {μ t : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1 / 16) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    omega μ + omegaDeriv μ * (t - μ) - 27 / 100 * (t - μ) ^ 2 ≤ omega t := by
  -- (`0 ≤ μ` and `0 ≤ t` are not needed by the argument below.)
  have _hnn := And.intro hμ0 ht0
  unfold omega omegaDeriv
  have ha2 : Real.sqrt (1 - μ) ^ 2 = 1 - μ := Real.sq_sqrt (by linarith)
  have hb2 : Real.sqrt (1 - t) ^ 2 = 1 - t := Real.sq_sqrt (by linarith)
  have hb0 : 0 ≤ Real.sqrt (1 - t) := Real.sqrt_nonneg _
  have ha_low : 121 / 125 ≤ Real.sqrt (1 - μ) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  generalize Real.sqrt (1 - μ) = a at *
  generalize Real.sqrt (1 - t) = b at *
  have hA2 : Real.sqrt (1 + a) ^ 2 = 1 + a := Real.sq_sqrt (by linarith)
  have hB2 : Real.sqrt (1 + b) ^ 2 = 1 + b := Real.sq_sqrt (by linarith)
  have hA0 : 0 ≤ Real.sqrt (1 + a) := Real.sqrt_nonneg _
  have hB0 : 0 ≤ Real.sqrt (1 + b) := Real.sqrt_nonneg _
  generalize Real.sqrt (1 + a) = A at *
  generalize Real.sqrt (1 + b) = B at *
  have hA_low : 7 / 5 ≤ A := by nlinarith
  have hB1 : 1 ≤ B := by nlinarith
  have ea : a = A ^ 2 - 1 := by linarith
  have eb : b = B ^ 2 - 1 := by linarith
  have hF := omega_key_poly ha_low hb0 hA0 hA_low hB1 eb
  have htm : t - μ = a ^ 2 - b ^ 2 := by linarith
  rw [htm]
  have hpos : 0 < 4 * a * A := by
    have : 0 < a := by linarith
    have : 0 < A := by linarith
    positivity
  -- `4aA (ω(t) - minorant) = (A - B)² F`
  have key : 4 * a * A * (B - (A + -1 / (4 * a * A) * (a ^ 2 - b ^ 2) -
      27 / 100 * (a ^ 2 - b ^ 2) ^ 2)) =
      (A - B) ^ 2 * (4 * (27 / 100) * a * A * (A + B) ^ 2 * (a + b) ^ 2 -
        (3 * A ^ 2 + 2 * A * B + B ^ 2 - 2)) := by
    field_simp
    rw [ea, eb]
    ring
  have h := mul_nonneg (sq_nonneg (A - B)) hF
  rw [← key] at h
  have h' := nonneg_of_mul_nonneg_right h hpos
  linarith

end QStab

end

-- Source module: QStab.Stage1.Hull
section

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# From Boolean to bounded inputs ((C) Lemma `hull`; blueprint A9)

A balanced `[-1,1]`-valued function on a nonempty cube is reduced to balanced Boolean functions: if `f` has two
coordinates with values in `(-1, 1)`, move along `e_x - e_y`; `t ↦ E D(T_ρ (f + t(e_x - e_y)))` is concave
(strictly if `ρ ≠ 0`, since `T_ρ` is injective and `D` strictly concave), so one endpoint, which has fewer
fractional values, is no larger. A balanced function with exactly one fractional value does not exist
(parity of `Σ_x f x` when `2^n` is even). Induction on the number of fractional values.
-/

namespace QStab

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-!
## Proof plan

* `Hull.fracPts f` is the finset of points `x` with `|f x| < 1`. A bounded `f` with no fractional point is
  Boolean (`Hull.isBoolean_of_fracPts_eq_empty`).
* Parity (`Hull.card_fracPts_ne_one`): if `x₀` is the only fractional point of a balanced bounded `f`, then all
  other `2^n - 1` values are `±1`, so `f x₀ = 2^n - 1 - 2c` (`c` = number of `+1` values) is an odd integer, which
  contradicts `|f x₀| < 1`.
* Splitting (`Hull.exists_split`): for two fractional points `x ≠ y`, `f_t = f + t (1_x - 1_y)` is balanced and
  bounded for `t ∈ [t₋, t₊]`, `t₋ = max(-1 - f x, f y - 1) < 0 < t₊ = min(1 - f x, 1 + f y)`; at each endpoint
  `x` or `y` takes a value `±1`, so `f_{t±}` have strictly fewer fractional points, and
  `f = a f_{t₋} + b f_{t₊}` with `a = t₊/(t₊ - t₋)`, `b = -t₋/(t₊ - t₋)`.
* Concavity (`Hull.E_D_comb`, `Hull.E_D_comb_strict`): `T_ρ` is linear and maps bounded functions to
  `[-1,1]`-valued ones, and `D` is (strictly) concave on `[-1,1]`; for `ρ ≠ 0` and `f₁ ≠ f₂`, `T_ρ f₁ ≠ T_ρ f₂`
  (`T_injective`), which gives a point of strict inequality.
* `hull_ineq` by induction on the number of fractional points; `hull_strict` by one splitting step, using
  `hull_ineq` at the two endpoints and strict concavity.
-/

namespace Hull

/-- The fractional points of `f`: those `x` with `|f x| < 1`. -/
noncomputable def fracPts (f : (ι → Bool) → ℝ) : Finset (ι → Bool) :=
  Finset.univ.filter (fun x => |f x| < 1)

theorem mem_fracPts {f : (ι → Bool) → ℝ} {x : ι → Bool} : x ∈ fracPts f ↔ |f x| < 1 := by
  simp [fracPts]

/-- A bounded function without fractional points is Boolean. -/
theorem isBoolean_of_fracPts_eq_empty {f : (ι → Bool) → ℝ} (hf : IsBounded f) (h : fracPts f = ∅) :
    IsBoolean f := by
  intro x
  have hx : x ∉ fracPts f := by rw [h]; exact Finset.notMem_empty x
  rw [mem_fracPts, not_lt] at hx
  exact (abs_eq zero_le_one).mp (le_antisymm (hf x) hx)

/-- `Σ_x f x = 0` for balanced `f`. -/
theorem sum_eq_zero_of_E_eq_zero {f : (ι → Bool) → ℝ} (hbal : E f = 0) : ∑ x, f x = 0 := by
  unfold E at hbal
  rcases div_eq_zero_iff.mp hbal with h | h
  · exact h
  · exact absurd h (by positivity)

/-- Parity: a balanced bounded function on a nonempty cube cannot have exactly one fractional point. -/
theorem card_fracPts_ne_one [Nonempty ι] {f : (ι → Bool) → ℝ} (hf : IsBounded f) (hbal : E f = 0) :
    (fracPts f).card ≠ 1 := by
  intro h1
  obtain ⟨x0, hx0⟩ := Finset.card_eq_one.mp h1
  have hx0f : |f x0| < 1 := mem_fracPts.mp (by rw [hx0]; exact Finset.mem_singleton_self x0)
  have hpm : ∀ z, z ≠ x0 → f z = 1 ∨ f z = -1 := by
    intro z hz
    have hz' : z ∉ fracPts f := by rw [hx0]; simpa using hz
    rw [mem_fracPts, not_lt] at hz'
    exact (abs_eq zero_le_one).mp (le_antisymm (hf z) hz')
  have hsum := sum_eq_zero_of_E_eq_zero hbal
  set s := (Finset.univ : Finset (ι → Bool)).erase x0 with hs_def
  -- every value off `x₀` is `2 [f z = 1] - 1`
  have hrest : ∑ z ∈ s, f z = ∑ z ∈ s, (2 * (if f z = 1 then (1 : ℝ) else 0) - 1) := by
    apply Finset.sum_congr rfl
    intro z hz
    rcases hpm z (Finset.ne_of_mem_erase hz) with h | h
    · rw [h]; norm_num
    · rw [h]; norm_num
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const, nsmul_eq_mul,
    mul_one] at hrest
  have hcard : (s.card : ℝ) + 1 = 2 ^ Fintype.card ι := by
    have := Finset.card_erase_add_one (Finset.mem_univ x0) (s := (Finset.univ : Finset (ι → Bool)))
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool] at this
    rw [hs_def]
    exact_mod_cast this
  have htot := Finset.add_sum_erase (Finset.univ : Finset (ι → Bool)) f (Finset.mem_univ x0)
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card ι = m + 1 := Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  rw [hm, pow_succ] at hcard
  set c := (s.filter (fun z => f z = 1)).card
  -- `f x₀ = 2^{m+1} - 1 - 2c` is an odd integer
  have key : f x0 = 2 * 2 ^ m - 1 - 2 * (c : ℝ) := by linarith
  rcases Nat.lt_or_ge c (2 ^ m) with hc | hc
  · have : (c : ℝ) + 1 ≤ 2 ^ m := by exact_mod_cast hc
    have := (abs_lt.mp hx0f).2
    linarith
  · have : (2 : ℝ) ^ m ≤ c := by exact_mod_cast hc
    have := (abs_lt.mp hx0f).1
    linarith

/-! ### The perturbation `f + t (1_x - 1_y)` -/

/-- The perturbation `f + t (1_x - 1_y)`. -/
noncomputable def pert (f : (ι → Bool) → ℝ) (x y : ι → Bool) (t : ℝ) (z : ι → Bool) : ℝ :=
  f z + t * ((if z = x then 1 else 0) - (if z = y then 1 else 0))

omit [DecidableEq ι] in
theorem pert_x {f : (ι → Bool) → ℝ} {x y : ι → Bool} (hxy : x ≠ y) (t : ℝ) :
    pert f x y t x = f x + t := by
  simp [pert, hxy]

omit [DecidableEq ι] in
theorem pert_y {f : (ι → Bool) → ℝ} {x y : ι → Bool} (hxy : x ≠ y) (t : ℝ) :
    pert f x y t y = f y - t := by
  simp [pert, hxy.symm]
  ring

omit [DecidableEq ι] in
theorem pert_of_ne {f : (ι → Bool) → ℝ} {x y z : ι → Bool} (hzx : z ≠ x) (hzy : z ≠ y) (t : ℝ) :
    pert f x y t z = f z := by
  simp [pert, hzx, hzy]

theorem E_pert (f : (ι → Bool) → ℝ) (x y : ι → Bool) (t : ℝ) : E (pert f x y t) = E f := by
  unfold E pert
  congr 1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  simp

omit [DecidableEq ι] in
theorem isBounded_pert {f : (ι → Bool) → ℝ} (hf : IsBounded f) {x y : ι → Bool} (hxy : x ≠ y) {t : ℝ}
    (hx : |f x + t| ≤ 1) (hy : |f y - t| ≤ 1) : IsBounded (pert f x y t) := by
  intro z
  by_cases hzx : z = x
  · subst hzx; rw [pert_x hxy]; exact hx
  by_cases hzy : z = y
  · subst hzy; rw [pert_y hxy]; exact hy
  rw [pert_of_ne hzx hzy]; exact hf z

theorem fracPts_pert_subset {f : (ι → Bool) → ℝ} {x y : ι → Bool} (hx : x ∈ fracPts f)
    (hy : y ∈ fracPts f) (t : ℝ) : fracPts (pert f x y t) ⊆ fracPts f := by
  intro z hz
  by_cases hzx : z = x
  · rw [hzx]; exact hx
  by_cases hzy : z = y
  · rw [hzy]; exact hy
  rw [mem_fracPts, pert_of_ne hzx hzy] at hz
  exact mem_fracPts.mpr hz

theorem fracPts_pert_ssubset {f : (ι → Bool) → ℝ} {x y : ι → Bool} (hx : x ∈ fracPts f)
    (hy : y ∈ fracPts f) {t : ℝ} (h : ¬ |pert f x y t x| < 1 ∨ ¬ |pert f x y t y| < 1) :
    fracPts (pert f x y t) ⊂ fracPts f := by
  rw [Finset.ssubset_iff_of_subset (fracPts_pert_subset hx hy t)]
  rcases h with h | h
  · exact ⟨x, hx, fun hm => h (mem_fracPts.mp hm)⟩
  · exact ⟨y, hy, fun hm => h (mem_fracPts.mp hm)⟩

/-- A balanced bounded function with at least two fractional points is a proper convex combination of two
distinct balanced bounded functions with fewer fractional points. -/
theorem exists_split {f : (ι → Bool) → ℝ} (hf : IsBounded f) (hbal : E f = 0)
    (h2 : 1 < (fracPts f).card) :
    ∃ f₁ f₂ : (ι → Bool) → ℝ, IsBounded f₁ ∧ E f₁ = 0 ∧ fracPts f₁ ⊂ fracPts f ∧
      IsBounded f₂ ∧ E f₂ = 0 ∧ fracPts f₂ ⊂ fracPts f ∧ f₁ ≠ f₂ ∧
      ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a + b = 1 ∧ ∀ z, f z = a * f₁ z + b * f₂ z := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h2
  have hfx := abs_lt.mp (mem_fracPts.mp hx)
  have hfy := abs_lt.mp (mem_fracPts.mp hy)
  set tp := min (1 - f x) (1 + f y) with htp
  set tm := max (-1 - f x) (f y - 1) with htm
  have htp0 : 0 < tp := lt_min (by linarith) (by linarith)
  have htm0 : tm < 0 := max_lt (by linarith) (by linarith)
  have htp1 : tp ≤ 1 - f x := min_le_left _ _
  have htp2 : tp ≤ 1 + f y := min_le_right _ _
  have htm1 : -1 - f x ≤ tm := le_max_left _ _
  have htm2 : f y - 1 ≤ tm := le_max_right _ _
  refine ⟨pert f x y tm, pert f x y tp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isBounded_pert hf hxy (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_le.mpr ⟨by linarith, by linarith⟩)
  · rw [E_pert]; exact hbal
  · apply fracPts_pert_ssubset hx hy
    rw [pert_x hxy, pert_y hxy]
    rcases max_choice (-1 - f x) (f y - 1) with h | h
    · left; rw [← htm] at h; rw [h, show f x + (-1 - f x) = -1 by ring]; norm_num
    · right; rw [← htm] at h; rw [h, show f y - (f y - 1) = 1 by ring]; norm_num
  · exact isBounded_pert hf hxy (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_le.mpr ⟨by linarith, by linarith⟩)
  · rw [E_pert]; exact hbal
  · apply fracPts_pert_ssubset hx hy
    rw [pert_x hxy, pert_y hxy]
    rcases min_choice (1 - f x) (1 + f y) with h | h
    · left; rw [← htp] at h; rw [h, show f x + (1 - f x) = 1 by ring]; norm_num
    · right; rw [← htp] at h; rw [h, show f y - (1 + f y) = -1 by ring]; norm_num
  · intro heq
    have := congrFun heq x
    rw [pert_x hxy, pert_x hxy] at this
    linarith
  · have hd : 0 < tp - tm := by linarith
    refine ⟨tp / (tp - tm), -tm / (tp - tm), div_pos htp0 hd, div_pos (by linarith) hd, ?_, ?_⟩
    · field_simp
      ring
    · intro z
      have hab : tp / (tp - tm) + -tm / (tp - tm) = 1 := by field_simp; ring
      have hab0 : tp / (tp - tm) * tm + -tm / (tp - tm) * tp = 0 := by field_simp; ring
      simp only [pert]
      linear_combination (-f z) * hab -
        ((if z = x then (1 : ℝ) else 0) - (if z = y then (1 : ℝ) else 0)) * hab0

/-! ### Concavity of `g ↦ E D(T_ρ g)` on bounded functions -/

theorem T_comb (ρ : ℝ) (f₁ f₂ : (ι → Bool) → ℝ) (a b : ℝ) (x : ι → Bool) :
    T ρ (fun y => a * f₁ y + b * f₂ y) x = a * T ρ f₁ x + b * T ρ f₂ x := by
  rw [T_add, T_smul, T_smul]

theorem E_D_comb {ρ : ℝ} (hρ : |ρ| ≤ 1) {f₁ f₂ : (ι → Bool) → ℝ} (h₁ : IsBounded f₁)
    (h₂ : IsBounded f₂) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * E (fun x => Spec.D (T ρ f₁ x)) + b * E (fun x => Spec.D (T ρ f₂ x)) ≤
      E (fun x => Spec.D (T ρ (fun y => a * f₁ y + b * f₂ y) x)) := by
  rw [← E_smul, ← E_smul, ← E_add]
  apply E_mono
  intro x
  rw [T_comb]
  have hx1 : T ρ f₁ x ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (abs_T_le_one hρ h₁ x)
  have hx2 : T ρ f₂ x ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (abs_T_le_one hρ h₂ x)
  simpa only [smul_eq_mul] using D_strictConcaveOn.concaveOn.2 hx1 hx2 ha hb hab

theorem E_D_comb_strict {ρ : ℝ} (hρ : |ρ| ≤ 1) (hρ0 : ρ ≠ 0) {f₁ f₂ : (ι → Bool) → ℝ}
    (h₁ : IsBounded f₁) (h₂ : IsBounded f₂) (hne : f₁ ≠ f₂) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) :
    a * E (fun x => Spec.D (T ρ f₁ x)) + b * E (fun x => Spec.D (T ρ f₂ x)) <
      E (fun x => Spec.D (T ρ (fun y => a * f₁ y + b * f₂ y) x)) := by
  obtain ⟨x₀, hx₀⟩ : ∃ x, T ρ f₁ x ≠ T ρ f₂ x := by
    by_contra h
    exact hne (T_injective hρ0 fun x => not_not.mp (not_exists.mp h x))
  have hI : ∀ g : (ι → Bool) → ℝ, IsBounded g → ∀ x, T ρ g x ∈ Set.Icc (-1 : ℝ) 1 :=
    fun g hg x => abs_le.mp (abs_T_le_one hρ hg x)
  rw [← E_smul, ← E_smul, ← E_add]
  refine E_lt_of_le_of_lt (fun x => ?_) x₀ ?_
  · rw [T_comb]
    simpa only [smul_eq_mul] using
      D_strictConcaveOn.concaveOn.2 (hI f₁ h₁ x) (hI f₂ h₂ x) ha.le hb.le hab
  · rw [T_comb]
    simpa only [smul_eq_mul] using D_strictConcaveOn.2 (hI f₁ h₁ x₀) (hI f₂ h₂ x₀) hx₀ ha hb hab

/-! ### Induction on the number of fractional points -/

theorem ineq_aux [Nonempty ι] {ρ : ℝ} (hρ : |ρ| ≤ 1)
    (hBool : ∀ g : (ι → Bool) → ℝ, IsBoolean g → E g = 0 → Spec.D |ρ| ≤ E (fun x => Spec.D (T ρ g x))) :
    ∀ n : ℕ, ∀ f : (ι → Bool) → ℝ, IsBounded f → E f = 0 → (fracPts f).card ≤ n →
      Spec.D |ρ| ≤ E (fun x => Spec.D (T ρ f x)) := by
  intro n
  induction n with
  | zero =>
    intro f hf hbal hn
    exact hBool f (isBoolean_of_fracPts_eq_empty hf (Finset.card_eq_zero.mp (Nat.le_zero.mp hn))) hbal
  | succ n ih =>
    intro f hf hbal hn
    by_cases h1 : (fracPts f).card ≤ 1
    · have h0 : (fracPts f).card = 0 := by
        have := card_fracPts_ne_one hf hbal
        omega
      exact hBool f (isBoolean_of_fracPts_eq_empty hf (Finset.card_eq_zero.mp h0)) hbal
    · replace h1 : 1 < (fracPts f).card := not_le.mp h1
      obtain ⟨f₁, f₂, hf₁, hb₁, hs₁, hf₂, hb₂, hs₂, -, a, b, ha, hb, hab, hcomb⟩ :=
        exists_split hf hbal h1
      have e₁ := ih f₁ hf₁ hb₁ (by have := Finset.card_lt_card hs₁; omega)
      have e₂ := ih f₂ hf₂ hb₂ (by have := Finset.card_lt_card hs₂; omega)
      have hfeq : f = fun y => a * f₁ y + b * f₂ y := funext hcomb
      rw [hfeq]
      calc Spec.D |ρ| = a * Spec.D |ρ| + b * Spec.D |ρ| := by rw [← add_mul, hab, one_mul]
        _ ≤ a * E (fun x => Spec.D (T ρ f₁ x)) + b * E (fun x => Spec.D (T ρ f₂ x)) :=
          add_le_add (mul_le_mul_of_nonneg_left e₁ ha.le) (mul_le_mul_of_nonneg_left e₂ hb.le)
        _ ≤ _ := E_D_comb hρ hf₁ hf₂ ha.le hb.le hab

end Hull

/-- (C) Lemma `hull`, inequality: a lower bound `D(|ρ|)` for all balanced Boolean inputs extends to balanced
bounded inputs (nonempty index type, `|ρ| ≤ 1`). -/
theorem hull_ineq [Nonempty ι] {ρ : ℝ} (hρ : |ρ| ≤ 1)
    (hBool : ∀ g : (ι → Bool) → ℝ, IsBoolean g → E g = 0 → Spec.D |ρ| ≤ E (fun x => Spec.D (T ρ g x)))
    {f : (ι → Bool) → ℝ} (hf : IsBounded f) (hbal : E f = 0) :
    Spec.D |ρ| ≤ E (fun x => Spec.D (T ρ f x)) :=
  Hull.ineq_aux hρ hBool _ f hf hbal le_rfl

/-- (C) Lemma `hull`, strictness: for `ρ ≠ 0`, a non-Boolean balanced bounded input is strictly above the
bound. -/
theorem hull_strict [Nonempty ι] {ρ : ℝ} (hρ : |ρ| ≤ 1) (hρ0 : ρ ≠ 0)
    (hBool : ∀ g : (ι → Bool) → ℝ, IsBoolean g → E g = 0 → Spec.D |ρ| ≤ E (fun x => Spec.D (T ρ g x)))
    {f : (ι → Bool) → ℝ} (hf : IsBounded f) (hbal : E f = 0) (hnb : ¬ IsBoolean f) :
    Spec.D |ρ| < E (fun x => Spec.D (T ρ f x)) := by
  have h1 : 1 < (Hull.fracPts f).card := by
    have hne : (Hull.fracPts f).card ≠ 0 := fun h0 =>
      hnb (Hull.isBoolean_of_fracPts_eq_empty hf (Finset.card_eq_zero.mp h0))
    have := Hull.card_fracPts_ne_one hf hbal
    omega
  obtain ⟨f₁, f₂, hf₁, hb₁, -, hf₂, hb₂, -, hne, a, b, ha, hb, hab, hcomb⟩ :=
    Hull.exists_split hf hbal h1
  have e₁ := hull_ineq hρ hBool hf₁ hb₁
  have e₂ := hull_ineq hρ hBool hf₂ hb₂
  have hfeq : f = fun y => a * f₁ y + b * f₂ y := funext hcomb
  rw [hfeq]
  calc Spec.D |ρ| = a * Spec.D |ρ| + b * Spec.D |ρ| := by rw [← add_mul, hab, one_mul]
    _ ≤ a * E (fun x => Spec.D (T ρ f₁ x)) + b * E (fun x => Spec.D (T ρ f₂ x)) :=
      add_le_add (mul_le_mul_of_nonneg_left e₁ ha.le) (mul_le_mul_of_nonneg_left e₂ hb.le)
    _ < _ := Hull.E_D_comb_strict hρ hρ0 hf₁ hf₂ hne ha hb hab

end QStab

end

-- Source module: QStab.Stage2.Cont.Defs
section

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# Section 10 of (M) and extended continuation of (C): definitions

Definitions for the continuation argument on `[1/4, 27/50]` (`(M)` Section 10,
`refs/M/qstability_below_one_v6.txt` l. 3210–3940; `(C)` Subsection "Extended continuation",
`refs/check/corrections_and_improvements.tex` l. 490–592; certificate program
`refs/check/programs/continuation.py`).

All notation local to Section 10 is placed in the namespace `QStab.Cont` so that `Cont.phi`
(`φ = -D'` on `(-1, 1)`) does not clash with `QStab.phi` (`1 - D/√2` from Section 7).

## Contents
* Scalar functions `sigmaP`, `sigmaM`, `phi`, `dphi`, `ddphi`, `d3phi`, `dF`, `ddF`, `wFun`,
  `eFun`, `s0`, `sOf`, `J`, `Fsup`, `F`, `PhiF` (`(M)` Section 10.1, l. 3300–3412; `(C)` l. 518–532).
* Constants `xstar`, `beta`, `pi0`, `C0`, `k0`, `etaCont`, `y1Cont`, `wMain`, `wTail`,
  `rhoMin`, `rhoMax` (`(M)` l. 3548, 3637; `(C)` l. 494, 505).
* Per-`ρ` scalar quantities `M`, `dM`, `K`, `PhiM`, `dPhiM`, `pstar`, `dpstar`, `alpha`, `dalpha`,
  `lam`, `dlam`, `qlo`, `mubar`, `cbar0`, `cbar`, `t1`, `t2` (`(M)` l. 3401, 3629, 3755–3772).
* Two-variable functions `PhiHat`, `Theta`, `Theta1`, `Theta2`, `R`, `R1`, `R2`, `Z`, `Z1`, `Z2`,
  `lM`, `Gamma`, `Gamma1`, `Gamma2`, `P0`, `P01`, `varpi`, `Pbeta`, `Qw`, `Qw1`, `Qw2`, `Q`,
  `XiMinus`, `XiPlus`, `XiMinus1`, `XiPlus1`, and partial `ρ`-derivatives (`(M)` l. 3522–3692;
  `(C)` l. 536–551).
* Cube-level operators and central-band functionals `energy`, `numOp`, `dT`, `maxL1`, `H0`, `V0`,
  `spreadW`, `c0Spread`, `cSpread` (`(M)` l. 3291–3297, 3416–3418, 3584–3586, 3703–3711).
* `ScalarHyp ρ`: the scalar hypotheses at correlation `ρ` consumed by the central-band proof and
  established by the certificate (`(C)` Lemma `continuationcert`, l. 498–501).
-/

namespace QStab.Cont

open Finset Real

/-! ## Scalar functions (`(M)` Section 10.1, l. 3300–3412) -/

/-- `σ_+(x) = (1 + x) / 2` (`(M)` l. 3302). -/
noncomputable def sigmaP (x : ℝ) : ℝ := (1 + x) / 2

/-- `σ_-(x) = (1 - x) / 2` (`(M)` l. 3302). -/
noncomputable def sigmaM (x : ℝ) : ℝ := (1 - x) / 2

/-- `φ(x) = -D'(x) = (σ_-(x)^{-1/2} - σ_+(x)^{-1/2}) / 4` on `(-1, 1)` (`(M)` Lemma 10.2, l. 3306). -/
noncomputable def phi (x : ℝ) : ℝ :=
  (sigmaM x ^ (-(1 / 2 : ℝ)) - sigmaP x ^ (-(1 / 2 : ℝ))) / 4

/-- `φ'(x) = (σ_-(x)^{-3/2} + σ_+(x)^{-3/2}) / 16` on `(-1, 1)` (`(M)` Lemma 10.2, l. 3306). -/
noncomputable def dphi (x : ℝ) : ℝ :=
  (sigmaM x ^ (-(3 / 2 : ℝ)) + sigmaP x ^ (-(3 / 2 : ℝ))) / 16

/-- `φ''(x) = 3 (σ_-(x)^{-5/2} - σ_+(x)^{-5/2}) / 64` on `(-1, 1)` (`(M)` Lemma 10.2, l. 3310). -/
noncomputable def ddphi (x : ℝ) : ℝ :=
  3 * (sigmaM x ^ (-(5 / 2 : ℝ)) - sigmaP x ^ (-(5 / 2 : ℝ))) / 64

/-- `φ'''(x) = 15 (σ_-(x)^{-7/2} + σ_+(x)^{-7/2}) / 256` on `(-1, 1)` (`(M)` Lemma 10.2, l. 3312). -/
noncomputable def d3phi (x : ℝ) : ℝ :=
  15 * (sigmaM x ^ (-(7 / 2 : ℝ)) + sigmaP x ^ (-(7 / 2 : ℝ))) / 256

/-- `F'(x) = √(φ'(x))` on `(-1, 1)` (`(M)` Lemma 10.3(i), l. 3326). -/
noncomputable def dF (x : ℝ) : ℝ := Real.sqrt (dphi x)

/-- `F''(x) = φ''(x) / (2 F'(x))` on `(-1, 1)` (`(M)` l. 3537). -/
noncomputable def ddF (x : ℝ) : ℝ := ddphi x / (2 * dF x)

/-- `w(x) = 1 / F'(x) = (φ'(x))^{-1/2}` on `(-1, 1)` (`(M)` Lemma 10.4, l. 3376). -/
noncomputable def wFun (x : ℝ) : ℝ := 1 / dF x

/-- The desingularised integrand `e(s) = 2 √(1 + s^6 (1 - s^4)^{-3/2})` (`(M)` Lemma 10.3(ii), l. 3330). -/
noncomputable def eFun (s : ℝ) : ℝ :=
  2 * Real.sqrt (1 + s ^ 6 * (1 - s ^ 4) ^ (-(3 / 2 : ℝ)))

/-- The upper endpoint `s_0 = 2^{-1/4} = √(√(1/2))` (`(M)` Lemma 10.3(ii), l. 3333). -/
noncomputable def s0 : ℝ := Real.sqrt (Real.sqrt (1 / 2))

/-- The substitution `s(x) = ((1 - x) / 2)^{1/4} = √(√((1 - x) / 2))` (`(M)` Lemma 10.3(ii), l. 3330). -/
noncomputable def sOf (x : ℝ) : ℝ := Real.sqrt (Real.sqrt ((1 - x) / 2))

/-- The primitive `J(t) = ∫_0^t e(s) ds` (`(C)` l. 520). -/
noncomputable def J (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, eFun s

/-- The limit value `F(1) = J(2^{-1/4}) = ∫_0^{2^{-1/4}} e(s) ds` (`(M)` Lemma 10.3(ii), l. 3338; `(C)` l. 521). -/
noncomputable def Fsup : ℝ := J s0

/-- `F(x) = ∫_0^x √(φ'(z)) dz` on `(-1, 1)` (`(M)` l. 3324). -/
noncomputable def F (x : ℝ) : ℝ := ∫ z in (0 : ℝ)..x, dF z

/-- `Φ(F(x)^2) = x φ(x) - F(x)^2` (`(M)` (10.3), l. 3397, composed with `v = F(x)^2`). -/
noncomputable def PhiF (x : ℝ) : ℝ := x * phi x - F x ^ 2

/-! ## Constants (`(M)` l. 3548, 3637; `(C)` l. 494, 505) -/

/-- `x_* = 23/25` (`(M)` l. 3637; `(C)` l. 494). -/
def xstar : ℚ := 23 / 25

/-- `β = 2/5` (`(M)` l. 3637; `(C)` l. 494). -/
def beta : ℚ := 2 / 5

/-- `π_0 = 3/250` (`(M)` l. 3638; `(C)` l. 494). -/
def pi0 : ℚ := 3 / 250

/-- `C_0 = 1/5` (`(M)` l. 3638; `(C)` l. 495). -/
def C0 : ℚ := 1 / 5

/-- `k_0 = 11/25` (`(M)` l. 3638; `(C)` l. 495). -/
def k0 : ℚ := 11 / 25

/-- Window padding `η = 1/50` (`(C)` l. 505). -/
def etaCont : ℚ := 1 / 50

/-- Tail cutoff `y_1 = 199/200` (`(M)` l. 3548; `(C)` l. 505). -/
def y1Cont : ℚ := 199 / 200

/-- Main weight `ϖ = 1 + β = 7/5` on `[0, x_*)` (`(M)` l. 3641; `(C)` l. 512). -/
def wMain : ℚ := 7 / 5

/-- Tail weight `ϖ = (1 + 1/β) π_0 = 21/500` on `[x_*, 1]` (`(M)` l. 3641; `(C)` l. 513). -/
def wTail : ℚ := 21 / 500

/-- Lower endpoint `ρ_{\min} = 1/4` of the extended continuation (`(C)` l. 500). -/
def rhoMin : ℚ := 1 / 4

/-- Upper endpoint `ρ_0 = 27/50` of the continuation (`(M)` l. 3225; `(C)` l. 500). -/
def rhoMax : ℚ := 27 / 50

/-! ## Per-`ρ` scalar quantities (`(M)` Lemma 10.5, l. 3401, l. 3629, Prop. 10.10, l. 3755–3772) -/

/-- `M(ρ) = F(ρ)^2` (`(M)` Lemma 10.5, l. 3401). -/
noncomputable def M (ρ : ℝ) : ℝ := F ρ ^ 2

/-- `M'(ρ) = 2 F(ρ) F'(ρ)` (`(C)` l. 545; `continuation.py` l. 91). -/
noncomputable def dM (ρ : ℝ) : ℝ := 2 * F ρ * dF ρ

/-- `K(ρ) = ρ φ(ρ)` (`(M)` Lemma 10.5, l. 3401). -/
noncomputable def K (ρ : ℝ) : ℝ := ρ * phi ρ

/-- `Φ(M(ρ)) = K(ρ) - M(ρ) = ρ φ(ρ) - F(ρ)^2` (`(M)` Lemma 10.5, l. 3405). -/
noncomputable def PhiM (ρ : ℝ) : ℝ := K ρ - M ρ

/-- `p_*(ρ) = (φ(ρ) + ρ φ'(ρ)) / (2 F(ρ) F'(ρ)) - 1 = Φ'(M(ρ))` (`(M)` Lemma 10.5, l. 3401). -/
noncomputable def pstar (ρ : ℝ) : ℝ := (phi ρ + ρ * dphi ρ) / dM ρ - 1

/-- `p_*'(ρ)` (`continuation.py` l. 93–94). -/
noncomputable def dpstar (ρ : ℝ) : ℝ :=
  (2 * dphi ρ + ρ * ddphi ρ) / dM ρ - (pstar ρ + 1) * (2 * dphi ρ + 2 * F ρ * ddF ρ) / dM ρ

/-- `(Φ(M))'(ρ) = p_*(ρ) M'(ρ)` (`(C)` l. 545; `continuation.py` l. 100). -/
noncomputable def dPhiM (ρ : ℝ) : ℝ := pstar ρ * dM ρ

/-- `α(ρ) = F(ρ) / ρ` (`(M)` l. 3629). -/
noncomputable def alpha (ρ : ℝ) : ℝ := F ρ / ρ

/-- `α'(ρ) = F'(ρ)/ρ - F(ρ)/ρ^2` (`continuation.py` l. 98). -/
noncomputable def dalpha (ρ : ℝ) : ℝ := dF ρ / ρ - F ρ / ρ ^ 2

/-- `λ(ρ) = 2 F(ρ) F'(ρ) / φ(ρ)` (`(M)` l. 3629). -/
noncomputable def lam (ρ : ℝ) : ℝ := dM ρ / phi ρ

/-- `λ'(ρ)` (`continuation.py` l. 96). -/
noncomputable def dlam (ρ : ℝ) : ℝ :=
  (2 * dphi ρ + 2 * F ρ * ddF ρ) / phi ρ - lam ρ * dphi ρ / phi ρ

/-- `q_{\rm lo}(ρ) = M(ρ) - Φ(M(ρ))` (`(M)` Prop. 10.10, l. 3755). -/
noncomputable def qlo (ρ : ℝ) : ℝ := M ρ - PhiM ρ

/-- `μ̄(ρ) = k_0 √(Φ(M) / (C_0 q_{\rm lo}))` (`(M)` Prop. 10.10, l. 3761; `continuation.py` l. 240). -/
noncomputable def mubar (ρ : ℝ) : ℝ :=
  (k0 : ℝ) * Real.sqrt (PhiM ρ / ((C0 : ℝ) * qlo ρ))

/-- `c̄_0(ρ) = 2√3 + 2μ̄(ρ)` (`(M)` Prop. 10.10, l. 3767). -/
noncomputable def cbar0 (ρ : ℝ) : ℝ := 2 * Real.sqrt 3 + 2 * mubar ρ

/-- `c̄(ρ) = (c̄_0(ρ) + √(c̄_0(ρ)^2 + 4)) / 2` (`(M)` Prop. 10.10, l. 3767). -/
noncomputable def cbar (ρ : ℝ) : ℝ := (cbar0 ρ + Real.sqrt (cbar0 ρ ^ 2 + 4)) / 2

/-- `t_1(ρ) = p_* / ((1 + p_*) q_{\rm lo} C_0)` (`(M)` Prop. 10.10, l. 3771). -/
noncomputable def t1 (ρ : ℝ) : ℝ := pstar ρ / ((1 + pstar ρ) * qlo ρ * (C0 : ℝ))

/-- `t_2(ρ) = p_* c̄^2 / (1 - p_*)` (`(M)` Prop. 10.10, l. 3771). -/
noncomputable def t2 (ρ : ℝ) : ℝ := pstar ρ * cbar ρ ^ 2 / (1 - pstar ρ)

/-! ## Two-variable functions and explicit derivatives (`(M)` l. 3522–3692; `(C)` l. 536–551) -/

/-- The piecewise-linear tangent minorant `Φ̂(v) = max(0, Φ(M) + p_*(v - M))` (`(M)` (10.6), l. 3522). -/
noncomputable def PhiHat (ρ v : ℝ) : ℝ := max 0 (PhiM ρ + pstar ρ * (v - M ρ))

/-- `Θ(ρ, x) = F(x)^2 - M(ρ)` (`(M)` l. 3631). -/
noncomputable def Theta (ρ x : ℝ) : ℝ := F x ^ 2 - M ρ

/-- `Θ'(x) = 2 F(x) F'(x)` (`(C)` l. 548). -/
noncomputable def Theta1 (x : ℝ) : ℝ := 2 * F x * dF x

/-- `Θ''(x) = 2 φ'(x) + 2 F(x) F''(x)` (`(C)` l. 548). -/
noncomputable def Theta2 (x : ℝ) : ℝ := 2 * dphi x + 2 * F x * ddF x

/-- `R(ρ, x) = F(x) - α(ρ) x` (`(M)` l. 3633). -/
noncomputable def R (ρ x : ℝ) : ℝ := F x - alpha ρ * x

/-- `R'(ρ, x) = F'(x) - α(ρ)` (`(C)` l. 549). -/
noncomputable def R1 (ρ x : ℝ) : ℝ := dF x - alpha ρ

/-- `R''(x) = F''(x)` (`(C)` l. 549). -/
noncomputable def R2 (x : ℝ) : ℝ := ddF x

/-- `Z(ρ, x) = λ(ρ) (D(x) - D(ρ))` (`(M)` l. 3633). -/
noncomputable def Z (ρ x : ℝ) : ℝ := lam ρ * (Spec.D x - Spec.D ρ)

/-- `Z'(ρ, x) = -λ(ρ) φ(x)` (`(C)` l. 550). -/
noncomputable def Z1 (ρ x : ℝ) : ℝ := -lam ρ * phi x

/-- `Z''(ρ, x) = -λ(ρ) φ'(x)` (`(C)` l. 550). -/
noncomputable def Z2 (ρ x : ℝ) : ℝ := -lam ρ * dphi x

/-- `l_M(ρ, y) = Φ(M) + p_*(F(y)^2 - M)` (`(M)` l. 3533). -/
noncomputable def lM (ρ y : ℝ) : ℝ := PhiM ρ + pstar ρ * Theta ρ y

/-- `Γ(ρ, y) = y φ(y) - (1 + p_*) F(y)^2 - Φ(M) + p_* M = Φ(F(y)^2) - l_M(y)` (`(M)` l. 3534). -/
noncomputable def Gamma (ρ y : ℝ) : ℝ :=
  y * phi y - (1 + pstar ρ) * F y ^ 2 - PhiM ρ + pstar ρ * M ρ

/-- `Γ'(ρ, y) = φ(y) + y φ'(y) - (1 + p_*) Θ'(y)` (`(M)` l. 3536). -/
noncomputable def Gamma1 (ρ y : ℝ) : ℝ := phi y + y * dphi y - (1 + pstar ρ) * Theta1 y

/-- `Γ''(ρ, y) = 2 φ'(y) + y φ''(y) - (1 + p_*) Θ''(y)` (`(M)` l. 3537). -/
noncomputable def Gamma2 (ρ y : ℝ) : ℝ := 2 * dphi y + y * ddphi y - (1 + pstar ρ) * Theta2 y

/-- `P_0(ρ, x) = Θ(ρ, x) - R(ρ, x)^2 + Z(ρ, x)` (`(M)` l. 3631). -/
noncomputable def P0 (ρ x : ℝ) : ℝ := Theta ρ x - R ρ x ^ 2 + Z ρ x

/-- `P_0'(ρ, x) = Θ'(x) - 2 R(ρ, x) R'(ρ, x) + Z'(ρ, x)` (`continuation.py` l. 171). -/
noncomputable def P01 (ρ x : ℝ) : ℝ := Theta1 x - 2 * R ρ x * R1 ρ x + Z1 ρ x

/-- The step weight `ϖ(x) = 1 + β = 7/5` for `|x| < x_*` and `(1 + 1/β) π_0 = 21/500` for `|x| ≥ x_*`
(`(M)` l. 3641). -/
noncomputable def varpi (x : ℝ) : ℝ := if |x| < (xstar : ℝ) then (wMain : ℝ) else (wTail : ℝ)

/-- `P_β(ρ, x) = Θ(ρ, x) - ϖ(x) R(ρ, x)^2 + Z(ρ, x)` (`(M)` l. 3643). -/
noncomputable def Pbeta (ρ x : ℝ) : ℝ := Theta ρ x - varpi x * R ρ x ^ 2 + Z ρ x

/-- `Q_w(ρ, x) = Θ(ρ, x) - w R(ρ, x)^2 + Z(ρ, x) - C_0 Θ(ρ, x)^2` with fixed weight `w` (`(C)` l. 541). -/
noncomputable def Qw (w ρ x : ℝ) : ℝ := Theta ρ x - w * R ρ x ^ 2 + Z ρ x - (C0 : ℝ) * Theta ρ x ^ 2

/-- `Q_w'(ρ, x)` with fixed weight `w` (`continuation.py` l. 152). -/
noncomputable def Qw1 (w ρ x : ℝ) : ℝ :=
  Theta1 x - 2 * w * R ρ x * R1 ρ x + Z1 ρ x - 2 * (C0 : ℝ) * Theta ρ x * Theta1 x

/-- `Q_w''(ρ, x)` with fixed weight `w` (`continuation.py` l. 154–155). -/
noncomputable def Qw2 (w ρ x : ℝ) : ℝ :=
  Theta2 x - 2 * w * (R1 ρ x ^ 2 + R ρ x * ddF x) + Z2 ρ x -
    2 * (C0 : ℝ) * (Theta1 x ^ 2 + Theta ρ x * Theta2 x)

/-- `Q(ρ, x) = P_β(ρ, x) - C_0 Θ(ρ, x)^2 = Q_{ϖ(x)}(ρ, x)` (`(M)` l. 3643). -/
noncomputable def Q (ρ x : ℝ) : ℝ := Qw (varpi x) ρ x

/-- `Ξ_+(ρ, x) = k_0 Θ(ρ, x) - R(ρ, x)` (called `Xm` in `continuation.py` l. 141; `(M)` l. 3692). -/
noncomputable def XiMinus (ρ x : ℝ) : ℝ := (k0 : ℝ) * Theta ρ x - R ρ x

/-- `Ξ_-(ρ, x) = k_0 Θ(ρ, x) + R(ρ, x)` (called `Xp` in `continuation.py` l. 143; `(M)` l. 3692). -/
noncomputable def XiPlus (ρ x : ℝ) : ℝ := (k0 : ℝ) * Theta ρ x + R ρ x

/-- `(Ξ_+)'(ρ, x) = k_0 Θ'(x) - R'(ρ, x)` (called `Xmx` in `continuation.py` l. 157). -/
noncomputable def XiMinus1 (ρ x : ℝ) : ℝ := (k0 : ℝ) * Theta1 x - R1 ρ x

/-- `(Ξ_-)'(ρ, x) = k_0 Θ'(x) + R'(ρ, x)` (called `Xpx` in `continuation.py` l. 159). -/
noncomputable def XiPlus1 (ρ x : ℝ) : ℝ := (k0 : ℝ) * Theta1 x + R1 ρ x

/-- Partial `ρ`-derivative `∂_ρ Γ = -p_*' Θ` (`(C)` l. 537; `continuation.py` l. 179). -/
noncomputable def dGamma_rho (ρ y : ℝ) : ℝ := -dpstar ρ * Theta ρ y

/-- Partial `ρ`-derivative `∂_ρ l_M = p_*' Θ` (`(C)` l. 538; `continuation.py` l. 181). -/
noncomputable def dlM_rho (ρ y : ℝ) : ℝ := dpstar ρ * Theta ρ y

/-- Partial `ρ`-derivative `∂_ρ Q_w = 2 w R α' x + λ' (D(x) - D(ρ)) + 2 C_0 Θ M'`
(`(C)` l. 541–542; `continuation.py` l. 183–185). -/
noncomputable def dQw_rho (w ρ x : ℝ) : ℝ :=
  2 * w * R ρ x * dalpha ρ * x + dlam ρ * (Spec.D x - Spec.D ρ) + 2 * (C0 : ℝ) * Theta ρ x * dM ρ

/-- Partial `ρ`-derivative `∂_ρ (P_0 - Φ(M)/π_0)` (`continuation.py` l. 187–188). -/
noncomputable def dP_rho (ρ x : ℝ) : ℝ :=
  2 * R ρ x * dalpha ρ * x + dlam ρ * (Spec.D x - Spec.D ρ) - dPhiM ρ / (pi0 : ℝ)

/-- Partial `ρ`-derivative `∂_ρ (k_0 Θ - R) = -k_0 M' + α' x` (`continuation.py` l. 190). -/
noncomputable def dXiMinus_rho (ρ x : ℝ) : ℝ := -(k0 : ℝ) * dM ρ + dalpha ρ * x

/-- Partial `ρ`-derivative `∂_ρ (k_0 Θ + R) = -k_0 M' - α' x` (`continuation.py` l. 192). -/
noncomputable def dXiPlus_rho (ρ x : ℝ) : ℝ := -(k0 : ℝ) * dM ρ - dalpha ρ * x

/-! ## Cube-level functionals (`(M)` Section 10.2, l. 3291–3297, 3416–3418; Section 10.5, l. 3584–3711) -/

section Cube

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Dirichlet-type energy `E(u) = ∑_i E[∂_i u ∂_i φ(u)]` (`(M)` Section 10.2, l. 3417).
Since `∂_i u(x) = sgn(x_i) · secD i u x` and `sgn(x_i)^2 = 1`, `∂_i u · ∂_i v = secD i u · secD i v`. -/
noncomputable def energy (u : (ι → Bool) → ℝ) : ℝ :=
  ∑ i : ι, E (fun x => secD i u x * secD i (fun y => phi (u y)) x)

/-- The number operator `N u (x) = ∑_S |S| û(S) χ_S(x)` (`(M)` (10.2), l. 3292–3296). -/
noncomputable def numOp (u : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  ∑ S : Finset ι, (S.card : ℝ) * fc u S * chi S x

/-- The `ρ`-derivative of the noise operator: `(∂_ρ T_ρ f)(x) = ∑_S |S| ρ^{|S|-1} f̂(S) χ_S(x)`. -/
noncomputable def dT (ρ : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  ∑ S : Finset ι, (S.card : ℝ) * ρ ^ (S.card - 1) * fc f S * chi S x

/-- `l(g) = max_i ĝ({i})^2` (`(M)` Section 10.5, l. 3584; `0` if `ι` is empty). -/
noncomputable def maxL1 (g : (ι → Bool) → ℝ) : ℝ :=
  Finset.fold max 0 (fun i : ι => fc g {i} ^ 2) Finset.univ

/-- `H_0(g) = Var g - w_1(g)`, the Fourier weight of `g` above degree `1` (`(M)` l. 3586). -/
noncomputable def H0 (g : (ι → Bool) → ℝ) : ℝ := Var g - W1 g

/-- `V_0(ρ, g) = E[(g^2 - M(ρ))^2]` (`(M)` l. 3586). -/
noncomputable def V0 (ρ : ℝ) (g : (ι → Bool) → ℝ) : ℝ :=
  E (fun x => (g x ^ 2 - M ρ) ^ 2)

/-- `W(g) = 2 (w_1(g)^2 - ∑_i ĝ({i})^4)` (`(M)` Lemma 10.14, l. 3703). -/
noncomputable def spreadW (g : (ι → Bool) → ℝ) : ℝ :=
  2 * (W1 g ^ 2 - ∑ i : ι, fc g {i} ^ 4)

/-- `c_0(g) = 2√3 + 2|E g| / √(w_1(g))` (`(M)` Lemma 10.14, l. 3710). -/
noncomputable def c0Spread (g : (ι → Bool) → ℝ) : ℝ :=
  2 * Real.sqrt 3 + 2 * |E g| / Real.sqrt (W1 g)

/-- `c(g) = (c_0(g) + √(c_0(g)^2 + 4)) / 2` (`(M)` Lemma 10.14, l. 3710). -/
noncomputable def cSpread (g : (ι → Bool) → ℝ) : ℝ :=
  (c0Spread g + Real.sqrt (c0Spread g ^ 2 + 4)) / 2

end Cube

/-! ## Scalar hypothesis bundle (`(M)` Lemmas 10.9, 10.12, 10.13, Prop. 10.10; `(C)` Lemma `continuationcert`) -/

/-- The scalar hypotheses at correlation `ρ` established by the certificate (`(C)` Lemma
`continuationcert`, l. 498–501) and consumed by the central-band proof (`(M)` Section 10.5). -/
structure ScalarHyp (ρ : ℝ) : Prop where
  /-- `0 ≤ p_*(ρ)` (`(M)` Lemma 10.9, l. 3518). -/
  pstar_nonneg : 0 ≤ pstar ρ
  /-- `p_*(ρ) < 1` (`(M)` Lemma 10.9, l. 3518). -/
  pstar_lt_one : pstar ρ < 1
  /-- `Φ(M(ρ)) > 0` (`(M)` Lemma 10.9, l. 3518). -/
  PhiM_pos : 0 < PhiM ρ
  /-- `q_{\rm lo}(ρ) = M(ρ) - Φ(M(ρ)) > 0` (`(M)` Prop. 10.10, l. 3758). -/
  qlo_pos : 0 < qlo ρ
  /-- Spread absorption condition `t_1(ρ) + t_2(ρ) < 2` (`(M)` Prop. 10.10, l. 3773). -/
  absorb : t1 ρ + t2 ρ < 2
  /-- Tangent inequality `Γ(ρ, y) ≥ 0` on `[0, 1)` (`(M)` Lemma 10.9, l. 3534–3558). -/
  tangent : ∀ y ∈ Set.Ico (0 : ℝ) 1, 0 ≤ Gamma ρ y
  /-- Tail bound `(V1)`: `Φ(M)/π_0 ≤ P_0(ρ, x)` on `[x_*, 1)` (`(M)` Lemma 10.12, l. 3652). -/
  V1 : ∀ x ∈ Set.Ico (xstar : ℝ) 1, PhiM ρ / (pi0 : ℝ) ≤ P0 ρ x
  /-- Positivity `(V2)`: `Q(ρ, x) > 0` on `[0, 1) \ {ρ}` (`(M)` Lemma 10.12, l. 3654). -/
  V2 : ∀ x ∈ Set.Ico (0 : ℝ) 1, x ≠ ρ → 0 < Q ρ x
  /-- Mean bound `|R(ρ, x)| ≤ k_0 |Θ(ρ, x)|` on `[0, 1)` (`(M)` Lemma 10.13, l. 3690). -/
  KA : ∀ x ∈ Set.Ico (0 : ℝ) 1, |R ρ x| ≤ (k0 : ℝ) * |Theta ρ x|

end QStab.Cont

end

-- Source module: QStab.Stage2.Cont.Calculus
section

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# Section 10 continuation: generic calculus and expectation lemmas

General-purpose calculus and finite-expectation lemmas used across Section 10:
* Second-derivative and first-derivative sign propagation from an interior zero (`pos_of_deriv2_pos`,
  `sign_of_deriv_pos`), used on the correlation windows `[b, y_1]` and `[b, c]` in Lemmas 10.9,
  10.12, and 10.13 (`(M)` l. 3552, 3657, 3694; `(C)` l. 556–562).
* Hermite–Hadamard (midpoint/trapezoid) and monotone endpoint enclosures for interval integrals
  (`hermite_hadamard_subinterval`, `integral_mono_endpoints`), used for the quadrature enclosure of
  `J(t) = ∫_0^t e(s) ds` (`(M)` Remark 10.15, l. 3877; `(C)` l. 523–529).
* Jensen's inequality on the discrete cube (`jensen_cube`), used in Lemma 10.11 (`(M)` l. 3610).
* The split Cauchy–Schwarz inequality (`weighted_cs_split`), used in Lemma 10.12 (`(M)` l. 3676–3683).
* The quadratic inequality bound (`quad_root_bound`), used in Lemma 10.14 (`(M)` l. 3743–3747).
-/

namespace QStab.Cont

open Set Real

/-! ## Derivative sign propagation on windows (`(M)` l. 3552, 3657, 3694; `(C)` l. 556–562) -/

/-- If `g(ρ) = g'(ρ) = 0` at `ρ ∈ [a, b]` and `g'' > 0` on `[a, b]`, then `g(x) > 0` for all
`x ∈ [a, b] \ {ρ}` (`(M)` Lemmas 10.9 and 10.12, l. 3552, 3657; `(C)` l. 556–560).

Proof plan: apply `strictMonoOn_of_deriv_pos` to `g'` on `[a, b]` (using `convex_Icc`), obtaining
`g' < 0` on `[a, ρ)` and `g' > 0` on `(ρ, b]`, then apply `strictAntiOn_of_deriv_neg` /
`strictMonoOn_of_deriv_pos` to `g` on `[a, ρ]` and `[ρ, b]`. -/
theorem pos_of_deriv2_pos {g g' g'' : ℝ → ℝ} {a b ρ : ℝ} (hρ : ρ ∈ Icc a b)
    (hg0 : g ρ = 0) (hg'0 : g' ρ = 0)
    (hd1 : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x)
    (hd2 : ∀ x ∈ Icc a b, HasDerivAt g' (g'' x) x)
    (hpos : ∀ x ∈ Icc a b, 0 < g'' x) :
    ∀ x ∈ Icc a b, x ≠ ρ → 0 < g x := by
  have hcont_g : ContinuousOn g (Icc a b) := fun z hz => (hd1 z hz).continuousAt.continuousWithinAt
  have hcont_g' : ContinuousOn g' (Icc a b) := fun z hz => (hd2 z hz).continuousAt.continuousWithinAt
  have hmono_g' : StrictMonoOn g' (Icc a b) :=
    strictMonoOn_of_deriv_pos (convex_Icc a b) hcont_g' fun z hz => by
      have hz' : z ∈ Icc a b := interior_subset hz
      rw [(hd2 z hz').deriv]
      exact hpos z hz'
  intro x hx hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hanti : StrictAntiOn g (Icc a ρ) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc a ρ)
        (hcont_g.mono (Icc_subset_Icc_right hρ.2)) fun z hz => ?_
      rw [interior_Icc] at hz
      have hz_ab : z ∈ Icc a b := ⟨hz.1.le, hz.2.le.trans hρ.2⟩
      rw [(hd1 z hz_ab).deriv, ← hg'0]
      exact hmono_g' hz_ab hρ hz.2
    rw [← hg0]
    exact hanti ⟨hx.1, hlt.le⟩ ⟨hρ.1, le_rfl⟩ hlt
  · have hmono : StrictMonoOn g (Icc ρ b) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc ρ b)
        (hcont_g.mono (Icc_subset_Icc_left hρ.1)) fun z hz => ?_
      rw [interior_Icc] at hz
      have hz_ab : z ∈ Icc a b := ⟨hρ.1.trans hz.1.le, hz.2.le⟩
      rw [(hd1 z hz_ab).deriv, ← hg'0]
      exact hmono_g' hρ hz_ab hz.1
    rw [← hg0]
    exact hmono ⟨le_rfl, hρ.2⟩ ⟨hgt.le, hx.2⟩ hgt

/-- Nonnegative corollary of `pos_of_deriv2_pos`: `g(x) ≥ 0` on the whole interval `[a, b]`. -/
theorem nonneg_of_deriv2_pos {g g' g'' : ℝ → ℝ} {a b ρ : ℝ} (hρ : ρ ∈ Icc a b)
    (hg0 : g ρ = 0) (hg'0 : g' ρ = 0)
    (hd1 : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x)
    (hd2 : ∀ x ∈ Icc a b, HasDerivAt g' (g'' x) x)
    (hpos : ∀ x ∈ Icc a b, 0 < g'' x) :
    ∀ x ∈ Icc a b, 0 ≤ g x := by
  intro x hx
  rcases eq_or_ne x ρ with rfl | hne
  · linarith
  · exact (pos_of_deriv2_pos hρ hg0 hg'0 hd1 hd2 hpos x hx hne).le

/-- If `g(ρ) = 0` at `ρ ∈ [a, b]` and `g' > 0` on `[a, b]`, then `g < 0` on `[a, ρ)` and `g > 0` on
`(ρ, b]` (`(M)` Lemma 10.13, l. 3694; `(C)` l. 561).

Proof plan: `strictMonoOn_of_deriv_pos` on `Icc a b`. -/
theorem sign_of_deriv_pos {g g' : ℝ → ℝ} {a b ρ : ℝ} (hρ : ρ ∈ Icc a b)
    (hg0 : g ρ = 0) (hd : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x)
    (hpos : ∀ x ∈ Icc a b, 0 < g' x) :
    (∀ x ∈ Ico a ρ, g x < 0) ∧ (∀ x ∈ Ioc ρ b, 0 < g x) := by
  have hcont : ContinuousOn g (Icc a b) := fun z hz => (hd z hz).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn g (Icc a b) :=
    strictMonoOn_of_deriv_pos (convex_Icc a b) hcont fun z hz => by
      have hz' : z ∈ Icc a b := interior_subset hz
      rw [(hd z hz').deriv]
      exact hpos z hz'
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rw [← hg0]
    exact hmono ⟨hx.1, hx.2.le.trans hρ.2⟩ hρ hx.2
  · rw [← hg0]
    exact hmono hρ ⟨hρ.1.trans hx.1.le, hx.2⟩ hx.1

/-! ## Quadrature enclosures (`(C)` l. 523–529) -/

/-- Hermite–Hadamard midpoint and trapezoid bounds on `[a, b]` for a continuous convex function `f`
(`(M)` Remark 10.15, l. 3877; `(C)` l. 524–525). -/
theorem hermite_hadamard_subinterval {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hconv : ConvexOn ℝ (Icc a b) f) (hcont : ContinuousOn f (Icc a b)) :
    f ((a + b) / 2) * (b - a) ≤ (∫ s in a..b, f s) ∧
      (∫ s in a..b, f s) ≤ (f a + f b) / 2 * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hf : IntervalIntegrable f MeasureTheory.volume a b :=
    hcont.intervalIntegrable_of_Icc hab
  have hmaps : Set.MapsTo (fun s : ℝ => a + b - s) (Icc a b) (Icc a b) :=
    fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hcont_refl : ContinuousOn (fun s => f (a + b - s)) (Icc a b) :=
    hcont.comp (continuous_const.sub continuous_id).continuousOn hmaps
  have hf_refl : IntervalIntegrable (fun s => f (a + b - s)) MeasureTheory.volume a b :=
    hcont_refl.intervalIntegrable_of_Icc hab
  have hrefl_int : (∫ s in a..b, f (a + b - s)) = ∫ s in a..b, f s := by
    rw [intervalIntegral.integral_comp_sub_left f (a + b)]
    have h1 : a + b - b = a := by ring
    have h2 : a + b - a = b := by ring
    rw [h1, h2]
  have hsum_int : (∫ s in a..b, (f s + f (a + b - s))) = 2 * (∫ s in a..b, f s) := by
    rw [intervalIntegral.integral_add hf hf_refl, hrefl_int, two_mul]
  have hmid_pt : ∀ s ∈ Icc a b, 2 * f ((a + b) / 2) ≤ f s + f (a + b - s) := by
    intro s hs
    have hs' : a + b - s ∈ Icc a b := hmaps hs
    have h := hconv.2 hs hs' (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    simp only [smul_eq_mul] at h
    have heq : 1 / 2 * s + 1 / 2 * (a + b - s) = (a + b) / 2 := by ring
    rw [heq] at h
    linarith
  have htrap_pt : ∀ s ∈ Icc a b, f s + f (a + b - s) ≤ f a + f b := by
    intro s hs
    have hba : 0 < b - a := sub_pos.mpr hlt
    set t := (b - s) / (b - a)
    set u := (s - a) / (b - a)
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hs.2) hba.le
    have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hs.1) hba.le
    have htu : t + u = 1 := by
      dsimp [t, u]
      rw [← add_div, sub_add_sub_cancel, div_self hba.ne']
    have ha_mem : a ∈ Icc a b := ⟨le_rfl, hab⟩
    have hb_mem : b ∈ Icc a b := ⟨hab, le_rfl⟩
    have h1 := hconv.2 ha_mem hb_mem ht hu htu
    have h2 := hconv.2 ha_mem hb_mem hu ht (by linarith)
    simp only [smul_eq_mul] at h1 h2
    have heq1 : t * a + u * b = s := by
      dsimp [t, u]
      field_simp [hba.ne']
      ring
    have heq2 : u * a + t * b = a + b - s := by
      dsimp [t, u]
      field_simp [hba.ne']
      ring
    rw [heq1] at h1
    rw [heq2] at h2
    have h3 : (t + u) * f a + (u + t) * f b = f a + f b := by
      rw [htu, add_comm u t, htu, one_mul, one_mul]
    linarith
  have hlo := intervalIntegral.integral_mono_on hab intervalIntegrable_const
    (hf.add hf_refl) hmid_pt
  have hhi := intervalIntegral.integral_mono_on hab (hf.add hf_refl)
    intervalIntegrable_const htrap_pt
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hlo hhi
  rw [hsum_int] at hlo hhi
  exact ⟨by linarith, by linarith⟩

/-- Endpoint enclosure for the integral of a monotone continuous function on `[a, b]`
(`(C)` l. 528). -/
theorem integral_mono_endpoints {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hmono : MonotoneOn f (Icc a b)) (hcont : ContinuousOn f (Icc a b)) :
    f a * (b - a) ≤ (∫ s in a..b, f s) ∧ (∫ s in a..b, f s) ≤ f b * (b - a) := by
  have hf : IntervalIntegrable f MeasureTheory.volume a b :=
    hcont.intervalIntegrable_of_Icc hab
  have hlo := intervalIntegral.integral_mono_on hab intervalIntegrable_const hf
    (fun s hs => hmono ⟨le_rfl, hab⟩ hs hs.1)
  have hhi := intervalIntegral.integral_mono_on hab hf intervalIntegrable_const
    (fun s hs => hmono hs ⟨hab, le_rfl⟩ hs.2)
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hlo hhi
  exact ⟨by linarith, by linarith⟩

/-! ## Cube expectation and algebraic inequalities (`(M)` l. 3610, 3676–3683, 3743–3747) -/

section Cube

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Jensen's inequality for the uniform expectation `E` on the cube: if `Φ` is convex on `ℝ`, then
`Φ (E X) ≤ E (Φ ∘ X)` (`(M)` Lemma 10.11, l. 3610).

Proof plan: apply `ConvexOn.map_sum_le` with uniform weights `2^{-|ι|}`. -/
theorem jensen_cube {Φ : ℝ → ℝ} (hΦ : ConvexOn ℝ univ Φ) (X : (ι → Bool) → ℝ) :
    Φ (E X) ≤ E (fun x => Φ (X x)) := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι := by positivity
  have hw0 : ∀ x ∈ (Finset.univ : Finset (ι → Bool)), (0 : ℝ) ≤ 1 / (2 : ℝ) ^ Fintype.card ι :=
    fun _ _ => by positivity
  have hw1 : ∑ x ∈ (Finset.univ : Finset (ι → Bool)), (1 / (2 : ℝ) ^ Fintype.card ι) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, card_cube, nsmul_eq_mul]
    push_cast
    exact mul_one_div_cancel h2pos.ne'
  have h := hΦ.map_sum_le hw0 hw1 (fun x _ => mem_univ (X x))
  simp only [smul_eq_mul, ← Finset.mul_sum] at h
  simpa only [E, one_div_mul_eq_div] using h

/-- The split Cauchy–Schwarz inequality of `(M)` Lemma 10.12 (l. 3676–3683):
for any event `A = {x | P x}` with complement measure `E[1_{A^c}] ≤ π_0` and any `β > 0`,
`(E X)^2 ≤ E[(1_A (1 + β) + 1_{A^c} (1 + 1/β) π_0) X^2]`. -/
theorem weighted_cs_split (P : (ι → Bool) → Prop) [DecidablePred P] (X : (ι → Bool) → ℝ)
    {β π_0 : ℝ} (hβ : 0 < β) (hπ : E (fun x => if P x then (0 : ℝ) else 1) ≤ π_0) :
    (E X) ^ 2 ≤ E (fun x => (if P x then 1 + β else (1 + 1 / β) * π_0) * X x ^ 2) := by
  let XA : (ι → Bool) → ℝ := fun x => if P x then X x else 0
  let XB : (ι → Bool) → ℝ := fun x => if P x then 0 else X x
  let IB : (ι → Bool) → ℝ := fun x => if P x then 0 else 1
  have hsplit : X = fun x => XA x + XB x := by
    funext x; dsimp [XA, XB]; split_ifs <;> ring
  have hEX : E X = E XA + E XB := by rw [hsplit, E_add]
  have hquad : (E XA + E XB) ^ 2 ≤ (1 + β) * (E XA) ^ 2 + (1 + 1 / β) * (E XB) ^ 2 := by
    have h0 : 0 ≤ β * (E XA - 1 / β * E XB) ^ 2 := mul_nonneg hβ.le (sq_nonneg _)
    have hid : (1 + β) * (E XA) ^ 2 + (1 + 1 / β) * (E XB) ^ 2 - (E XA + E XB) ^ 2 =
        β * (E XA - 1 / β * E XB) ^ 2 := by
      field_simp [hβ.ne']
      ring
    linarith
  have hcs_E (u v : (ι → Bool) → ℝ) :
      (E (fun x => u x * v x)) ^ 2 ≤ E (fun x => u x ^ 2) * E (fun x => v x ^ 2) := by
    simp only [E]
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
    rw [div_pow, div_mul_div_comm, ← sq]
    exact div_le_div_of_nonneg_right h (sq_nonneg _)
  have hA : (E XA) ^ 2 ≤ E (fun x => XA x ^ 2) := by
    have h1 := hcs_E XA (fun _ => 1)
    simp only [mul_one, one_pow, E_const] at h1
    exact h1
  have hB : (E XB) ^ 2 ≤ E (fun x => XB x ^ 2) * π_0 := by
    have h1 : E XB = E (fun x => XB x * IB x) := by
      congr 1; funext x; dsimp [XB, IB]; split_ifs <;> ring
    have h2 := hcs_E XB IB
    rw [← h1] at h2
    have h3 : (fun x => IB x ^ 2) = IB := by
      funext x; dsimp [IB]; split_ifs <;> ring
    rw [h3] at h2
    have hXB_nn : 0 ≤ E (fun x => XB x ^ 2) :=
      div_nonneg (Finset.sum_nonneg fun x _ => sq_nonneg _) (by positivity)
    exact h2.trans (mul_le_mul_of_nonneg_left hπ hXB_nn)
  have hβ1 : 0 ≤ 1 + β := by linarith
  have hβ2 : 0 ≤ 1 + 1 / β := by positivity
  have hcomb : (1 + β) * E (fun x => XA x ^ 2) + (1 + 1 / β) * (E (fun x => XB x ^ 2) * π_0) =
      E (fun x => (if P x then 1 + β else (1 + 1 / β) * π_0) * X x ^ 2) := by
    rw [show (1 + 1 / β) * (E (fun x => XB x ^ 2) * π_0) =
        ((1 + 1 / β) * π_0) * E (fun x => XB x ^ 2) by ring,
      ← E_smul, ← E_smul, ← E_add]
    congr 1; funext x; dsimp [XA, XB]; split_ifs <;> ring
  calc (E X) ^ 2 = (E XA + E XB) ^ 2 := by rw [hEX]
    _ ≤ (1 + β) * (E XA) ^ 2 + (1 + 1 / β) * (E XB) ^ 2 := hquad
    _ ≤ (1 + β) * E (fun x => XA x ^ 2) + (1 + 1 / β) * (E (fun x => XB x ^ 2) * π_0) :=
      add_le_add (mul_le_mul_of_nonneg_left hA hβ1) (mul_le_mul_of_nonneg_left hB hβ2)
    _ = E (fun x => (if P x then 1 + β else (1 + 1 / β) * π_0) * X x ^ 2) := hcomb

end Cube

/-- The quadratic inequality step at the end of `(M)` Lemma 10.14 (l. 3743–3747):
if `z, A, B, c_0 ≥ 0` and `z^2 ≤ (A + c_0 B) z + B^2`, then
`z ≤ A + ((c_0 + √(c_0^2 + 4)) / 2) B`. -/
theorem quad_root_bound {z A B c0 : ℝ} (hz : 0 ≤ z) (hA : 0 ≤ A) (hB : 0 ≤ B) (hc0 : 0 ≤ c0)
    (h : z ^ 2 ≤ (A + c0 * B) * z + B ^ 2) :
    z ≤ A + (c0 + Real.sqrt (c0 ^ 2 + 4)) / 2 * B := by
  have _ := hz
  set S := Real.sqrt (c0 ^ 2 + 4)
  have hS_pos : 0 ≤ S := Real.sqrt_nonneg _
  have hS_sq : S ^ 2 = c0 ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hc0_le_S : c0 ≤ S := by
    rw [← Real.sqrt_sq hc0]
    exact Real.sqrt_le_sqrt (by linarith)
  have h1 : (2 * z - (A + c0 * B)) ^ 2 ≤ (A + c0 * B) ^ 2 + 4 * B ^ 2 := by nlinarith
  have h2 : (A + c0 * B) ^ 2 + 4 * B ^ 2 ≤ (A + S * B) ^ 2 := by
    have h3 : (A + S * B) ^ 2 - ((A + c0 * B) ^ 2 + 4 * B ^ 2) =
        B ^ 2 * (S ^ 2 - (c0 ^ 2 + 4)) + 2 * A * B * (S - c0) := by ring
    have h4 : 0 ≤ 2 * A * B * (S - c0) := by
      have : 0 ≤ S - c0 := sub_nonneg.mpr hc0_le_S
      positivity
    rw [hS_sq, sub_self, mul_zero, zero_add] at h3
    linarith
  have h3 : (2 * z - (A + c0 * B)) ^ 2 ≤ (A + S * B) ^ 2 := h1.trans h2
  have hR_nonneg : 0 ≤ A + S * B := by positivity
  have h4 : 2 * z - (A + c0 * B) ≤ A + S * B := by
    by_contra! hlt
    nlinarith
  linarith

end QStab.Cont

end

-- Source module: QStab.Stage2.Cont.Scalar
section

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# Section 10.1: analytic properties of `φ`, `F`, `e`, `w`, `Φ` and the two-variable test functions

Contracts for `(M)` Section 10.1 (`refs/M/qstability_below_one_v6.txt`, l. 3300–3412) and the
derivative/parity identities of `(M)` Sections 10.4–10.5 and `(C)` Lemma `continuationcert`
(`refs/check/corrections_and_improvements.tex`, l. 518–562):

* **Lemma 10.2** (l. 3304–3322): derivatives `D' = -φ`, `φ'`, `φ''`, `φ'''`; parity and positivity
  on `(-1, 1)`; monotonicity of `φ`, `φ'`, `φ''`, `φ'''`, and `y ↦ y φ(y)` on `[0, 1)`.
* **Lemma 10.3** (l. 3326–3375): properties of `F` and `F' = √(φ')`; monotonicity of `α(ρ) = F(ρ)/ρ`;
  substitution formula `F(x) = F(1) - J(s(x))` via `e(s)` and `J(t) = ∫_0^t e(s) ds`; monotonicity
  and convexity of `e` on `[0, 2^{-1/4}]`.
* **Lemma 10.4** (l. 3376–3393): concavity of `w = 1/F' = (φ')^{-1/2}` on `(-1, 1)`.
* **Lemma 10.5** (l. 3399–3411): `F(x)^2 ≤ x φ(x)` on `[0, 1)` (i.e. `Φ ≥ 0`), `K = M + Φ(M)`.
* Parity, zeros at `x = ρ`, `x`-derivatives, and `ρ`-derivatives (including the exact cancellations
  `∂_ρ Γ = -p_*' Θ`, `∂_ρ l_M = p_*' Θ`, and `∂_ρ Q_w` of `(C)` l. 536–551).
-/

namespace QStab.Cont

open Set Real

/-! ## Lemma 10.2: `D`, `φ`, and its derivatives (`(M)` l. 3304–3322) -/

private lemma monotoneOn_of_hasDerivAt_nonneg {D : Set ℝ} (hD : Convex ℝ D) {f f' : ℝ → ℝ}
    (hd : ∀ x ∈ D, HasDerivAt f (f' x) x) (h0 : ∀ x ∈ D, 0 ≤ f' x) : MonotoneOn f D :=
  monotoneOn_of_hasDerivWithinAt_nonneg hD
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => h0 x (interior_subset hx))

private lemma strictMonoOn_of_hasDerivAt_pos' {D : Set ℝ} (hD : Convex ℝ D) {f f' : ℝ → ℝ}
    (hd : ∀ x ∈ D, HasDerivAt f (f' x) x) (h0 : ∀ x ∈ D, 0 < f' x) : StrictMonoOn f D :=
  strictMonoOn_of_hasDerivWithinAt_pos hD
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => h0 x (interior_subset hx))

private lemma abs_lt_one_of_mem_Ico {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : |x| < 1 :=
  abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩

private lemma abs_lt_one_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : |x| < 1 :=
  abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩

private lemma sigmaP_pos {x : ℝ} (hx : |x| < 1) : 0 < sigmaP x := by
  unfold sigmaP
  linarith [(abs_lt.mp hx).1]

private lemma sigmaM_pos {x : ℝ} (hx : |x| < 1) : 0 < sigmaM x := by
  unfold sigmaM
  linarith [(abs_lt.mp hx).2]

private lemma sigmaM_le_sigmaP {x : ℝ} (hx : 0 ≤ x) : sigmaM x ≤ sigmaP x := by
  unfold sigmaM sigmaP
  linarith

private lemma hasDerivAt_sigmaP (x : ℝ) : HasDerivAt sigmaP (1 / 2) x := by
  unfold sigmaP
  simpa using ((hasDerivAt_id x).const_add 1).div_const 2

private lemma hasDerivAt_sigmaM (x : ℝ) : HasDerivAt sigmaM (-1 / 2) x := by
  unfold sigmaM
  have hd : (0 - 1) / (2 : ℝ) = -1 / 2 := by ring
  rw [← hd]
  exact ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).div_const 2

private lemma hasDerivAt_sigmaP_rpow {x : ℝ} (hx : |x| < 1) (p : ℝ) :
    HasDerivAt (fun t => sigmaP t ^ p) ((1 / 2) * p * sigmaP x ^ (p - 1)) x :=
  (hasDerivAt_sigmaP x).rpow_const (Or.inl (sigmaP_pos hx).ne')

private lemma hasDerivAt_sigmaM_rpow {x : ℝ} (hx : |x| < 1) (p : ℝ) :
    HasDerivAt (fun t => sigmaM t ^ p) ((-1 / 2) * p * sigmaM x ^ (p - 1)) x :=
  (hasDerivAt_sigmaM x).rpow_const (Or.inl (sigmaM_pos hx).ne')

/-- `D'(x) = -φ(x)` on `(-1, 1)` (`(M)` Lemma 10.2, l. 3303–3306). -/
theorem hasDerivAt_D {x : ℝ} (hx : |x| < 1) : HasDerivAt Spec.D (-phi x) x := by
  have hEq : Spec.D =ᶠ[nhds x] fun t => sigmaP t ^ (1 / 2 : ℝ) + sigmaM t ^ (1 / 2 : ℝ) := by
    filter_upwards [Ioo_mem_nhds (abs_lt.mp hx).1 (abs_lt.mp hx).2] with t ht
    rw [D_eq_add_sqrt (abs_le.mpr ⟨ht.1.le, ht.2.le⟩), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    rfl
  refine HasDerivAt.congr_of_eventuallyEq ?_ hEq
  have hd : (1 / 2) * (1 / 2 : ℝ) * sigmaP x ^ ((1 / 2 : ℝ) - 1) +
      (-1 / 2) * (1 / 2 : ℝ) * sigmaM x ^ ((1 / 2 : ℝ) - 1) = -phi x := by
    unfold phi
    norm_num
    ring
  rw [← hd]
  exact (hasDerivAt_sigmaP_rpow hx (1 / 2)).add (hasDerivAt_sigmaM_rpow hx (1 / 2))

/-- `(φ)'(x) = dphi x` on `(-1, 1)` (`(M)` Lemma 10.2, l. 3306). -/
theorem hasDerivAt_phi {x : ℝ} (hx : |x| < 1) : HasDerivAt phi (dphi x) x := by
  unfold phi
  have hd : ((-1 / 2) * -(1 / 2 : ℝ) * sigmaM x ^ (-(1 / 2 : ℝ) - 1) -
      (1 / 2) * -(1 / 2 : ℝ) * sigmaP x ^ (-(1 / 2 : ℝ) - 1)) / 4 = dphi x := by
    unfold dphi
    norm_num
    ring
  rw [← hd]
  exact ((hasDerivAt_sigmaM_rpow hx (-(1 / 2))).sub
    (hasDerivAt_sigmaP_rpow hx (-(1 / 2)))).div_const 4

/-- `(φ')'(x) = ddphi x` on `(-1, 1)` (`(M)` Lemma 10.2, l. 3310). -/
theorem hasDerivAt_dphi {x : ℝ} (hx : |x| < 1) : HasDerivAt dphi (ddphi x) x := by
  unfold dphi
  have hd : ((-1 / 2) * -(3 / 2 : ℝ) * sigmaM x ^ (-(3 / 2 : ℝ) - 1) +
      (1 / 2) * -(3 / 2 : ℝ) * sigmaP x ^ (-(3 / 2 : ℝ) - 1)) / 16 = ddphi x := by
    unfold ddphi
    norm_num
    ring
  rw [← hd]
  exact ((hasDerivAt_sigmaM_rpow hx (-(3 / 2))).add
    (hasDerivAt_sigmaP_rpow hx (-(3 / 2)))).div_const 16

/-- `(φ'')'(x) = d3phi x` on `(-1, 1)` (`(M)` Lemma 10.2, l. 3312). -/
theorem hasDerivAt_ddphi {x : ℝ} (hx : |x| < 1) : HasDerivAt ddphi (d3phi x) x := by
  unfold ddphi
  have hd : 3 * ((-1 / 2) * -(5 / 2 : ℝ) * sigmaM x ^ (-(5 / 2 : ℝ) - 1) -
      (1 / 2) * -(5 / 2 : ℝ) * sigmaP x ^ (-(5 / 2 : ℝ) - 1)) / 64 = d3phi x := by
    unfold d3phi
    norm_num
    ring
  rw [← hd]
  exact (((hasDerivAt_sigmaM_rpow hx (-(5 / 2))).sub
    (hasDerivAt_sigmaP_rpow hx (-(5 / 2)))).const_mul 3).div_const 64

private noncomputable def d4phi (x : ℝ) : ℝ :=
  105 * (sigmaM x ^ (-(9 / 2 : ℝ)) - sigmaP x ^ (-(9 / 2 : ℝ))) / 1024

private lemma hasDerivAt_d3phi {x : ℝ} (hx : |x| < 1) : HasDerivAt d3phi (d4phi x) x := by
  unfold d3phi
  have hd : 15 * ((-1 / 2) * -(7 / 2 : ℝ) * sigmaM x ^ (-(7 / 2 : ℝ) - 1) +
      (1 / 2) * -(7 / 2 : ℝ) * sigmaP x ^ (-(7 / 2 : ℝ) - 1)) / 256 = d4phi x := by
    unfold d4phi
    norm_num
    ring
  rw [← hd]
  exact (((hasDerivAt_sigmaM_rpow hx (-(7 / 2))).add
    (hasDerivAt_sigmaP_rpow hx (-(7 / 2)))).const_mul 15).div_const 256

/-- `φ` is odd (`(M)` Lemma 10.2, l. 3317). -/
theorem phi_odd (x : ℝ) : phi (-x) = -phi x := by
  unfold phi sigmaM sigmaP
  have h1 : (1 - -x) / 2 = (1 + x) / 2 := by ring
  have h2 : (1 + -x) / 2 = (1 - x) / 2 := by ring
  rw [h1, h2]
  ring

/-- `φ(0) = 0` (`(M)` Lemma 10.2, l. 3321). -/
theorem phi_zero : phi 0 = 0 := by
  unfold phi sigmaM sigmaP
  norm_num

/-- `φ'` is even (`(M)` Lemma 10.2, l. 3317). -/
theorem dphi_even (x : ℝ) : dphi (-x) = dphi x := by
  unfold dphi sigmaM sigmaP
  have h1 : (1 - -x) / 2 = (1 + x) / 2 := by ring
  have h2 : (1 + -x) / 2 = (1 - x) / 2 := by ring
  rw [h1, h2]
  ring

/-- `φ''` is odd (`(M)` Lemma 10.2, l. 3310). -/
theorem ddphi_odd (x : ℝ) : ddphi (-x) = -ddphi x := by
  unfold ddphi sigmaM sigmaP
  have h1 : (1 - -x) / 2 = (1 + x) / 2 := by ring
  have h2 : (1 + -x) / 2 = (1 - x) / 2 := by ring
  rw [h1, h2]
  ring

/-- `φ'(x) > 0` on `(-1, 1)` (`(M)` Lemma 10.2, l. 3317). -/
theorem dphi_pos {x : ℝ} (hx : |x| < 1) : 0 < dphi x := by
  unfold dphi
  have hM : 0 < sigmaM x ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos (sigmaM_pos hx) _
  have hP : 0 < sigmaP x ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos (sigmaP_pos hx) _
  linarith

/-- `φ'''(x) > 0` on `(-1, 1)` (`(M)` Lemma 10.2, l. 3320). -/
theorem d3phi_pos {x : ℝ} (hx : |x| < 1) : 0 < d3phi x := by
  unfold d3phi
  have hM : 0 < sigmaM x ^ (-(7 / 2 : ℝ)) := Real.rpow_pos_of_pos (sigmaM_pos hx) _
  have hP : 0 < sigmaP x ^ (-(7 / 2 : ℝ)) := Real.rpow_pos_of_pos (sigmaP_pos hx) _
  linarith

private lemma phi_strictMonoOn : StrictMonoOn phi (Ico 0 1) :=
  strictMonoOn_of_hasDerivAt_pos' (convex_Ico 0 1)
    (fun _ hx => hasDerivAt_phi (abs_lt_one_of_mem_Ico hx))
    (fun _ hx => dphi_pos (abs_lt_one_of_mem_Ico hx))

/-- `φ(x) ≥ 0` on `[0, 1)` (`(M)` Lemma 10.2, l. 3318). -/
theorem phi_nonneg {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : 0 ≤ phi x := by
  rw [← phi_zero]
  exact phi_strictMonoOn.monotoneOn ⟨le_rfl, zero_lt_one⟩ hx hx.1

/-- `φ(x) > 0` on `(0, 1)` (`(M)` Lemma 10.2, l. 3321). -/
theorem phi_pos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < phi x := by
  rw [← phi_zero]
  exact phi_strictMonoOn ⟨le_rfl, zero_lt_one⟩ ⟨hx.1.le, hx.2⟩ hx.1

/-- `φ''(x) ≥ 0` on `[0, 1)` (`(M)` Lemma 10.2, l. 3318). -/
theorem ddphi_nonneg {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : 0 ≤ ddphi x := by
  unfold ddphi
  have hle : sigmaP x ^ (-(5 / 2 : ℝ)) ≤ sigmaM x ^ (-(5 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (sigmaM_pos (abs_lt_one_of_mem_Ico hx))
      (sigmaM_le_sigmaP hx.1) (by norm_num)
  linarith

private lemma d4phi_nonneg {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : 0 ≤ d4phi x := by
  unfold d4phi
  have hle : sigmaP x ^ (-(9 / 2 : ℝ)) ≤ sigmaM x ^ (-(9 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (sigmaM_pos (abs_lt_one_of_mem_Ico hx))
      (sigmaM_le_sigmaP hx.1) (by norm_num)
  linarith

/-- `φ` is nondecreasing on `[0, 1)` (`(M)` Lemma 10.2, l. 3318). -/
theorem phi_monoOn : MonotoneOn phi (Ico 0 1) :=
  phi_strictMonoOn.monotoneOn

/-- `φ'` is nondecreasing on `[0, 1)` (`(M)` Lemma 10.2, l. 3318). -/
theorem dphi_monoOn : MonotoneOn dphi (Ico 0 1) :=
  monotoneOn_of_hasDerivAt_nonneg (convex_Ico 0 1)
    (fun _ hx => hasDerivAt_dphi (abs_lt_one_of_mem_Ico hx))
    (fun _ hx => ddphi_nonneg hx)

/-- `φ''` is nondecreasing on `[0, 1)` (`(M)` Lemma 10.2, l. 3318). -/
theorem ddphi_monoOn : MonotoneOn ddphi (Ico 0 1) :=
  monotoneOn_of_hasDerivAt_nonneg (convex_Ico 0 1)
    (fun _ hx => hasDerivAt_ddphi (abs_lt_one_of_mem_Ico hx))
    (fun _ hx => (d3phi_pos (abs_lt_one_of_mem_Ico hx)).le)

/-- `φ'''` is nondecreasing on `[0, 1)` (`(M)` Remark 10.15, l. 3847). -/
theorem d3phi_monoOn : MonotoneOn d3phi (Ico 0 1) :=
  monotoneOn_of_hasDerivAt_nonneg (convex_Ico 0 1)
    (fun _ hx => hasDerivAt_d3phi (abs_lt_one_of_mem_Ico hx))
    (fun _ hx => d4phi_nonneg hx)

/-- `y ↦ y φ(y)` is nondecreasing on `[0, 1)` (`(M)` Lemma 10.9 proof, l. 3553). -/
theorem mul_phi_monoOn : MonotoneOn (fun y => y * phi y) (Ico 0 1) := by
  intro a ha b hb hab
  exact mul_le_mul hab (phi_monoOn ha hb hab) (phi_nonneg ha) hb.1

/-! ## Lemma 10.3: `F`, `e`, `J`, and the substitution formula (`(M)` l. 3326–3375; `(C)` l. 518–532) -/

/-- `F'(x) = √(φ'(x)) > 0` on `(-1, 1)` (`(M)` Lemma 10.3(i), l. 3326). -/
theorem dF_pos {x : ℝ} (hx : |x| < 1) : 0 < dF x :=
  Real.sqrt_pos.mpr (dphi_pos hx)

/-- `F'` is even (`(M)` Lemma 10.3(i), l. 3326). -/
theorem dF_even (x : ℝ) : dF (-x) = dF x := by
  unfold dF
  rw [dphi_even]

/-- `F'` is nondecreasing on `[0, 1)` (`(M)` Lemma 10.3(i), l. 3326). -/
theorem dF_monoOn : MonotoneOn dF (Ico 0 1) := by
  intro a ha b hb hab
  exact Real.sqrt_le_sqrt (dphi_monoOn ha hb hab)

private lemma convexOn_of_hasDerivAt2_nonneg {D : Set ℝ} (hD : Convex ℝ D) {f f' f'' : ℝ → ℝ}
    (hd1 : ∀ x ∈ D, HasDerivAt f (f' x) x) (hd2 : ∀ x ∈ D, HasDerivAt f' (f'' x) x)
    (h0 : ∀ x ∈ D, 0 ≤ f'' x) : ConvexOn ℝ D f :=
  convexOn_of_hasDerivWithinAt2_nonneg hD
    (fun x hx => (hd1 x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd1 x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => (hd2 x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => h0 x (interior_subset hx))

private lemma hasDerivAt_dF_aux {x : ℝ} (hx : |x| < 1) : HasDerivAt dF (ddF x) x := by
  unfold dF ddF
  exact (hasDerivAt_dphi hx).sqrt (dphi_pos hx).ne'

/-- `F'(x) = dF x` on `(-1, 1)` (`(M)` Lemma 10.3(i), l. 3326). -/
theorem hasDerivAt_F {x : ℝ} (hx : |x| < 1) : HasDerivAt F (dF x) x := by
  unfold F
  have hsub : Set.uIcc 0 x ⊆ Ioo (-1) 1 := by
    intro z hz
    rw [mem_uIcc] at hz
    rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      exact ⟨by linarith [(abs_lt.mp hx).1], by linarith [(abs_lt.mp hx).2]⟩
  have hcont : ContinuousOn dF (Ioo (-1) 1) :=
    fun z hz => (hasDerivAt_dF_aux (abs_lt.mpr hz)).continuousAt.continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right
    (hcont.mono hsub).intervalIntegrable
    (hcont.stronglyMeasurableAtFilter isOpen_Ioo x (abs_lt.mp hx))
    (hasDerivAt_dF_aux hx).continuousAt

/-- `(F')'(x) = ddF x` on `(-1, 1)` (`(M)` l. 3537). -/
theorem hasDerivAt_dF {x : ℝ} (hx : |x| < 1) : HasDerivAt dF (ddF x) x :=
  hasDerivAt_dF_aux hx

/-- `F(0) = 0` (`(M)` l. 3324). -/
theorem F_zero : F 0 = 0 := by
  unfold F
  exact intervalIntegral.integral_same

/-- `F` is odd on `(-1, 1)` (`(M)` Lemma 10.3(i), l. 3326). -/
theorem F_odd {x : ℝ} (hx : |x| < 1) : F (-x) = -F x := by
  have _ := hx
  unfold F
  have h1 : (∫ z in (0 : ℝ)..x, dF z) = ∫ z in (0 : ℝ)..x, dF (-z) := by
    simp_rw [dF_even]
  rw [h1, intervalIntegral.integral_comp_neg, neg_zero, intervalIntegral.integral_symm]

/-- `F` is strictly increasing on `(-1, 1)` (`(M)` Lemma 10.3(i), l. 3326). -/
theorem F_strictMonoOn : StrictMonoOn F (Ioo (-1) 1) :=
  strictMonoOn_of_hasDerivAt_pos' (convex_Ioo (-1) 1)
    (fun _ hx => hasDerivAt_F (abs_lt.mpr hx))
    (fun _ hx => dF_pos (abs_lt.mpr hx))

/-- `F(x) > 0` for `x ∈ (0, 1)`. -/
theorem F_pos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < F x := by
  rw [← F_zero]
  exact F_strictMonoOn ⟨by norm_num, by norm_num⟩ ⟨ by linarith [hx.1], hx.2⟩ hx.1

/-- `F(x) ≥ 0` for `x ∈ [0, 1)`. -/
theorem F_nonneg {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : 0 ≤ F x := by
  rcases hx.1.eq_or_lt with rfl | hpos
  · rw [F_zero]
  · exact (F_pos ⟨hpos, hx.2⟩).le

/-- `F` is convex on `[0, 1)` (`(M)` Lemma 10.3(i), l. 3327). -/
theorem F_convexOn : ConvexOn ℝ (Ico 0 1) F :=
  convexOn_of_hasDerivAt2_nonneg (convex_Ico 0 1)
    (fun _ hx => hasDerivAt_F (abs_lt_one_of_mem_Ico hx))
    (fun _ hx => hasDerivAt_dF (abs_lt_one_of_mem_Ico hx))
    (fun _ hx => div_nonneg (ddphi_nonneg hx)
      (mul_nonneg zero_le_two (dF_pos (abs_lt_one_of_mem_Ico hx)).le))

private lemma F_le_mul_dF {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : F x ≤ x * dF x := by
  have hm : MonotoneOn (fun t => t * dF x - F t) (Icc 0 x) := by
    refine monotoneOn_of_hasDerivAt_nonneg (f' := fun t => dF x - dF t)
      (convex_Icc 0 x) (fun t ht => ?_) (fun t ht => ?_)
    · have ht' : |t| < 1 := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2, hx.2]⟩
      have hd : 1 * dF x - dF t = dF x - dF t := by ring
      rw [← hd]
      exact ((hasDerivAt_id t).mul_const (dF x)).sub (hasDerivAt_F ht')
    · have ht' : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2, hx.2]⟩
      linarith [dF_monoOn ht' hx ht.2]
  have h0 := hm ⟨le_rfl, hx.1⟩ ⟨hx.1, le_rfl⟩ hx.1
  linarith [F_zero]

private lemma hasDerivAt_alpha_aux {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt alpha (dalpha ρ) ρ := by
  unfold alpha
  have hne : ρ ≠ 0 := hρ.1.ne'
  have hd : (dF ρ * ρ - F ρ * 1) / ρ ^ 2 = dalpha ρ := by
    unfold dalpha
    field_simp
  rw [← hd]
  exact (hasDerivAt_F (abs_lt_one_of_mem_Ioo hρ)).div (hasDerivAt_id ρ) hne

/-- `α(x) = F(x) / x` is nondecreasing on `(0, 1)` (`(M)` Lemma 10.3(i), l. 3328). -/
theorem alpha_monoOn : MonotoneOn alpha (Ioo 0 1) := by
  refine monotoneOn_of_hasDerivAt_nonneg (convex_Ioo 0 1)
    (fun _ hx => hasDerivAt_alpha_aux hx) (fun x hx => ?_)
  unfold dalpha
  have hne : x ≠ 0 := hx.1.ne'
  have h1 : dF x / x - F x / x ^ 2 = (x * dF x - F x) / x ^ 2 := by
    field_simp
  rw [h1]
  exact div_nonneg (sub_nonneg.mpr (F_le_mul_dF ⟨hx.1.le, hx.2⟩)) (sq_nonneg x)

private lemma concaveOn_of_hasDerivAt2_nonpos {D : Set ℝ} (hD : Convex ℝ D) {f f' f'' : ℝ → ℝ}
    (hd1 : ∀ x ∈ D, HasDerivAt f (f' x) x) (hd2 : ∀ x ∈ D, HasDerivAt f' (f'' x) x)
    (h0 : ∀ x ∈ D, f'' x ≤ 0) : ConcaveOn ℝ D f :=
  concaveOn_of_hasDerivWithinAt2_nonpos hD
    (fun x hx => (hd1 x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd1 x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => (hd2 x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => h0 x (interior_subset hx))

private lemma rpow_neg_half_pow {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    a ^ (-((k : ℝ) / 2)) = (a ^ (-(1 / 2 : ℝ))) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
  congr 1
  ring

private lemma s0_nonneg : 0 ≤ s0 := Real.sqrt_nonneg _

private lemma s0_sq : s0 ^ 2 = Real.sqrt (1 / 2) :=
  Real.sq_sqrt (Real.sqrt_nonneg _)

private lemma s0_pow_four : s0 ^ 4 = 1 / 2 := by
  have h : s0 ^ 4 = (s0 ^ 2) ^ 2 := by ring
  rw [h, s0_sq, Real.sq_sqrt (by norm_num)]

private lemma s0_pos : 0 < s0 := by
  unfold s0
  positivity

private lemma pow_four_le_half_of_mem_Icc {s : ℝ} (hs : s ∈ Icc 0 s0) : s ^ 4 ≤ 1 / 2 := by
  rw [← s0_pow_four]
  exact pow_le_pow_left₀ hs.1 hs.2 4

private lemma pow_four_lt_one_of_mem_Icc {s : ℝ} (hs : s ∈ Icc 0 s0) : s ^ 4 < 1 := by
  linarith [pow_four_le_half_of_mem_Icc hs]

private noncomputable def uFun (s : ℝ) : ℝ :=
  1 + s ^ 6 * (1 - s ^ 4) ^ (-(3 / 2 : ℝ))

private noncomputable def duFun (s : ℝ) : ℝ :=
  6 * s ^ 5 * (1 - s ^ 4) ^ (-(5 / 2 : ℝ))

private noncomputable def dduFun (s : ℝ) : ℝ :=
  30 * s ^ 4 * (1 - s ^ 4) ^ (-(5 / 2 : ℝ)) + 60 * s ^ 8 * (1 - s ^ 4) ^ (-(7 / 2 : ℝ))

private noncomputable def deFun (s : ℝ) : ℝ :=
  duFun s / Real.sqrt (uFun s)

private noncomputable def ddeFun (s : ℝ) : ℝ :=
  (2 * uFun s * dduFun s - duFun s ^ 2) / (2 * uFun s * Real.sqrt (uFun s))

private lemma uFun_pos {s : ℝ} (hs : s ^ 4 < 1) : 0 < uFun s := by
  unfold uFun
  have hs6 : 0 ≤ s ^ 6 := by
    have : s ^ 6 = (s ^ 3) ^ 2 := by ring
    rw [this]
    exact sq_nonneg _
  have hr : 0 < (1 - s ^ 4) ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
  nlinarith

private lemma hasDerivAt_one_sub_pow_four (s : ℝ) :
    HasDerivAt (fun t => 1 - t ^ 4) (-4 * s ^ 3) s := by
  have hd : 0 - ((4 : ℕ) : ℝ) * s ^ (4 - 1) * 1 = -4 * s ^ 3 := by
    norm_num
  rw [← hd]
  exact (hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id s).pow 4)

private lemma hasDerivAt_one_sub_pow_four_rpow {s : ℝ} (hs : s ^ 4 < 1) (p : ℝ) :
    HasDerivAt (fun t => (1 - t ^ 4) ^ p) ((-4 * s ^ 3) * p * (1 - s ^ 4) ^ (p - 1)) s :=
  (hasDerivAt_one_sub_pow_four s).rpow_const (Or.inl (by linarith))

private lemma hasDerivAt_uFun {s : ℝ} (hs : s ^ 4 < 1) : HasDerivAt uFun (duFun s) s := by
  unfold uFun
  have h1 : (1 - s ^ 4) ^ (-(3 / 2 : ℝ)) = (1 - s ^ 4) * (1 - s ^ 4) ^ (-(5 / 2 : ℝ)) := by
    have hr := Real.rpow_one_add' (by linarith : 0 ≤ 1 - s ^ 4)
      (by norm_num : (1 : ℝ) + -(5 / 2 : ℝ) ≠ 0)
    norm_num at hr
    exact hr
  have hd : 0 + (((6 : ℕ) : ℝ) * s ^ (6 - 1) * 1 * (1 - s ^ 4) ^ (-(3 / 2 : ℝ)) +
      s ^ 6 * ((-4 * s ^ 3) * -(3 / 2 : ℝ) * (1 - s ^ 4) ^ (-(3 / 2 : ℝ) - 1))) = duFun s := by
    unfold duFun
    norm_num
    rw [h1]
    ring
  rw [← hd]
  exact (hasDerivAt_const s (1 : ℝ)).add
    (((hasDerivAt_id s).pow 6).mul (hasDerivAt_one_sub_pow_four_rpow hs (-(3 / 2))))

private lemma hasDerivAt_duFun {s : ℝ} (hs : s ^ 4 < 1) : HasDerivAt duFun (dduFun s) s := by
  unfold duFun
  have hd : 6 * (((5 : ℕ) : ℝ) * s ^ (5 - 1) * 1) * (1 - s ^ 4) ^ (-(5 / 2 : ℝ)) +
      6 * s ^ 5 * ((-4 * s ^ 3) * -(5 / 2 : ℝ) * (1 - s ^ 4) ^ (-(5 / 2 : ℝ) - 1)) =
      dduFun s := by
    unfold dduFun
    norm_num
    ring
  rw [← hd]
  exact (((hasDerivAt_id s).pow 5).const_mul 6).mul
    (hasDerivAt_one_sub_pow_four_rpow hs (-(5 / 2)))

private lemma hasDerivAt_eFun {s : ℝ} (hs : s ^ 4 < 1) : HasDerivAt eFun (deFun s) s := by
  unfold eFun
  have hu : Real.sqrt (uFun s) ≠ 0 := (Real.sqrt_pos.mpr (uFun_pos hs)).ne'
  have hd : 2 * (duFun s / (2 * Real.sqrt (uFun s))) = deFun s := by
    unfold deFun
    field_simp
  rw [← hd]
  exact ((hasDerivAt_uFun hs).sqrt (uFun_pos hs).ne').const_mul 2

private lemma hasDerivAt_deFun {s : ℝ} (hs : s ^ 4 < 1) : HasDerivAt deFun (ddeFun s) s := by
  unfold deFun
  have hu_pos : 0 < uFun s := uFun_pos hs
  have hsqrt_ne : Real.sqrt (uFun s) ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
  have hsq : Real.sqrt (uFun s) ^ 2 = uFun s := Real.sq_sqrt hu_pos.le
  have hd : (dduFun s * Real.sqrt (uFun s) - duFun s * (duFun s / (2 * Real.sqrt (uFun s)))) /
      Real.sqrt (uFun s) ^ 2 = ddeFun s := by
    unfold ddeFun
    have hu_ne : uFun s ≠ 0 := hu_pos.ne'
    field_simp
    linear_combination duFun s ^ 2 * hsq
  rw [← hd]
  exact (hasDerivAt_duFun hs).div ((hasDerivAt_uFun hs).sqrt hu_pos.ne') hsqrt_ne

private lemma eFun_nonneg (s : ℝ) : 0 ≤ eFun s := by
  unfold eFun
  positivity

private lemma hasDerivAt_J {t : ℝ} (ht : t ∈ Icc 0 s0) : HasDerivAt J (eFun t) t := by
  unfold J
  have hopen : IsOpen {s : ℝ | s ^ 4 < 1} :=
    isOpen_lt (continuous_id.pow 4) continuous_const
  have hsub : Set.uIcc 0 t ⊆ {s : ℝ | s ^ 4 < 1} := by
    intro s hs
    rw [mem_uIcc] at hs
    have hs_mem : s ∈ Icc 0 s0 := by
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1, h2.trans ht.2⟩
      · exact ⟨ht.1.trans h1, h2.trans (le_trans le_rfl s0_nonneg)⟩
    exact pow_four_lt_one_of_mem_Icc hs_mem
  have hcont : ContinuousOn eFun {s : ℝ | s ^ 4 < 1} :=
    fun s hs => (hasDerivAt_eFun hs).continuousAt.continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right
    (hcont.mono hsub).intervalIntegrable
    (hcont.stronglyMeasurableAtFilter hopen t (pow_four_lt_one_of_mem_Icc ht))
    (hasDerivAt_eFun (pow_four_lt_one_of_mem_Icc ht)).continuousAt

private lemma sOf_mem_Icc {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : sOf x ∈ Icc 0 s0 := by
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  unfold sOf s0
  apply Real.sqrt_le_sqrt
  apply Real.sqrt_le_sqrt
  linarith [hx.1]

private lemma sOf_pos {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : 0 < sOf x := by
  unfold sOf
  have h : 0 < (1 - x) / 2 := by linarith [hx.2]
  positivity

private lemma sOf_sq (x : ℝ) :
    sOf x ^ 2 = Real.sqrt (sigmaM x) :=
  Real.sq_sqrt (Real.sqrt_nonneg _)

private lemma sOf_pow_four {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    sOf x ^ 4 = sigmaM x := by
  have h : sOf x ^ 4 = (sOf x ^ 2) ^ 2 := by ring
  rw [h, sOf_sq x, Real.sq_sqrt (sigmaM_pos (abs_lt_one_of_mem_Ico hx)).le]

private lemma hasDerivAt_sOf {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    HasDerivAt sOf (-1 / (8 * sOf x ^ 3)) x := by
  change HasDerivAt (fun t => Real.sqrt (Real.sqrt ((1 - t) / 2))) (-1 / (8 * sOf x ^ 3)) x
  have hM : 0 < sigmaM x := sigmaM_pos (abs_lt_one_of_mem_Ico hx)
  have h1 : HasDerivAt (fun t => Real.sqrt ((1 - t) / 2)) (-1 / 2 / (2 * Real.sqrt (sigmaM x))) x :=
    (hasDerivAt_sigmaM x).sqrt hM.ne'
  have h2 := h1.sqrt (Real.sqrt_pos.mpr hM).ne'
  have hs_ne : sOf x ≠ 0 := (sOf_pos hx).ne'
  have hsq : Real.sqrt ((1 - x) / 2) = sOf x ^ 2 := (sOf_sq x).symm
  have hd : -1 / 2 / (2 * Real.sqrt (sigmaM x)) / (2 * Real.sqrt (Real.sqrt ((1 - x) / 2))) =
      -1 / (8 * sOf x ^ 3) := by
    change -1 / 2 / (2 * Real.sqrt ((1 - x) / 2)) / (2 * sOf x) = -1 / (8 * sOf x ^ 3)
    rw [hsq]
    field_simp
    ring
  rw [← hd]
  exact h2

private lemma eFun_sOf_div_eq_dF {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    eFun (sOf x) / (8 * sOf x ^ 3) = dF x := by
  set s := sOf x
  have hs_pos : 0 < s := sOf_pos hx
  have hs_mem : s ∈ Icc 0 s0 := sOf_mem_Icc hx
  have hs4 : s ^ 4 = sigmaM x := sOf_pow_four hx
  have hsP : 1 - s ^ 4 = sigmaP x := by
    rw [hs4]
    unfold sigmaM sigmaP
    ring
  have hM_rpow : sigmaM x ^ (-(3 / 2 : ℝ)) = (s ^ 6)⁻¹ := by
    rw [← hs4, ← Real.rpow_natCast s 4, ← Real.rpow_mul hs_pos.le]
    have he : ((4 : ℕ) : ℝ) * -(3 / 2 : ℝ) = -((6 : ℕ) : ℝ) := by norm_num
    rw [he, Real.rpow_neg hs_pos.le, Real.rpow_natCast]
  have hu_pos : 0 < uFun s := uFun_pos (pow_four_lt_one_of_mem_Icc hs_mem)
  have hu_sq : Real.sqrt (uFun s) ^ 2 = uFun s := Real.sq_sqrt hu_pos.le
  symm
  unfold dF
  rw [Real.sqrt_eq_iff_eq_sq (dphi_pos (abs_lt_one_of_mem_Ico hx)).le
    (div_nonneg (eFun_nonneg s) (by positivity))]
  change dphi x = (2 * Real.sqrt (uFun s) / (8 * s ^ 3)) ^ 2
  have hs_ne : s ≠ 0 := hs_pos.ne'
  unfold dphi uFun at hu_sq ⊢
  rw [hM_rpow, ← hsP]
  field_simp
  linear_combination -64 * hu_sq

/-- Substitution formula `F(x) = F(1) - J(s(x))` for `x ∈ [0, 1)` (`(M)` Lemma 10.3(ii), l. 3334;
`(C)` l. 521). -/
theorem F_eq_Fsup_sub_J {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : F x = Fsup - J (sOf x) := by
  have hd : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivAt (fun z => F z - (Fsup - J (sOf z))) 0 t := by
    intro t ht
    have hcomp : HasDerivAt (fun z => J (sOf z)) (eFun (sOf t) * (-1 / (8 * sOf t ^ 3))) t :=
      (hasDerivAt_J (sOf_mem_Icc ht)).comp t (hasDerivAt_sOf ht)
    have h0 : dF t - (0 - eFun (sOf t) * (-1 / (8 * sOf t ^ 3))) = 0 := by
      rw [← eFun_sOf_div_eq_dF ht]
      ring
    rw [← h0]
    exact (hasDerivAt_F (abs_lt_one_of_mem_Ico ht)).sub ((hasDerivAt_const t Fsup).sub hcomp)
  have hm1 : MonotoneOn (fun z => F z - (Fsup - J (sOf z))) (Ico 0 1) :=
    monotoneOn_of_hasDerivAt_nonneg (convex_Ico 0 1) hd (fun _ _ => le_rfl)
  have hm2 : MonotoneOn (fun z => -(F z - (Fsup - J (sOf z)))) (Ico 0 1) :=
    monotoneOn_of_hasDerivAt_nonneg (f' := fun _ => -0) (convex_Ico 0 1)
      (fun t ht => (hd t ht).neg) (fun _ _ => by norm_num)
  have h0_mem : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  have hs0 : sOf 0 = s0 := by
    unfold sOf s0
    norm_num
  have hval0 : F 0 - (Fsup - J (sOf 0)) = 0 := by
    rw [F_zero, hs0]
    unfold Fsup
    ring
  have hle1 := hm1 h0_mem hx hx.1
  have hle2 := hm2 h0_mem hx hx.1
  linarith

/-- `F(x) ≤ F(1)` for `x ∈ [0, 1)` (`(M)` Lemma 10.3(ii), l. 3338). -/
theorem F_le_Fsup {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : F x ≤ Fsup := by
  rw [F_eq_Fsup_sub_J hx]
  have hJ : 0 ≤ J (sOf x) :=
    intervalIntegral.integral_nonneg (Real.sqrt_nonneg _) (fun s _ => eFun_nonneg s)
  linarith

/-- `e` is continuous on `[0, 2^{-1/4}]` (`(M)` Lemma 10.3(ii), l. 3355). -/
theorem eFun_continuousOn : ContinuousOn eFun (Icc 0 s0) :=
  fun _ hs => (hasDerivAt_eFun (pow_four_lt_one_of_mem_Icc hs)).continuousAt.continuousWithinAt

/-- `e` is nondecreasing on `[0, 2^{-1/4}]` (`(M)` Lemma 10.3(iii), l. 3340). -/
theorem eFun_monoOn : MonotoneOn eFun (Icc 0 s0) := by
  refine monotoneOn_of_hasDerivAt_nonneg (convex_Icc 0 s0)
    (fun _ hs => hasDerivAt_eFun (pow_four_lt_one_of_mem_Icc hs)) (fun s hs => ?_)
  unfold deFun duFun
  have hs0' : 0 ≤ s := hs.1
  have hr : 0 < (1 - s ^ 4) ^ (-(5 / 2 : ℝ)) :=
    Real.rpow_pos_of_pos (by linarith [pow_four_lt_one_of_mem_Icc hs]) _
  positivity

/-- `e` is convex on `[0, 2^{-1/4}]` (`(M)` Lemma 10.3(iii), l. 3340). -/
theorem eFun_convexOn : ConvexOn ℝ (Icc 0 s0) eFun := by
  refine convexOn_of_hasDerivAt2_nonneg (convex_Icc 0 s0)
    (fun _ hs => hasDerivAt_eFun (pow_four_lt_one_of_mem_Icc hs))
    (fun _ hs => hasDerivAt_deFun (pow_four_lt_one_of_mem_Icc hs))
    (fun s hs => ?_)
  unfold ddeFun
  have hu_pos : 0 < uFun s := uFun_pos (pow_four_lt_one_of_mem_Icc hs)
  refine div_nonneg ?_ (by positivity)
  have hs0' : 0 ≤ s := hs.1
  have hs4 : s ^ 4 ≤ 1 / 2 := pow_four_le_half_of_mem_Icc hs
  have hs2 : s ^ 2 ≤ 3 / 4 := by
    have : (s ^ 2) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
      calc (s ^ 2) ^ 2 = s ^ 4 := by ring
        _ ≤ 1 / 2 := hs4
        _ ≤ (3 / 4 : ℝ) ^ 2 := by norm_num
    exact le_of_sq_le_sq this (by norm_num)
  have ha : 0 ≤ 1 - s ^ 4 := by linarith
  set w := (1 - s ^ 4) ^ (-(1 / 2 : ℝ))
  have hw0 : 0 ≤ w := Real.rpow_nonneg ha _
  have hw_le : w ≤ 3 / 2 := by
    have h1 : w ≤ (4 / 9 : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (by norm_num)
    have h2 : (4 / 9 : ℝ) ^ (-(1 / 2 : ℝ)) = 3 / 2 := by
      have h49 : (4 / 9 : ℝ) = (2 / 3 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h49, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  have hw3 : (1 - s ^ 4) ^ (-(3 / 2 : ℝ)) = w ^ 3 := rpow_neg_half_pow ha 3
  have hw5 : (1 - s ^ 4) ^ (-(5 / 2 : ℝ)) = w ^ 5 := rpow_neg_half_pow ha 5
  have hw7 : (1 - s ^ 4) ^ (-(7 / 2 : ℝ)) = w ^ 7 := rpow_neg_half_pow ha 7
  have hid : 2 * uFun s * dduFun s - duFun s ^ 2 =
      60 * s ^ 4 * w ^ 5 + 60 * s ^ 10 * w ^ 8 + 120 * s ^ 14 * w ^ 10 +
      12 * s ^ 8 * w ^ 7 * (10 - 3 * s ^ 2 * w ^ 3) := by
    unfold uFun dduFun duFun
    rw [hw3, hw5, hw7]
    ring
  rw [hid]
  have hw3_le : w ^ 3 ≤ (3 / 2) ^ 3 := pow_le_pow_left₀ hw0 hw_le 3
  have hsw : 0 ≤ 10 - 3 * s ^ 2 * w ^ 3 := by
    have : s ^ 2 * w ^ 3 ≤ (3 / 4) * (3 / 2) ^ 3 :=
      mul_le_mul hs2 hw3_le (by positivity) (by norm_num)
    linarith
  positivity

/-- `e(2^{-1/4}) = 2√2` (`(M)` Lemma 10.3(iii), l. 3340). -/
theorem eFun_s0 : eFun s0 = 2 * Real.sqrt 2 := by
  unfold eFun
  have h1 : 1 - s0 ^ 4 = s0 ^ 4 := by linarith [s0_pow_four]
  have h2 : (s0 ^ 4) ^ (-(3 / 2 : ℝ)) = (s0 ^ 6)⁻¹ := by
    rw [← Real.rpow_natCast s0 4, ← Real.rpow_mul s0_nonneg]
    have he : ((4 : ℕ) : ℝ) * -(3 / 2 : ℝ) = -((6 : ℕ) : ℝ) := by norm_num
    rw [he, Real.rpow_neg s0_nonneg, Real.rpow_natCast]
  have hs6 : s0 ^ 6 ≠ 0 := pow_ne_zero 6 s0_pos.ne'
  rw [h1, h2, mul_inv_cancel₀ hs6, (by norm_num : (1 : ℝ) + 1 = 2)]

/-- For any `z_-, z_+ ∈ (-1, 1)`, the half-gap `|F(z_+) - F(z_-)| / 2` lies in the range `F([0, 1))`
(`(M)` Lemma 10.8 proof, l. 3508). -/
theorem exists_F_eq_half_gap {zm zp : ℝ} (hzm : |zm| < 1) (hzp : |zp| < 1) :
    ∃ x0 ∈ Ico (0 : ℝ) 1, F x0 = |F zp - F zm| / 2 := by
  set b := max |zm| |zp|
  have hb0 : 0 ≤ b := le_max_of_le_left (abs_nonneg zm)
  have hb1 : b < 1 := max_lt hzm hzp
  have hb_mem : b ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hb1⟩
  have hnb_mem : -b ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hzm_mem : zm ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp hzm
  have hzp_mem : zp ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp hzp
  have hzm_le : |zm| ≤ b := le_max_left _ _
  have hzp_le : |zp| ≤ b := le_max_right _ _
  have hFm_hi : F zm ≤ F b := F_strictMonoOn.monotoneOn hzm_mem hb_mem (le_of_max_le_left hzm_le)
  have hFm_lo : -F b ≤ F zm := by
    rw [← F_odd (abs_lt.mpr hb_mem)]
    exact F_strictMonoOn.monotoneOn hnb_mem hzm_mem (by linarith [(abs_le.mp hzm_le).1])
  have hFp_hi : F zp ≤ F b := F_strictMonoOn.monotoneOn hzp_mem hb_mem (le_of_max_le_left hzp_le)
  have hFp_lo : -F b ≤ F zp := by
    rw [← F_odd (abs_lt.mpr hb_mem)]
    exact F_strictMonoOn.monotoneOn hnb_mem hzp_mem (by linarith [(abs_le.mp hzp_le).1])
  have hgap : |F zp - F zm| / 2 ∈ Icc (F 0) (F b) := by
    rw [F_zero]
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ two_pos, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hcont : ContinuousOn F (Icc 0 b) :=
    fun x hx => (hasDerivAt_F (abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2, hb1]⟩)).continuousAt.continuousWithinAt
  obtain ⟨x0, hx0, hFx0⟩ := intermediate_value_Icc hb0 hcont hgap
  exact ⟨x0, ⟨hx0.1, lt_of_le_of_lt hx0.2 hb1⟩, hFx0⟩

/-! ## Lemma 10.4: concavity of `w = 1/F'` (`(M)` l. 3376–3393) -/

private noncomputable def dwFun (x : ℝ) : ℝ :=
  -ddphi x / (2 * dphi x * dF x)

private noncomputable def ddwFun (x : ℝ) : ℝ :=
  (3 * ddphi x ^ 2 - 2 * dphi x * d3phi x) / (4 * dphi x ^ 2 * dF x)

private lemma hasDerivAt_wFun {x : ℝ} (hx : |x| < 1) : HasDerivAt wFun (dwFun x) x := by
  unfold wFun
  have hdF_ne : dF x ≠ 0 := (dF_pos hx).ne'
  have hsq : dF x ^ 2 = dphi x := Real.sq_sqrt (dphi_pos hx).le
  have hd : (0 * dF x - 1 * ddF x) / dF x ^ 2 = dwFun x := by
    unfold dwFun ddF
    rw [hsq]
    have hdphi_ne : dphi x ≠ 0 := (dphi_pos hx).ne'
    field_simp
    ring
  rw [← hd]
  exact (hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_dF hx) hdF_ne

private lemma hasDerivAt_dwFun {x : ℝ} (hx : |x| < 1) : HasDerivAt dwFun (ddwFun x) x := by
  unfold dwFun
  have hdF_ne : dF x ≠ 0 := (dF_pos hx).ne'
  have hdphi_ne : dphi x ≠ 0 := (dphi_pos hx).ne'
  have hsq : dF x ^ 2 = dphi x := Real.sq_sqrt (dphi_pos hx).le
  have hd_denom : HasDerivAt (fun t => 2 * dphi t * dF t)
      (2 * ddphi x * dF x + 2 * dphi x * ddF x) x :=
    ((hasDerivAt_dphi hx).const_mul 2).mul (hasDerivAt_dF hx)
  have hd : (-d3phi x * (2 * dphi x * dF x) -
      -ddphi x * (2 * ddphi x * dF x + 2 * dphi x * ddF x)) /
      (2 * dphi x * dF x) ^ 2 = ddwFun x := by
    unfold ddwFun ddF
    field_simp
    linear_combination -4 * ddphi x ^ 2 * hsq
  rw [← hd]
  exact ((hasDerivAt_ddphi hx).neg).div hd_denom (by positivity)

/-- `w = 1 / F' = (φ')^{-1/2}` is concave on `(-1, 1)` (`(M)` Lemma 10.4, l. 3376). -/
theorem wFun_concaveOn : ConcaveOn ℝ (Ioo (-1) 1) wFun := by
  refine concaveOn_of_hasDerivAt2_nonpos (convex_Ioo (-1) 1)
    (fun _ hx => hasDerivAt_wFun (abs_lt.mpr hx))
    (fun _ hx => hasDerivAt_dwFun (abs_lt.mpr hx))
    (fun x hx => ?_)
  unfold ddwFun
  have hx' : |x| < 1 := abs_lt.mpr hx
  have hdF_pos : 0 < dF x := dF_pos hx'
  have hdphi_pos : 0 < dphi x := dphi_pos hx'
  refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
  have hM : 0 ≤ sigmaM x := (sigmaM_pos hx').le
  have hP : 0 ≤ sigmaP x := (sigmaP_pos hx').le
  set u := sigmaM x ^ (-(1 / 2 : ℝ))
  set v := sigmaP x ^ (-(1 / 2 : ℝ))
  have hu0 : 0 ≤ u := Real.rpow_nonneg hM _
  have hv0 : 0 ≤ v := Real.rpow_nonneg hP _
  have hu3 : sigmaM x ^ (-(3 / 2 : ℝ)) = u ^ 3 := rpow_neg_half_pow hM 3
  have hv3 : sigmaP x ^ (-(3 / 2 : ℝ)) = v ^ 3 := rpow_neg_half_pow hP 3
  have hu5 : sigmaM x ^ (-(5 / 2 : ℝ)) = u ^ 5 := rpow_neg_half_pow hM 5
  have hv5 : sigmaP x ^ (-(5 / 2 : ℝ)) = v ^ 5 := rpow_neg_half_pow hP 5
  have hu7 : sigmaM x ^ (-(7 / 2 : ℝ)) = u ^ 7 := rpow_neg_half_pow hM 7
  have hv7 : sigmaP x ^ (-(7 / 2 : ℝ)) = v ^ 7 := rpow_neg_half_pow hP 7
  have hid : 2 * dphi x * d3phi x - 3 * ddphi x ^ 2 =
      (3 * u ^ 10 + 30 * u ^ 7 * v ^ 3 + 54 * u ^ 5 * v ^ 5 + 30 * u ^ 3 * v ^ 7 + 3 * v ^ 10) /
        4096 := by
    unfold dphi ddphi d3phi
    rw [hu3, hv3, hu5, hv5, hu7, hv7]
    ring
  have hpos : 0 ≤ 2 * dphi x * d3phi x - 3 * ddphi x ^ 2 := by
    rw [hid]
    positivity
  linarith

/-! ## Lemma 10.5: nonnegativity of `Φ` and `K = M + Φ(M)` (`(M)` l. 3399–3411) -/

/-- `F(x)^2 ≤ x φ(x)` for `x ∈ [0, 1)` (`(M)` Lemma 10.5, l. 3407). -/
theorem F_sq_le_mul_phi {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : F x ^ 2 ≤ x * phi x := by
  rcases hx.1.eq_or_lt with rfl | hpos
  · rw [F_zero]
    norm_num
  · have hm : MonotoneOn (fun t => F x ^ 2 * t - 2 * F x * x * F t + x ^ 2 * phi t) (Icc 0 x) := by
      refine monotoneOn_of_hasDerivAt_nonneg
        (f' := fun t => F x ^ 2 * 1 - 2 * F x * x * dF t + x ^ 2 * dphi t)
        (convex_Icc 0 x) (fun t ht => ?_) (fun t ht => ?_)
      · have ht' : |t| < 1 := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2, hx.2]⟩
        exact (((hasDerivAt_id t).const_mul (F x ^ 2)).sub
          ((hasDerivAt_F ht').const_mul (2 * F x * x))).add
          ((hasDerivAt_phi ht').const_mul (x ^ 2))
      · have ht' : |t| < 1 := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2, hx.2]⟩
        have hsq : dF t ^ 2 = dphi t := Real.sq_sqrt (dphi_pos ht').le
        have hid : F x ^ 2 * 1 - 2 * F x * x * dF t + x ^ 2 * dphi t = (F x - x * dF t) ^ 2 := by
          rw [← hsq]
          ring
        rw [hid]
        exact sq_nonneg _
    have h0 := hm ⟨le_rfl, hx.1⟩ ⟨hx.1, le_rfl⟩ hx.1
    simp only [F_zero, phi_zero, mul_zero, sub_zero, add_zero] at h0
    have h1 : 0 ≤ x * (x * phi x - F x ^ 2) := by linarith
    have h2 := nonneg_of_mul_nonneg_right h1 hpos
    linarith

/-- `Φ(F(x)^2) = x φ(x) - F(x)^2 ≥ 0` for `x ∈ [0, 1)` (`(M)` Lemma 10.5, l. 3399). -/
theorem PhiF_nonneg {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : 0 ≤ PhiF x :=
  sub_nonneg.mpr (F_sq_le_mul_phi hx)

/-- `K(ρ) = M(ρ) + Φ(M(ρ))` (`(M)` Lemma 10.5, l. 3405). -/
theorem K_eq_M_add_PhiM (ρ : ℝ) : K ρ = M ρ + PhiM ρ := by
  unfold PhiM
  ring

/-! ## Properties of `PhiHat`, `Theta`, `R`, `Z`, `Gamma`, `Q`, `Xi±` (`(M)` Sections 10.4–10.5) -/

/-- `Φ̂(ρ, v) ≥ 0`. -/
theorem PhiHat_nonneg (ρ v : ℝ) : 0 ≤ PhiHat ρ v :=
  le_max_left 0 _

/-- `Φ̂(ρ, v) ≥ Φ(M(ρ)) + p_*(ρ) (v - M(ρ))`. -/
theorem PhiHat_ge_linear (ρ v : ℝ) : PhiM ρ + pstar ρ * (v - M ρ) ≤ PhiHat ρ v :=
  le_max_right 0 _

/-- `Φ̂(ρ, ·)` is convex on `ℝ` (`(M)` Lemma 10.9, l. 3525–3529). -/
theorem PhiHat_convexOn (ρ : ℝ) : ConvexOn ℝ univ (PhiHat ρ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul, PhiHat]
  refine max_le (by positivity) ?_
  have hx := le_max_right 0 (PhiM ρ + pstar ρ * (x - M ρ))
  have hy := le_max_right 0 (PhiM ρ + pstar ρ * (y - M ρ))
  have h1 := mul_le_mul_of_nonneg_left hx ha
  have h2 := mul_le_mul_of_nonneg_left hy hb
  have hlin : PhiM ρ + pstar ρ * (a * x + b * y - M ρ) =
      a * (PhiM ρ + pstar ρ * (x - M ρ)) + b * (PhiM ρ + pstar ρ * (y - M ρ)) := by
    linear_combination (PhiM ρ - pstar ρ * M ρ) * hab.symm
  linarith

/-- `Φ̂(ρ, ·)` is nondecreasing when `p_*(ρ) ≥ 0` (`(M)` Lemma 10.9, l. 3525–3529). -/
theorem PhiHat_mono {ρ : ℝ} (hps : 0 ≤ pstar ρ) : Monotone (PhiHat ρ) := by
  intro a b hab
  unfold PhiHat
  exact max_le_max le_rfl (by nlinarith)

/-- From `Γ(ρ, y) ≥ 0` and `y ∈ [0, 1)`, `Φ̂(ρ, F(y)^2) ≤ Φ(F(y)^2) = y φ(y) - F(y)^2`
(`(M)` Lemma 10.9, (10.6), l. 3522–3558). -/
theorem PhiHat_F_sq_le_PhiF {ρ y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) (hG : 0 ≤ Gamma ρ y) :
    PhiHat ρ (F y ^ 2) ≤ PhiF y := by
  unfold PhiHat
  refine max_le (PhiF_nonneg hy) ?_
  unfold Gamma PhiF at *
  linarith

/-- `Θ(ρ, -x) = Θ(ρ, x)` for `|x| < 1` (`(M)` l. 3645). -/
theorem Theta_even (ρ : ℝ) {x : ℝ} (hx : |x| < 1) : Theta ρ (-x) = Theta ρ x := by
  unfold Theta
  rw [F_odd hx, neg_sq]

/-- `R(ρ, -x) = -R(ρ, x)` for `|x| < 1` (`(M)` l. 3645). -/
theorem R_odd (ρ : ℝ) {x : ℝ} (hx : |x| < 1) : R ρ (-x) = -R ρ x := by
  unfold R
  rw [F_odd hx]
  ring

/-- `Z(ρ, -x) = Z(ρ, x)` (`(M)` l. 3645). -/
theorem Z_even (ρ x : ℝ) : Z ρ (-x) = Z ρ x := by
  unfold Z
  rw [D_neg]

/-- `P_0(ρ, -x) = P_0(ρ, x)` for `|x| < 1` (`(M)` l. 3645). -/
theorem P0_even (ρ : ℝ) {x : ℝ} (hx : |x| < 1) : P0 ρ (-x) = P0 ρ x := by
  unfold P0
  rw [Theta_even ρ hx, R_odd ρ hx, Z_even, neg_sq]

/-- `ϖ(-x) = ϖ(x)` (`(M)` l. 3645). -/
theorem varpi_even (x : ℝ) : varpi (-x) = varpi x := by
  unfold varpi
  rw [abs_neg]

/-- `P_β(ρ, -x) = P_β(ρ, x)` for `|x| < 1` (`(M)` l. 3645). -/
theorem Pbeta_even (ρ : ℝ) {x : ℝ} (hx : |x| < 1) : Pbeta ρ (-x) = Pbeta ρ x := by
  unfold Pbeta
  rw [Theta_even ρ hx, varpi_even, R_odd ρ hx, Z_even, neg_sq]

/-- `Q(ρ, -x) = Q(ρ, x)` for `|x| < 1` (`(M)` l. 3645). -/
theorem Q_even (ρ : ℝ) {x : ℝ} (hx : |x| < 1) : Q ρ (-x) = Q ρ x := by
  unfold Q Qw
  rw [Theta_even ρ hx, varpi_even, R_odd ρ hx, Z_even, neg_sq]

/-- `Θ(ρ, ρ) = 0` (`(M)` l. 3645). -/
theorem Theta_self (ρ : ℝ) : Theta ρ ρ = 0 := by
  unfold Theta M
  ring

/-- `R(ρ, ρ) = 0` for `ρ ≠ 0` (`(M)` l. 3645). -/
theorem R_self {ρ : ℝ} (hρ : ρ ≠ 0) : R ρ ρ = 0 := by
  unfold R alpha
  rw [div_mul_cancel₀ _ hρ, sub_self]

/-- `Z(ρ, ρ) = 0` (`(M)` l. 3645). -/
theorem Z_self (ρ : ℝ) : Z ρ ρ = 0 := by
  unfold Z
  ring

/-- `Γ(ρ, ρ) = 0` (`(M)` l. 3536). -/
theorem Gamma_self (ρ : ℝ) : Gamma ρ ρ = 0 := by
  unfold Gamma PhiM K M
  ring

/-- `Γ'(ρ, ρ) = 0` for `ρ ∈ (0, 1)` (`(M)` l. 3536). -/
theorem Gamma1_self {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) : Gamma1 ρ ρ = 0 := by
  have hdM : dM ρ ≠ 0 := by
    unfold dM
    have hF := F_pos hρ
    have hdF := dF_pos (abs_lt.mpr ⟨by linarith [hρ.1], hρ.2⟩)
    positivity
  have hTh : Theta1 ρ = dM ρ := rfl
  unfold Gamma1 pstar
  rw [hTh, add_sub_cancel, div_mul_cancel₀ _ hdM]
  ring

/-- `Q_w(ρ, ρ) = 0` for `ρ ≠ 0` (`(M)` l. 3657). -/
theorem Qw_self (w : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) : Qw w ρ ρ = 0 := by
  unfold Qw
  rw [Theta_self, R_self hρ, Z_self]
  ring

/-- `Q_w'(ρ, ρ) = 0` for `ρ ∈ (0, 1)` (`(M)` l. 3658). -/
theorem Qw1_self (w : ℝ) {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) : Qw1 w ρ ρ = 0 := by
  have hphi : phi ρ ≠ 0 := (phi_pos hρ).ne'
  unfold Qw1
  rw [Theta_self, R_self hρ.1.ne']
  unfold Theta1 Z1 lam dM
  field_simp
  ring

/-- `Ξ_+(ρ, ρ) = 0` for `ρ ≠ 0` (`(M)` l. 3694). -/
theorem XiMinus_self {ρ : ℝ} (hρ : ρ ≠ 0) : XiMinus ρ ρ = 0 := by
  unfold XiMinus
  rw [Theta_self, R_self hρ]
  ring

/-- `Ξ_-(ρ, ρ) = 0` for `ρ ≠ 0` (`(M)` l. 3694). -/
theorem XiPlus_self {ρ : ℝ} (hρ : ρ ≠ 0) : XiPlus ρ ρ = 0 := by
  unfold XiPlus
  rw [Theta_self, R_self hρ]
  ring

/-! ## `x`-derivatives and `ρ`-derivatives (`(C)` l. 536–551) -/

private lemma hasDerivAt_Theta (ρ : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (Theta ρ) (Theta1 x) x := by
  unfold Theta
  have hd : ((2 : ℕ) : ℝ) * F x ^ (2 - 1) * dF x = Theta1 x := by
    unfold Theta1
    norm_num
  rw [← hd]
  exact ((hasDerivAt_F hx).pow 2).sub_const (M ρ)

private lemma hasDerivAt_Theta1 {x : ℝ} (hx : |x| < 1) :
    HasDerivAt Theta1 (Theta2 x) x := by
  unfold Theta1
  have hsq : dF x ^ 2 = dphi x := Real.sq_sqrt (dphi_pos hx).le
  have hd : 2 * dF x * dF x + 2 * F x * ddF x = Theta2 x := by
    unfold Theta2
    linear_combination 2 * hsq
  rw [← hd]
  exact ((hasDerivAt_F hx).const_mul 2).mul (hasDerivAt_dF hx)

private lemma hasDerivAt_R (ρ : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (R ρ) (R1 ρ x) x := by
  unfold R
  have hd : dF x - alpha ρ * 1 = R1 ρ x := by
    unfold R1
    ring
  rw [← hd]
  exact (hasDerivAt_F hx).sub ((hasDerivAt_id x).const_mul (alpha ρ))

private lemma hasDerivAt_R1 (ρ : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (R1 ρ) (ddF x) x := by
  unfold R1
  exact (hasDerivAt_dF hx).sub_const (alpha ρ)

private lemma hasDerivAt_Z (ρ : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (Z ρ) (Z1 ρ x) x := by
  unfold Z
  have hd : lam ρ * (-phi x) = Z1 ρ x := by
    unfold Z1
    ring
  rw [← hd]
  exact ((hasDerivAt_D hx).sub_const (Spec.D ρ)).const_mul (lam ρ)

private lemma hasDerivAt_Z1 (ρ : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (Z1 ρ) (Z2 ρ x) x := by
  unfold Z1 Z2
  exact (hasDerivAt_phi hx).const_mul (-lam ρ)

/-- `(Γ(ρ, ·))'(y) = Gamma1 ρ y` on `(-1, 1)` (`(M)` l. 3536). -/
theorem hasDerivAt_Gamma (ρ : ℝ) {y : ℝ} (hy : |y| < 1) :
    HasDerivAt (Gamma ρ) (Gamma1 ρ y) y := by
  unfold Gamma
  have hd : 1 * phi y + y * dphi y - (1 + pstar ρ) * (((2 : ℕ) : ℝ) * F y ^ (2 - 1) * dF y) =
      Gamma1 ρ y := by
    unfold Gamma1 Theta1
    norm_num
  rw [← hd]
  exact ((((hasDerivAt_id y).mul (hasDerivAt_phi hy)).sub
    (((hasDerivAt_F hy).pow 2).const_mul (1 + pstar ρ))).sub_const (PhiM ρ)).add_const
    (pstar ρ * M ρ)

/-- `(Γ'(ρ, ·))'(y) = Gamma2 ρ y` on `(-1, 1)` (`(M)` l. 3537). -/
theorem hasDerivAt_Gamma1 (ρ : ℝ) {y : ℝ} (hy : |y| < 1) :
    HasDerivAt (Gamma1 ρ) (Gamma2 ρ y) y := by
  unfold Gamma1
  have hd : dphi y + (1 * dphi y + y * ddphi y) - (1 + pstar ρ) * Theta2 y = Gamma2 ρ y := by
    unfold Gamma2
    ring
  rw [← hd]
  exact ((hasDerivAt_phi hy).add ((hasDerivAt_id y).mul (hasDerivAt_dphi hy))).sub
    ((hasDerivAt_Theta1 hy).const_mul (1 + pstar ρ))

/-- `(l_M(ρ, ·))'(y) = p_*(ρ) Θ'(y)` on `(-1, 1)` (`continuation.py` l. 169). -/
theorem hasDerivAt_lM (ρ : ℝ) {y : ℝ} (hy : |y| < 1) :
    HasDerivAt (lM ρ) (pstar ρ * Theta1 y) y := by
  unfold lM
  exact ((hasDerivAt_Theta ρ hy).const_mul (pstar ρ)).const_add (PhiM ρ)

/-- `(P_0(ρ, ·))'(x) = P01 ρ x` on `(-1, 1)` (`continuation.py` l. 171). -/
theorem hasDerivAt_P0 (ρ : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (P0 ρ) (P01 ρ x) x := by
  unfold P0
  have hd : Theta1 x - ((2 : ℕ) : ℝ) * R ρ x ^ (2 - 1) * R1 ρ x + Z1 ρ x = P01 ρ x := by
    unfold P01
    norm_num
  rw [← hd]
  exact ((hasDerivAt_Theta ρ hx).sub ((hasDerivAt_R ρ hx).pow 2)).add (hasDerivAt_Z ρ hx)

/-- `(Q_w(ρ, ·))'(x) = Qw1 w ρ x` on `(-1, 1)` (`continuation.py` l. 152). -/
theorem hasDerivAt_Qw (w ρ : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (Qw w ρ) (Qw1 w ρ x) x := by
  unfold Qw
  have hd : Theta1 x - w * (((2 : ℕ) : ℝ) * R ρ x ^ (2 - 1) * R1 ρ x) + Z1 ρ x -
      (C0 : ℝ) * (((2 : ℕ) : ℝ) * Theta ρ x ^ (2 - 1) * Theta1 x) = Qw1 w ρ x := by
    unfold Qw1
    norm_num
    ring
  rw [← hd]
  exact (((hasDerivAt_Theta ρ hx).sub (((hasDerivAt_R ρ hx).pow 2).const_mul w)).add
    (hasDerivAt_Z ρ hx)).sub (((hasDerivAt_Theta ρ hx).pow 2).const_mul (C0 : ℝ))

/-- `(Q_w'(ρ, ·))'(x) = Qw2 w ρ x` on `(-1, 1)` (`continuation.py` l. 154–155). -/
theorem hasDerivAt_Qw1 (w ρ : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (Qw1 w ρ) (Qw2 w ρ x) x := by
  unfold Qw1
  have hd : Theta2 x - (2 * w * R1 ρ x * R1 ρ x + 2 * w * R ρ x * ddF x) + Z2 ρ x -
      (2 * (C0 : ℝ) * Theta1 x * Theta1 x + 2 * (C0 : ℝ) * Theta ρ x * Theta2 x) = Qw2 w ρ x := by
    unfold Qw2
    ring
  rw [← hd]
  exact (((hasDerivAt_Theta1 hx).sub
    (((hasDerivAt_R ρ hx).const_mul (2 * w)).mul (hasDerivAt_R1 ρ hx))).add
    (hasDerivAt_Z1 ρ hx)).sub
    (((hasDerivAt_Theta ρ hx).const_mul (2 * (C0 : ℝ))).mul (hasDerivAt_Theta1 hx))

/-- `(Ξ_+(ρ, ·))'(x) = XiMinus1 ρ x` on `(-1, 1)` (`continuation.py` l. 157). -/
theorem hasDerivAt_XiMinus (ρ : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (XiMinus ρ) (XiMinus1 ρ x) x := by
  unfold XiMinus XiMinus1
  exact ((hasDerivAt_Theta ρ hx).const_mul (k0 : ℝ)).sub (hasDerivAt_R ρ hx)

/-- `(Ξ_-(ρ, ·))'(x) = XiPlus1 ρ x` on `(-1, 1)` (`continuation.py` l. 159). -/
theorem hasDerivAt_XiPlus (ρ : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (XiPlus ρ) (XiPlus1 ρ x) x := by
  unfold XiPlus XiPlus1
  exact ((hasDerivAt_Theta ρ hx).const_mul (k0 : ℝ)).add (hasDerivAt_R ρ hx)

/-- `M'(ρ) = dM ρ` on `(0, 1)` (`continuation.py` l. 91). -/
theorem hasDerivAt_M {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) : HasDerivAt M (dM ρ) ρ := by
  unfold M
  have hd : ((2 : ℕ) : ℝ) * F ρ ^ (2 - 1) * dF ρ = dM ρ := by
    unfold dM
    norm_num
  rw [← hd]
  exact (hasDerivAt_F (abs_lt_one_of_mem_Ioo hρ)).pow 2

private lemma dM_pos {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) : 0 < dM ρ := by
  unfold dM
  have hF := F_pos hρ
  have hdF := dF_pos (abs_lt_one_of_mem_Ioo hρ)
  positivity

/-- `(Φ(M))'(ρ) = p_*(ρ) M'(ρ)` on `(0, 1)` (`(C)` l. 545). -/
theorem hasDerivAt_PhiM {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) : HasDerivAt PhiM (dPhiM ρ) ρ := by
  unfold PhiM K
  have hdM : dM ρ ≠ 0 := (dM_pos hρ).ne'
  have hd : (1 * phi ρ + ρ * dphi ρ) - dM ρ = dPhiM ρ := by
    unfold dPhiM pstar
    field_simp
  rw [← hd]
  exact ((hasDerivAt_id ρ).mul (hasDerivAt_phi (abs_lt_one_of_mem_Ioo hρ))).sub (hasDerivAt_M hρ)

/-- `(p_*)'(ρ) = dpstar ρ` on `(0, 1)` (`continuation.py` l. 93–94). -/
theorem hasDerivAt_pstar {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) : HasDerivAt pstar (dpstar ρ) ρ := by
  unfold pstar
  have hdM : dM ρ ≠ 0 := (dM_pos hρ).ne'
  have hρ' := abs_lt_one_of_mem_Ioo hρ
  have hdM_deriv : HasDerivAt dM (Theta2 ρ) ρ := hasDerivAt_Theta1 hρ'
  have hd : ((dphi ρ + (1 * dphi ρ + ρ * ddphi ρ)) * dM ρ -
      (phi ρ + ρ * dphi ρ) * Theta2 ρ) / dM ρ ^ 2 = dpstar ρ := by
    unfold dpstar pstar Theta2
    field_simp
    ring
  rw [← hd]
  exact (((hasDerivAt_phi hρ').add ((hasDerivAt_id ρ).mul (hasDerivAt_dphi hρ'))).div
    hdM_deriv hdM).sub_const 1

/-- `α'(ρ) = dalpha ρ` on `(0, 1)` (`continuation.py` l. 98). -/
theorem hasDerivAt_alpha {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) : HasDerivAt alpha (dalpha ρ) ρ :=
  hasDerivAt_alpha_aux hρ

/-- `λ'(ρ) = dlam ρ` on `(0, 1)` (`continuation.py` l. 96). -/
theorem hasDerivAt_lam {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) : HasDerivAt lam (dlam ρ) ρ := by
  unfold lam
  have hphi : phi ρ ≠ 0 := (phi_pos hρ).ne'
  have hρ' := abs_lt_one_of_mem_Ioo hρ
  have hdM_deriv : HasDerivAt dM (Theta2 ρ) ρ := hasDerivAt_Theta1 hρ'
  have hd : (Theta2 ρ * phi ρ - dM ρ * dphi ρ) / phi ρ ^ 2 = dlam ρ := by
    unfold dlam lam Theta2
    field_simp
  rw [← hd]
  exact hdM_deriv.div (hasDerivAt_phi hρ') hphi

/-- Exact cancellation `∂_ρ Γ(ρ, y) = -p_*'(ρ) Θ(ρ, y)` on `(0, 1)` (`(C)` l. 537). -/
theorem hasDerivAt_Gamma_rho {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (y : ℝ) :
    HasDerivAt (fun r => Gamma r y) (dGamma_rho ρ y) ρ := by
  unfold Gamma
  have hd : 0 - dpstar ρ * F y ^ 2 - dPhiM ρ + (dpstar ρ * M ρ + pstar ρ * dM ρ) =
      dGamma_rho ρ y := by
    unfold dGamma_rho dPhiM Theta
    ring
  rw [← hd]
  exact ((((hasDerivAt_const ρ (y * phi y)).sub
    (((hasDerivAt_pstar hρ).const_add 1).mul_const (F y ^ 2))).sub
    (hasDerivAt_PhiM hρ)).add ((hasDerivAt_pstar hρ).mul (hasDerivAt_M hρ)))

/-- Exact cancellation `∂_ρ l_M(ρ, y) = p_*'(ρ) Θ(ρ, y)` on `(0, 1)` (`(C)` l. 538). -/
theorem hasDerivAt_lM_rho {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (y : ℝ) :
    HasDerivAt (fun r => lM r y) (dlM_rho ρ y) ρ := by
  unfold lM Theta
  have hd : dPhiM ρ + (dpstar ρ * (F y ^ 2 - M ρ) + pstar ρ * (0 - dM ρ)) = dlM_rho ρ y := by
    unfold dlM_rho dPhiM Theta
    ring
  rw [← hd]
  exact (hasDerivAt_PhiM hρ).add
    ((hasDerivAt_pstar hρ).mul ((hasDerivAt_const ρ (F y ^ 2)).sub (hasDerivAt_M hρ)))

private lemma hasDerivAt_Theta_rho {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    HasDerivAt (fun r => Theta r x) (-dM ρ) ρ := by
  unfold Theta
  have hd : 0 - dM ρ = -dM ρ := by ring
  rw [← hd]
  exact (hasDerivAt_const ρ (F x ^ 2)).sub (hasDerivAt_M hρ)

private lemma hasDerivAt_R_rho {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    HasDerivAt (fun r => R r x) (-dalpha ρ * x) ρ := by
  unfold R
  have hd : 0 - dalpha ρ * x = -dalpha ρ * x := by ring
  rw [← hd]
  exact (hasDerivAt_const ρ (F x)).sub ((hasDerivAt_alpha hρ).mul_const x)

private lemma hasDerivAt_Z_rho {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    HasDerivAt (fun r => Z r x) (dlam ρ * (Spec.D x - Spec.D ρ) + dM ρ) ρ := by
  unfold Z
  have hphi : phi ρ ≠ 0 := (phi_pos hρ).ne'
  have hd : dlam ρ * (Spec.D x - Spec.D ρ) + lam ρ * (0 - -phi ρ) =
      dlam ρ * (Spec.D x - Spec.D ρ) + dM ρ := by
    unfold lam
    field_simp
    ring
  rw [← hd]
  exact (hasDerivAt_lam hρ).mul
    ((hasDerivAt_const ρ (Spec.D x)).sub (hasDerivAt_D (abs_lt_one_of_mem_Ioo hρ)))

/-- Exact cancellation `∂_ρ Q_w(ρ, x) = 2 w R α' x + λ' (D(x) - D(ρ)) + 2 C_0 Θ M'` on `(0, 1)`
(`(C)` l. 541–542). -/
theorem hasDerivAt_Qw_rho (w : ℝ) {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    HasDerivAt (fun r => Qw w r x) (dQw_rho w ρ x) ρ := by
  unfold Qw
  have hd : -dM ρ - w * (((2 : ℕ) : ℝ) * R ρ x ^ (2 - 1) * (-dalpha ρ * x)) +
      (dlam ρ * (Spec.D x - Spec.D ρ) + dM ρ) -
      (C0 : ℝ) * (((2 : ℕ) : ℝ) * Theta ρ x ^ (2 - 1) * (-dM ρ)) = dQw_rho w ρ x := by
    unfold dQw_rho
    norm_num
    ring
  rw [← hd]
  exact (((hasDerivAt_Theta_rho hρ x).sub
    (((hasDerivAt_R_rho hρ x).pow 2).const_mul w)).add
    (hasDerivAt_Z_rho hρ x)).sub
    (((hasDerivAt_Theta_rho hρ x).pow 2).const_mul (C0 : ℝ))

/-- Partial `ρ`-derivative of `P_0(ρ, x) - Φ(M(ρ))/π_0` on `(0, 1)` (`continuation.py` l. 187–188). -/
theorem hasDerivAt_P_rho {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    HasDerivAt (fun r => P0 r x - PhiM r / (pi0 : ℝ)) (dP_rho ρ x) ρ := by
  unfold P0
  have hd : -dM ρ - ((2 : ℕ) : ℝ) * R ρ x ^ (2 - 1) * (-dalpha ρ * x) +
      (dlam ρ * (Spec.D x - Spec.D ρ) + dM ρ) - dPhiM ρ / (pi0 : ℝ) = dP_rho ρ x := by
    unfold dP_rho
    norm_num
    ring
  rw [← hd]
  exact (((hasDerivAt_Theta_rho hρ x).sub ((hasDerivAt_R_rho hρ x).pow 2)).add
    (hasDerivAt_Z_rho hρ x)).sub ((hasDerivAt_PhiM hρ).div_const (pi0 : ℝ))

/-- Partial `ρ`-derivative of `Ξ_+(ρ, x)` on `(0, 1)` (`continuation.py` l. 190). -/
theorem hasDerivAt_XiMinus_rho {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    HasDerivAt (fun r => XiMinus r x) (dXiMinus_rho ρ x) ρ := by
  unfold XiMinus
  have hd : (k0 : ℝ) * (-dM ρ) - (-dalpha ρ * x) = dXiMinus_rho ρ x := by
    unfold dXiMinus_rho
    ring
  rw [← hd]
  exact ((hasDerivAt_Theta_rho hρ x).const_mul (k0 : ℝ)).sub (hasDerivAt_R_rho hρ x)

/-- Partial `ρ`-derivative of `Ξ_-(ρ, x)` on `(0, 1)` (`continuation.py` l. 192). -/
theorem hasDerivAt_XiPlus_rho {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    HasDerivAt (fun r => XiPlus r x) (dXiPlus_rho ρ x) ρ := by
  unfold XiPlus
  have hd : (k0 : ℝ) * (-dM ρ) + (-dalpha ρ * x) = dXiPlus_rho ρ x := by
    unfold dXiPlus_rho
    ring
  rw [← hd]
  exact ((hasDerivAt_Theta_rho hρ x).const_mul (k0 : ℝ)).add (hasDerivAt_R_rho hρ x)

end QStab.Cont

end

-- Source module: QStab.Stage2.Cont.Cube
section

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# Section 10: Fourier identities on the discrete cube, Dirichlet energy, and equality characterization

Contracts for the cube-level identities used in `(M)` Section 10 (`refs/M/qstability_below_one_v6.txt`,
l. 3291–3297, 3607–3621, 3790–3797):
* `(10.2)` (l. 3295–3297): `E[∂_i u ∂_i v] = ∑_{S ∋ i} û(S) v̂(S)` and
  `E[u N v] = ∑_i E[∂_i u ∂_i v] = ∑_S |S| û(S) v̂(S)`.
* Fourier expressions for `Var g` and `H_0(g) = Var g - w_1(g)` (`Var_eq_sum_fc_sq`, `H0_eq_sum_fc_sq`,
  `H0_nonneg`), and the lower bound `Var g + H_0(g) ≤ ∑_i E[(∂_i g)^2]` (`(M)` Lemma 10.11, l. 3607).
* Properties of `maxL1 g = max_i ĝ({i})^2` (`fc_singleton_sq_le_maxL1`, `exists_fc_singleton_sq_eq_maxL1`,
  `maxL1_le_W1`).
* The equality-case characterization of `(M)` Proposition 10.10 (l. 3790–3797): if `f` is balanced
  Boolean, `0 < ρ < 1`, and `|T_ρ f(x)| = ρ` for all `x`, then `f` is a dictator (`isDictator_of_abs_T_eq`).
-/

namespace QStab.Cont

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Coordinate differences and the number operator (`(M)` (10.2), l. 3291–3297) -/

private def maskAt (i : ι) : ι → Bool := fun j => decide (j = i)

private noncomputable def partialD (i : ι) (u : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  (u x - u (reflectMask (maskAt i) x)) / 2

omit [Fintype ι] in
private lemma secD_eq_sgn_mul_partialD (i : ι) (u : (ι → Bool) → ℝ) (x : ι → Bool) :
    secD i u x = sgn (x i) * partialD i u x := by
  unfold secD partialD
  cases hx : x i
  · have h1 : Function.update x i true = reflectMask (maskAt i) x := by
      funext j; by_cases hj : j = i <;> simp [Function.update, reflectMask, maskAt, hj, hx]
    have h2 : Function.update x i false = x := by
      funext j; by_cases hj : j = i <;> simp [Function.update, hj, hx]
    rw [h1, h2]
    simp [sgn]
    ring
  · have h1 : Function.update x i true = x := by
      funext j; by_cases hj : j = i <;> simp [Function.update, hj, hx]
    have h2 : Function.update x i false = reflectMask (maskAt i) x := by
      funext j; by_cases hj : j = i <;> simp [Function.update, reflectMask, maskAt, hj, hx]
    rw [h1, h2]
    simp [sgn]

omit [Fintype ι] in
private lemma secD_mul_secD (i : ι) (u v : (ι → Bool) → ℝ) (x : ι → Bool) :
    secD i u x * secD i v x = partialD i u x * partialD i v x := by
  rw [secD_eq_sgn_mul_partialD, secD_eq_sgn_mul_partialD]
  have hs : sgn (x i) * sgn (x i) = 1 := by cases x i <;> simp [sgn]
  calc (sgn (x i) * partialD i u x) * (sgn (x i) * partialD i v x)
      = (sgn (x i) * sgn (x i)) * (partialD i u x * partialD i v x) := by ring
    _ = partialD i u x * partialD i v x := by rw [hs, one_mul]

omit [Fintype ι] in
private lemma chi_reflectMask_maskAt (i : ι) (S : Finset ι) (x : ι → Bool) :
    chi S (reflectMask (maskAt i) x) = (if i ∈ S then -1 else 1) * chi S x := by
  have hfactor : ∀ j : ι,
      sgn (reflectMask (maskAt i) x j) = (if j = i then -1 else 1) * sgn (x j) := by
    intro j
    unfold reflectMask maskAt
    by_cases hj : j = i <;> cases x j <;> simp [hj, sgn]
  unfold chi
  simp only [hfactor, Finset.prod_mul_distrib]
  congr 1
  by_cases hi : i ∈ S
  · rw [if_pos hi, ← Finset.mul_prod_erase S _ hi, if_pos rfl]
    have h1 : ∏ j ∈ S.erase i, (if j = i then (-1 : ℝ) else 1) = 1 :=
      Finset.prod_eq_one fun j hj => if_neg (Finset.ne_of_mem_erase hj)
    rw [h1, mul_one]
  · rw [if_neg hi]
    exact Finset.prod_eq_one fun j hj => if_neg (ne_of_mem_of_not_mem hj hi)

private lemma fc_partialD (i : ι) (u : (ι → Bool) → ℝ) (S : Finset ι) :
    fc (partialD i u) S = if i ∈ S then fc u S else 0 := by
  have hrefl : E (fun x => u (reflectMask (maskAt i) x) * chi S x) =
      (if i ∈ S then -1 else 1) * fc u S := by
    rw [← E_comp_reflectMask (maskAt i) (fun x => u (reflectMask (maskAt i) x) * chi S x)]
    simp only [reflectMask_reflectMask, chi_reflectMask_maskAt]
    have heq : (fun x => u x * ((if i ∈ S then -1 else 1) * chi S x)) =
        fun x => (if i ∈ S then -1 else 1) * (u x * chi S x) := by
      funext x; ring
    rw [heq, E_smul]
    rfl
  unfold fc partialD
  have hlin : (fun x => (u x - u (reflectMask (maskAt i) x)) / 2 * chi S x) =
      fun x => (1 / 2 : ℝ) * (u x * chi S x) +
        (-1 / 2 : ℝ) * (u (reflectMask (maskAt i) x) * chi S x) := by
    funext x; ring
  rw [hlin, E_add, E_smul, E_smul, hrefl]
  change (1 / 2 : ℝ) * fc u S + (-1 / 2 : ℝ) * ((if i ∈ S then -1 else 1) * fc u S) =
    if i ∈ S then fc u S else 0
  split_ifs <;> ring

/-- `E[∂_i u ∂_i v] = ∑_{S ∋ i} û(S) v̂(S)` (`(M)` l. 3293–3296). -/
theorem E_secD_mul (i : ι) (u v : (ι → Bool) → ℝ) :
    E (fun x => secD i u x * secD i v x) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι => i ∈ S), fc u S * fc v S := by
  simp only [secD_mul_secD, plancherel, fc_partialD, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  split_ifs <;> ring

/-- `E[(∂_i g)^2] = ∑_{S ∋ i} ĝ(S)^2` (`(M)` l. 3613). -/
theorem E_secD_sq (i : ι) (g : (ι → Bool) → ℝ) :
    E (fun x => secD i g x ^ 2) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι => i ∈ S), fc g S ^ 2 := by
  have h := E_secD_mul i g g
  simp only [← sq] at h ⊢
  exact h

/-- `ĝ({i})^2 ≤ E[(∂_i g)^2]` (`(M)` Lemma 10.11 proof, l. 3613). -/
theorem fc_singleton_sq_le_E_secD_sq (i : ι) (g : (ι → Bool) → ℝ) :
    fc g {i} ^ 2 ≤ E (fun x => secD i g x ^ 2) := by
  rw [E_secD_sq]
  have hmem : ({i} : Finset ι) ∈ Finset.univ.filter (fun S : Finset ι => i ∈ S) := by
    simp
  exact Finset.single_le_sum (fun S _ => sq_nonneg (fc g S)) hmem

/-- `∑_i E[∂_i u ∂_i v] = ∑_S |S| û(S) v̂(S)` (`(M)` (10.2), l. 3296). -/
theorem sum_E_secD_mul (u v : (ι → Bool) → ℝ) :
    ∑ i : ι, E (fun x => secD i u x * secD i v x) =
      ∑ S : Finset ι, (S.card : ℝ) * fc u S * fc v S := by
  simp only [E_secD_mul, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  have h : (∑ i : ι, if i ∈ S then fc u S * fc v S else 0) =
      (∑ i : ι, if i ∈ S then (1 : ℝ) else 0) * (fc u S * fc v S) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  rw [h, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  ring

/-- Integration by parts on the cube: `E[u N v] = ∑_i E[∂_i u ∂_i v]` (`(M)` (10.2), l. 3296). -/
theorem E_mul_numOp (u v : (ι → Bool) → ℝ) :
    E (fun x => u x * numOp v x) = ∑ i : ι, E (fun x => secD i u x * secD i v x) := by
  rw [sum_E_secD_mul]
  have h : (fun x => u x * numOp v x) =
      fun x => ∑ S : Finset ι, ((S.card : ℝ) * fc v S) * (u x * chi S x) := by
    funext x
    unfold numOp
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ => by ring
  rw [h, E_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [E_smul]
  change (S.card : ℝ) * fc v S * fc u S = (S.card : ℝ) * fc u S * fc v S
  ring

/-- `E(u) = E[φ(u) N u]` (`(M)` Lemma 10.6 proof, l. 3437). -/
theorem energy_eq_E_phi_numOp (u : (ι → Bool) → ℝ) :
    energy u = E (fun x => phi (u x) * numOp u x) := by
  rw [E_mul_numOp, energy]
  exact Finset.sum_congr rfl fun i _ => by congr 1; funext x; ring

/-! ## Variance, `H_0`, and `maxL1` (`(M)` Section 10.5, l. 3584–3621) -/

/-- Parseval identity for the variance: `Var g = ∑_{S ≠ ∅} ĝ(S)^2`. -/
theorem Var_eq_sum_fc_sq (g : (ι → Bool) → ℝ) :
    Var g = ∑ S ∈ Finset.univ.filter (fun S : Finset ι => S ≠ ∅), fc g S ^ 2 := by
  unfold Var
  have h1 : E (fun x => g x ^ 2) = ∑ S : Finset ι, fc g S ^ 2 := by
    simpa only [sq] using plancherel g g
  rw [h1, ← fc_empty g, ← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset ι)),
    add_sub_cancel_left]
  congr 1
  ext S
  simp [and_comm]

private lemma W1_eq_sum_card_one (g : (ι → Bool) → ℝ) :
    W1 g = ∑ S ∈ Finset.univ.filter (fun S : Finset ι => S.card = 1), fc g S ^ 2 := by
  unfold W1
  refine Finset.sum_bij (fun i _ => ({i} : Finset ι)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i _
    simp
  · intro i _ j _ h
    exact Finset.singleton_injective h
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_eq_one] at hS
    obtain ⟨i, rfl⟩ := hS
    exact ⟨i, Finset.mem_univ i, rfl⟩

/-- `H_0(g) = Var g - w_1(g) = ∑_{|S| ≥ 2} ĝ(S)^2` (`(M)` l. 3586). -/
theorem H0_eq_sum_fc_sq (g : (ι → Bool) → ℝ) :
    H0 g = ∑ S ∈ Finset.univ.filter (fun S : Finset ι => 2 ≤ S.card), fc g S ^ 2 := by
  unfold H0
  rw [Var_eq_sum_fc_sq, W1_eq_sum_card_one]
  simp only [Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases h0 : S = ∅
  · subst h0; simp
  · have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
    by_cases h1 : S.card = 1
    · simp [h0, h1]
    · have h2 : 2 ≤ S.card := by omega
      simp [h0, h1, h2]

/-- `H_0(g) ≥ 0`. -/
theorem H0_nonneg (g : (ι → Bool) → ℝ) : 0 ≤ H0 g := by
  rw [H0_eq_sum_fc_sq]
  exact Finset.sum_nonneg fun S _ => sq_nonneg (fc g S)

/-- `Var g + H_0(g) ≤ ∑_i E[(∂_i g)^2]` (`(M)` Lemma 10.11 proof, l. 3607:
`∑_i E[(∂_i g)^2] = ∑_S |S| ĝ(S)^2 ≥ w_1 + 2 H_0 = Var g + H_0`). -/
theorem Var_add_H0_le_sum_E_secD_sq (g : (ι → Bool) → ℝ) :
    Var g + H0 g ≤ ∑ i : ι, E (fun x => secD i g x ^ 2) := by
  have hrhs : (∑ i : ι, E (fun x => secD i g x ^ 2)) =
      ∑ S : Finset ι, (S.card : ℝ) * fc g S ^ 2 := by
    simpa only [sq, mul_assoc] using sum_E_secD_mul g g
  rw [hrhs, Var_eq_sum_fc_sq, H0_eq_sum_fc_sq]
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun S _ => ?_
  have hsq : 0 ≤ fc g S ^ 2 := sq_nonneg (fc g S)
  by_cases h0 : S = ∅
  · subst h0; simp
  · have hpos : 1 ≤ S.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
    by_cases h2 : 2 ≤ S.card
    · have hc : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast h2
      simp only [if_pos h0, if_pos h2]
      nlinarith
    · have hc : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hpos
      simp only [if_pos h0, if_neg h2, add_zero]
      nlinarith

/-- For every `i`, `ĝ({i})^2 ≤ maxL1 g`. -/
theorem fc_singleton_sq_le_maxL1 (g : (ι → Bool) → ℝ) (i : ι) :
    fc g {i} ^ 2 ≤ maxL1 g := by
  unfold maxL1
  exact (Finset.le_fold_max _).mpr (Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩)

/-- When `ι` is nonempty, `maxL1 g` is attained at some coordinate `i_*`
(`(M)` Lemma 10.11 proof, l. 3609). -/
theorem exists_fc_singleton_sq_eq_maxL1 [Nonempty ι] (g : (ι → Bool) → ℝ) :
    ∃ i : ι, maxL1 g = fc g {i} ^ 2 := by
  obtain ⟨i0, _, hi0⟩ :=
    Finset.exists_max_image Finset.univ (fun i : ι => fc g {i} ^ 2) Finset.univ_nonempty
  refine ⟨i0, le_antisymm ?_ (fc_singleton_sq_le_maxL1 g i0)⟩
  unfold maxL1
  exact (Finset.fold_max_le _).mpr ⟨sq_nonneg _, fun j hj => hi0 j hj⟩

/-- `maxL1 g ≤ w_1(g)`. -/
theorem maxL1_le_W1 (g : (ι → Bool) → ℝ) : maxL1 g ≤ W1 g := by
  unfold maxL1 W1
  exact (Finset.fold_max_le _).mpr
    ⟨Finset.sum_nonneg fun i _ => sq_nonneg _,
      fun i hi => Finset.single_le_sum (f := fun j : ι => fc g {j} ^ 2) (fun j _ => sq_nonneg _) hi⟩

/-- On a cube supporting a balanced Boolean function, the coordinate set `ι` is nonempty. -/
theorem nonempty_of_isBoolean_balanced {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0) :
    Nonempty ι := by
  by_contra hne
  have : IsEmpty ι := not_nonempty_iff.mp hne
  have hE : E f = f default := by
    simp only [E, Fintype.card_eq_zero, pow_zero, div_one, Fintype.sum_unique]
    exact congrArg f (Subsingleton.elim _ _)
  rcases hB default with h1 | h1 <;> rw [hE, h1] at hbal <;> norm_num at hbal

/-! ## Equality-case characterization (`(M)` Proposition 10.10, l. 3790–3797) -/

/-- `(M)` Lemma 10.6 bullet 1 (l. 3422): for balanced Boolean `f` and `ρ ∈ (0, 1)`,
`|T_ρ f(x)| < 1` for all `x`.

Proof plan: since `E f = 0` and `f` takes values in `{±1}`, `f` takes both values `1` and `-1`.
For `ρ ∈ (0, 1)`, every kernel weight `∏_i kfac ρ (x i) (y i)` is strictly positive and their sum is `1`,
so the convex combination `T_ρ f(x)` lies strictly between `-1` and `1`. -/
theorem abs_T_lt_one {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (x : ι → Bool) :
    |T ρ f x| < 1 := by
  have hk_pos : ∀ a b : Bool, 0 < kfac ρ a b := by
    intro a b
    unfold kfac
    split_ifs <;> linarith [hρ.1, hρ.2]
  have hK_pos : ∀ y : ι → Bool, 0 < ∏ i, kfac ρ (x i) (y i) :=
    fun y => Finset.prod_pos fun i _ => hk_pos _ _
  have hex_neg : ∃ y, f y = -1 := by
    by_contra! h
    have hf1 : f = fun _ => (1 : ℝ) := by
      funext y
      rcases hB y with h1 | h1
      · exact h1
      · exact absurd h1 (h y)
    rw [hf1, E_const] at hbal
    norm_num at hbal
  have hex_pos : ∃ y, f y = 1 := by
    by_contra! h
    have hfm1 : f = fun _ => (-1 : ℝ) := by
      funext y
      rcases hB y with h1 | h1
      · exact absurd h1 (h y)
      · exact h1
    rw [hfm1, E_const] at hbal
    norm_num at hbal
  obtain ⟨y_neg, hy_neg⟩ := hex_neg
  obtain ⟨y_pos, hy_pos⟩ := hex_pos
  have hle1 : ∀ y : ι → Bool,
      (∏ i, kfac ρ (x i) (y i)) * f y ≤ ∏ i, kfac ρ (x i) (y i) := by
    intro y
    have hfy : f y ≤ 1 := by rcases hB y with h1 | h1 <;> linarith
    nlinarith [hK_pos y]
  have hge1 : ∀ y : ι → Bool,
      -(∏ i, kfac ρ (x i) (y i)) ≤ (∏ i, kfac ρ (x i) (y i)) * f y := by
    intro y
    have hfy : -1 ≤ f y := by rcases hB y with h1 | h1 <;> linarith
    nlinarith [hK_pos y]
  have hhi : T ρ f x < 1 := by
    unfold T
    rw [← kernel_sum_one ρ x]
    refine Finset.sum_lt_sum (fun y _ => hle1 y) ⟨y_neg, Finset.mem_univ _, ?_⟩
    rw [hy_neg]
    linarith [hK_pos y_neg]
  have hlo : -1 < T ρ f x := by
    unfold T
    rw [← kernel_sum_one ρ x, ← Finset.sum_neg_distrib]
    refine Finset.sum_lt_sum (fun y _ => hge1 y) ⟨y_pos, Finset.mem_univ _, ?_⟩
    rw [hy_pos]
    linarith [hK_pos y_pos]
  exact abs_lt.mpr ⟨hlo, hhi⟩

/-- `(M)` Proposition 10.10 equality case (l. 3790–3797): if `f` is balanced and Boolean,
`0 < ρ < 1`, and `|T_ρ f(x)| = ρ` for every `x`, then `f` is a dictator `±x_j`.

Proof plan: by Parseval, `∑_{k ≥ 1} W_k(f) = 1` (since `f̂(∅) = E f = 0`) and
`∑_{k ≥ 1} ρ^{2k} W_k(f) = E[(T_ρ f)^2] = ρ^2`, hence `∑_{k ≥ 2} (ρ^2 - ρ^{2k}) W_k(f) = 0`.
Since `0 < ρ < 1`, `W_k(f) = 0` for all `k ≥ 2`, so `f = ∑_i c_i x_i` with `∑_i c_i^2 = 1`.
Then `secD i f x = c_i` is constant and takes values in `{-1, 0, 1}`, so `c_{i_*} = ±1`
for some `i_*` and `f = ±x_{i_*}` by `eq_sgn_of_fc_singleton_eq_one`. -/
theorem isDictator_of_abs_T_eq {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hd : ∀ x, |T ρ f x| = ρ) :
    IsDictator f := by
  have hsq_pt : ∀ x, T ρ f x ^ 2 = ρ ^ 2 := fun x => by
    rw [← sq_abs (T ρ f x), hd x]
  have hET2 : E (fun x => T ρ f x ^ 2) = ρ ^ 2 := by
    simp only [hsq_pt, E_const]
  have hET2_fc : E (fun x => T ρ f x ^ 2) = ∑ S : Finset ι, (ρ ^ 2) ^ S.card * fc f S ^ 2 := by
    have h1 := plancherel (T ρ f) (T ρ f)
    simp only [← sq] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [fc_T, mul_pow, pow_right_comm]
  have hfc0 : fc f ∅ = 0 := by rw [fc_empty, hbal]
  have hρ2_pos : 0 < ρ ^ 2 := sq_pos_of_pos hρ.1
  have hρ2_lt : ρ ^ 2 < 1 := by nlinarith [hρ.1, hρ.2]
  have hterm_nn : ∀ S ∈ (Finset.univ : Finset (Finset ι)),
      0 ≤ (ρ ^ 2 - (ρ ^ 2) ^ S.card) * fc f S ^ 2 := by
    intro S _
    by_cases h0 : S = ∅
    · subst h0; simp [hfc0]
    · have h1 : 1 ≤ S.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
      have hpow : (ρ ^ 2) ^ S.card ≤ (ρ ^ 2) ^ 1 :=
        pow_le_pow_of_le_one hρ2_pos.le hρ2_lt.le h1
      rw [pow_one] at hpow
      exact mul_nonneg (sub_nonneg.mpr hpow) (sq_nonneg _)
  have hsum_zero : ∑ S : Finset ι, (ρ ^ 2 - (ρ ^ 2) ^ S.card) * fc f S ^ 2 = 0 := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_fc_sq_of_isBoolean hB, mul_one, ← hET2_fc, hET2, sub_self]
  have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_zero
  have hfc_ne1 : ∀ S : Finset ι, S.card ≠ 1 → fc f S = 0 := by
    intro S hS
    by_cases h0 : S = ∅
    · subst h0; exact hfc0
    · have h1 : 1 ≤ S.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
      have h2 : 2 ≤ S.card := by omega
      have hpow : (ρ ^ 2) ^ S.card < (ρ ^ 2) ^ 1 :=
        pow_lt_pow_right_of_lt_one₀ hρ2_pos hρ2_lt (by omega)
      rw [pow_one] at hpow
      have htz := hterm_zero S (Finset.mem_univ S)
      have hsq0 : fc f S ^ 2 = 0 := by
        rcases mul_eq_zero.mp htz with hsub | hsq
        · linarith
        · exact hsq
      exact sq_eq_zero_iff.mp hsq0
  have hsecD_const : ∀ (i : ι) (x : ι → Bool), secD i f x = fc f {i} := by
    intro i x
    rw [secD_eq_sgn_mul_partialD, fourier_expansion (partialD i f) x]
    have hsum_single : (∑ S : Finset ι, fc (partialD i f) S * chi S x) =
        fc (partialD i f) {i} * chi {i} x := by
      refine Finset.sum_eq_single ({i} : Finset ι) (fun S _ hSne => ?_)
        (fun h => absurd (Finset.mem_univ _) h)
      rw [fc_partialD]
      split_ifs with hi
      · have hcard : S.card ≠ 1 := by
          intro hc1
          obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hc1
          simp only [Finset.mem_singleton] at hi
          subst hi
          exact hSne rfl
        rw [hfc_ne1 S hcard, zero_mul]
      · exact zero_mul _
    rw [hsum_single, fc_partialD, if_pos (Finset.mem_singleton_self i), chi_singleton]
    have hs : sgn (x i) * sgn (x i) = 1 := by cases x i <;> simp [sgn]
    calc sgn (x i) * (fc f {i} * sgn (x i)) = fc f {i} * (sgn (x i) * sgn (x i)) := by ring
      _ = fc f {i} := by rw [hs, mul_one]
  have hex_S : ∃ S : Finset ι, fc f S ≠ 0 := by
    by_contra! hall
    have h1 := sum_fc_sq_of_isBoolean hB
    simp [hall] at h1
  obtain ⟨S, hS_nz⟩ := hex_S
  have hScard1 : S.card = 1 := by
    by_contra hc
    exact hS_nz (hfc_ne1 S hc)
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hScard1
  have hsec_val : fc f {i} = 1 ∨ fc f {i} = -1 := by
    have h := (hsecD_const i (fun _ => true)).symm
    unfold secD at h
    rcases hB (Function.update (fun _ => true) i true) with h1 | h1 <;>
      rcases hB (Function.update (fun _ => true) i false) with h2 | h2
    · exfalso; apply hS_nz; rw [h, h1, h2]; ring
    · left; rw [h, h1, h2]; ring
    · right; rw [h, h1, h2]; ring
    · exfalso; apply hS_nz; rw [h, h1, h2]; ring
  rcases hsec_val with h1 | hm1
  · exact ⟨i, Or.inl (eq_sgn_of_fc_singleton_eq_one hB h1)⟩
  · refine ⟨i, Or.inr ?_⟩
    have hB_neg : IsBoolean (fun x => -f x) := by
      intro x
      rcases hB x with hx | hx <;> [right; left] <;> linarith
    have hfc_neg : fc (fun x => -f x) {i} = 1 := by
      unfold fc
      have heq : (fun x => -f x * chi {i} x) = fun x => (-1 : ℝ) * (f x * chi {i} x) := by
        funext x; ring
      rw [heq, E_smul]
      change (-1 : ℝ) * fc f {i} = 1
      linarith
    have h := eq_sgn_of_fc_singleton_eq_one hB_neg hfc_neg
    intro x
    linarith [h x]

end QStab.Cont

end

-- Source module: QStab.Stage2.Cont.Flow
section

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# Section 10.2 and Section 10.6: the noise flow, crossing lemma, and equality-case derivative bound

Contracts for `(M)` Section 10.2 (`refs/M/qstability_below_one_v6.txt`, l. 3414–3455) and the
one-sided derivative step of `(M)` Section 10.6 (l. 3808–3818; `(C)` l. 588–590), formulated
directly in the correlation parameter `ρ ∈ (0, 1)`:
* **Lemma 10.6** (l. 3420–3438):
  - `abs_T_lt_one`: for balanced Boolean `f` and `0 < ρ < 1`, `|T_ρ f(x)| < 1` for every `x`.
  - `mul_dT_eq_numOp`: `ρ · ∂_ρ T_ρ f = N(T_ρ f)`.
  - `hasDerivAt_T`, `hasDerivAt_E_D_T`, `hasDerivAt_deficit`: derivatives in `ρ` of `T_ρ f(x)`,
    `E D(T_ρ f)`, and the deficit `δ(ρ) = E D(T_ρ f) - D(ρ)`, with
    `δ'(ρ) = -(E(T_ρ f) - K(ρ)) / ρ`.
* **Lemma 10.7** (`crossing_lemma`, l. 3440–3453): if `0 < ρ_1 < ρ_0 < 1`, `δ(ρ_0) ≥ 0`, and
  `δ(ρ_1) < 0`, there is `ρ ∈ (ρ_1, ρ_0]` with `E D(T_ρ f) = D(ρ)` and `E(T_ρ f) ≤ K(ρ)`.
* **Section 10.6 equality derivative step** (`eq_case_energy_le`, l. 3808–3818): if `δ ≥ 0` on
  `[ρ_a, ρ_b]` and `δ(ρ_1) = 0` at `ρ_1 ∈ [ρ_a, ρ_b)`, then `E(T_{ρ_1} f) ≤ K(ρ_1)`.
-/

namespace QStab.Cont

open Set

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Relation between the `ρ`-derivative `dT` and the number operator `numOp` (`(M)` (10.2), l. 3296):
`ρ · (∂_ρ T_ρ f)(x) = N(T_ρ f)(x)`. -/
theorem mul_dT_eq_numOp (ρ : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    ρ * dT ρ f x = numOp (T ρ f) x := by
  unfold dT numOp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [fc_T]
  by_cases h0 : S.card = 0
  · simp [h0]
  · have h1 : 1 ≤ S.card := Nat.one_le_iff_ne_zero.mpr h0
    have hpow : ρ * ρ ^ (S.card - 1) = ρ ^ S.card := by
      conv_rhs => rw [← Nat.sub_add_cancel h1, pow_succ']
    calc ρ * (↑S.card * ρ ^ (S.card - 1) * fc f S * chi S x)
        = ↑S.card * (ρ * ρ ^ (S.card - 1)) * fc f S * chi S x := by ring
      _ = ↑S.card * (ρ ^ S.card * fc f S) * chi S x := by rw [hpow]; ring

/-- `ρ ↦ T_ρ f(x)` is a polynomial in `ρ` with derivative `dT ρ f x` (`(M)` Lemma 10.6 bullet 2, l. 3425). -/
theorem hasDerivAt_T (ρ : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    HasDerivAt (fun r => T r f x) (dT ρ f x) ρ := by
  have heq : (fun r => T r f x) = fun r => ∑ S : Finset ι, r ^ S.card * fc f S * chi S x := by
    funext r
    exact T_eq_sum_fc r f x
  rw [heq]
  unfold dT
  have hd : ∀ S ∈ (Finset.univ : Finset (Finset ι)),
      HasDerivAt (fun r : ℝ => r ^ S.card * fc f S * chi S x)
        ((S.card : ℝ) * ρ ^ (S.card - 1) * fc f S * chi S x) ρ := by
    intro S _
    exact ((hasDerivAt_pow S.card ρ).mul_const (fc f S)).mul_const (chi S x)
  rw [← Finset.sum_fn]
  exact HasDerivAt.sum hd

/-- `(d/dρ) E D(T_ρ f) = -E(T_ρ f) / ρ` for balanced Boolean `f` and `ρ ∈ (0, 1)`
(`(M)` Lemma 10.6 bullet 3, l. 3427).

Proof plan: differentiate term-by-term over the finite cube using `hasDerivAt_D (abs_T_lt_one ...)`
and `hasDerivAt_T`, then rewrite `E[φ(T_ρ f) dT_ρ f] = E[φ(T_ρ f) N(T_ρ f)] / ρ = E(T_ρ f) / ρ`
via `mul_dT_eq_numOp` and `energy_eq_E_phi_numOp`. -/
theorem hasDerivAt_E_D_T {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0)
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun r => E (fun x => Spec.D (T r f x))) (-energy (T ρ f) / ρ) ρ := by
  have hρne : ρ ≠ 0 := hρ.1.ne'
  have hd_pt : ∀ x ∈ (Finset.univ : Finset (ι → Bool)),
      HasDerivAt (fun r => Spec.D (T r f x)) (-phi (T ρ f x) * dT ρ f x) ρ := by
    intro x _
    exact HasDerivAt.comp (h₂ := Spec.D) ρ
      (hasDerivAt_D (abs_T_lt_one hB hbal hρ x)) (hasDerivAt_T ρ f x)
  have hd_sum : HasDerivAt (fun r => (∑ x : ι → Bool, Spec.D (T r f x)) / 2 ^ Fintype.card ι)
      ((∑ x : ι → Bool, -phi (T ρ f x) * dT ρ f x) / 2 ^ Fintype.card ι) ρ := by
    have h1 := (HasDerivAt.sum hd_pt).div_const ((2 : ℝ) ^ Fintype.card ι)
    simpa only [Finset.sum_apply] using h1
  have hval : (∑ x : ι → Bool, -phi (T ρ f x) * dT ρ f x) / 2 ^ Fintype.card ι =
      -energy (T ρ f) / ρ := by
    rw [energy_eq_E_phi_numOp]
    unfold E
    have h2 : ∑ x : ι → Bool, phi (T ρ f x) * numOp (T ρ f) x =
        ρ * ∑ x : ι → Bool, phi (T ρ f x) * dT ρ f x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← mul_dT_eq_numOp ρ f x]
      ring
    have h3 : ∑ x : ι → Bool, -phi (T ρ f x) * dT ρ f x =
        -(∑ x : ι → Bool, phi (T ρ f x) * dT ρ f x) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [h2, h3]
    field_simp [hρne]
  rw [← hval]
  exact hd_sum

/-- Derivative of the deficit `δ(ρ) = E D(T_ρ f) - D(ρ)` for `ρ ∈ (0, 1)`:
`δ'(ρ) = -(E(T_ρ f) - K(ρ)) / ρ` (`(M)` Lemma 10.6, l. 3427–3431, 3452). -/
theorem hasDerivAt_deficit {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0)
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun r => E (fun x => Spec.D (T r f x)) - Spec.D r)
      (-(energy (T ρ f) - K ρ) / ρ) ρ := by
  have h1 := hasDerivAt_E_D_T hB hbal hρ
  have h2 := hasDerivAt_D (abs_lt.mpr ⟨by linarith [hρ.1], hρ.2⟩)
  have hρne : ρ ≠ 0 := hρ.1.ne'
  have heq : -(energy (T ρ f) - K ρ) / ρ = -energy (T ρ f) / ρ - -phi ρ := by
    unfold K
    field_simp
    ring
  rw [heq]
  exact h1.sub h2

private lemma continuous_D : Continuous Spec.D := by
  unfold Spec.D
  exact Real.continuous_sqrt.comp
    (continuous_const.add (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))))

private lemma continuous_T (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    Continuous (fun r => T r f x) := by
  have heq : (fun r => T r f x) = fun r => ∑ S : Finset ι, r ^ S.card * fc f S * chi S x :=
    funext fun r => T_eq_sum_fc r f x
  rw [heq]
  exact continuous_finsetSum Finset.univ fun S _ =>
    ((continuous_id.pow S.card).mul continuous_const).mul continuous_const

/-- Continuity of `ρ ↦ E D(T_ρ f)` on `ℝ`. -/
theorem continuous_E_D_T (f : (ι → Bool) → ℝ) :
    Continuous (fun r => E (fun x => Spec.D (T r f x))) := by
  unfold E
  exact (continuous_finsetSum Finset.univ fun x _ =>
    continuous_D.comp (continuous_T f x)).div_const _

/-- `(M)` Lemma 10.7 (Crossing lemma, l. 3440–3453): if `0 < ρ_1 < ρ_0 < 1` and `f` is balanced Boolean
with `E D(T_{ρ_0} f) ≥ D(ρ_0)` and `E D(T_{ρ_1} f) < D(ρ_1)`, then there exists `ρ ∈ (ρ_1, ρ_0]`
such that `E D(T_ρ f) = D(ρ)` and `E(T_ρ f) ≤ K(ρ)`.

Proof plan: let `δ(r) = E D(T_r f) - D(r)` and `ρ = sInf {r ∈ [ρ_1, ρ_0] | 0 ≤ δ(r)}`. By continuity
of `δ` (`continuous_E_D_T`) and `δ(ρ_1) < 0 ≤ δ(ρ_0)`, we have `ρ ∈ (ρ_1, ρ_0]`, `δ(ρ) = 0`, and
`δ(r) < 0` for `r ∈ [ρ_1, ρ)`. Thus the left difference quotients `(δ(r) - δ(ρ)) / (r - ρ)` are
positive on `[ρ_1, ρ)`, so `δ'(ρ) = -(E(T_ρ f) - K(ρ)) / ρ ≥ 0` by `hasDerivAt_deficit`. -/
theorem crossing_lemma {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0)
    {ρ1 ρ0 : ℝ} (hρ1 : 0 < ρ1) (h10 : ρ1 < ρ0) (hρ0 : ρ0 < 1)
    (hge : Spec.D ρ0 ≤ E (fun x => Spec.D (T ρ0 f x)))
    (hlt : E (fun x => Spec.D (T ρ1 f x)) < Spec.D ρ1) :
    ∃ ρ ∈ Ioc ρ1 ρ0, E (fun x => Spec.D (T ρ f x)) = Spec.D ρ ∧ energy (T ρ f) ≤ K ρ := by
  let δ : ℝ → ℝ := fun r => E (fun x => Spec.D (T r f x)) - Spec.D r
  let S : Set ℝ := Icc ρ1 ρ0 ∩ {r | 0 ≤ δ r}
  have hcont_δ : Continuous δ := (continuous_E_D_T f).sub continuous_D
  have hclosed_S : IsClosed S := isClosed_Icc.inter (isClosed_le continuous_const hcont_δ)
  have hne_S : S.Nonempty := ⟨ρ0, ⟨h10.le, le_rfl⟩, sub_nonneg.mpr hge⟩
  have hbdd_S : BddBelow S := bddBelow_Icc.mono Set.inter_subset_left
  set ρ := sInf S
  have hρ_mem : ρ ∈ S := hclosed_S.csInf_mem hne_S hbdd_S
  have hρ_Icc : ρ ∈ Icc ρ1 ρ0 := hρ_mem.1
  have hδρ_nonneg : 0 ≤ δ ρ := hρ_mem.2
  have hδ1_neg : δ ρ1 < 0 := sub_neg.mpr hlt
  have hρ_gt : ρ1 < ρ := by
    rcases eq_or_lt_of_le hρ_Icc.1 with h_eq | h_lt
    · exfalso
      rw [← h_eq] at hδρ_nonneg
      linarith
    · exact h_lt
  have hδ_neg_left : ∀ r ∈ Ioo ρ1 ρ, δ r < 0 := by
    intro r hr
    have hr_not_S : r ∉ S := fun hrs => by linarith [csInf_le hbdd_S hrs, hr.2]
    have hr_Icc : r ∈ Icc ρ1 ρ0 := ⟨hr.1.le, hr.2.le.trans hρ_Icc.2⟩
    by_contra! h_nn
    exact hr_not_S ⟨hr_Icc, h_nn⟩
  have hδρ_le : δ ρ ≤ 0 := by
    have htend : Filter.Tendsto δ (nhdsWithin ρ (Iio ρ)) (nhds (δ ρ)) :=
      hcont_δ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ r in nhdsWithin ρ (Iio ρ), δ r ≤ 0 := by
      filter_upwards [Ioo_mem_nhdsLT hρ_gt] with r hr
      exact (hδ_neg_left r hr).le
    exact le_of_tendsto htend hev
  have hδρ_zero : δ ρ = 0 := le_antisymm hδρ_le hδρ_nonneg
  have hρ_Ioo : ρ ∈ Ioo (0 : ℝ) 1 := ⟨hρ1.trans hρ_gt, hρ_Icc.2.trans_lt hρ0⟩
  have hd : HasDerivAt δ (-(energy (T ρ f) - K ρ) / ρ) ρ :=
    hasDerivAt_deficit hB hbal hρ_Ioo
  have hslope_tend : Filter.Tendsto (slope δ ρ) (nhdsWithin ρ (Iio ρ))
      (nhds (-(energy (T ρ f) - K ρ) / ρ)) :=
    (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1
  have hslope_ev : ∀ᶠ r in nhdsWithin ρ (Iio ρ), 0 ≤ slope δ ρ r := by
    filter_upwards [Ioo_mem_nhdsLT hρ_gt] with r hr
    rw [slope_def_field]
    have hnum : δ r - δ ρ ≤ 0 := by linarith [hδ_neg_left r hr]
    have hden : r - ρ ≤ 0 := by linarith [hr.2]
    exact div_nonneg_of_nonpos hnum hden
  have hderiv_nn : 0 ≤ -(energy (T ρ f) - K ρ) / ρ :=
    ge_of_tendsto hslope_tend hslope_ev
  have hρ_pos : 0 < ρ := hρ_Ioo.1
  have henergy : energy (T ρ f) ≤ K ρ := by
    have := mul_nonneg hderiv_nn hρ_pos.le
    rw [div_mul_cancel₀ _ hρ_pos.ne'] at this
    linarith
  exact ⟨ρ, ⟨hρ_gt, hρ_Icc.2⟩, sub_eq_zero.mp hδρ_zero, henergy⟩

/-- `(M)` Section 10.6 equality-case derivative step (l. 3808–3818; `(C)` l. 589–590):
if `0 < ρ_a`, `ρ_b < 1`, `E D(T_r f) ≥ D(r)` for all `r ∈ [ρ_a, ρ_b]`, and equality holds at
`ρ_1 ∈ [ρ_a, ρ_b)`, then `E(T_{ρ_1} f) ≤ K(ρ_1)`.

Proof plan: for `r ∈ (ρ_1, ρ_b]`, the right difference quotient `(δ(r) - δ(ρ_1)) / (r - ρ_1)` of
`δ(r) = E D(T_r f) - D(r)` is nonnegative. Passing to the limit `r → ρ_1+` via `hasDerivAt_deficit`
gives `-(E(T_{ρ_1} f) - K(ρ_1)) / ρ_1 ≥ 0`, hence `E(T_{ρ_1} f) ≤ K(ρ_1)`. -/
theorem eq_case_energy_le {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0)
    {ρa ρb ρ1 : ℝ} (hρa : 0 < ρa) (hρb : ρb < 1) (hρ1 : ρ1 ∈ Ico ρa ρb)
    (hineq : ∀ r ∈ Icc ρa ρb, Spec.D r ≤ E (fun x => Spec.D (T r f x)))
    (heq : E (fun x => Spec.D (T ρ1 f x)) = Spec.D ρ1) :
    energy (T ρ1 f) ≤ K ρ1 := by
  let δ : ℝ → ℝ := fun r => E (fun x => Spec.D (T r f x)) - Spec.D r
  have hρ1_Ioo : ρ1 ∈ Ioo (0 : ℝ) 1 := ⟨hρa.trans_le hρ1.1, hρ1.2.trans hρb⟩
  have hd : HasDerivAt δ (-(energy (T ρ1 f) - K ρ1) / ρ1) ρ1 :=
    hasDerivAt_deficit hB hbal hρ1_Ioo
  have hslope_tend : Filter.Tendsto (slope δ ρ1) (nhdsWithin ρ1 (Ioi ρ1))
      (nhds (-(energy (T ρ1 f) - K ρ1) / ρ1)) :=
    (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  have hδ1_zero : δ ρ1 = 0 := sub_eq_zero.mpr heq
  have hslope_ev : ∀ᶠ r in nhdsWithin ρ1 (Ioi ρ1), 0 ≤ slope δ ρ1 r := by
    filter_upwards [Ioo_mem_nhdsGT hρ1.2] with r hr
    rw [slope_def_field]
    have hr_Icc : r ∈ Icc ρa ρb := ⟨hρ1.1.trans hr.1.le, hr.2.le⟩
    have hnum : 0 ≤ δ r - δ ρ1 := by
      have : 0 ≤ δ r := sub_nonneg.mpr (hineq r hr_Icc)
      linarith
    have hden : 0 ≤ r - ρ1 := by linarith [hr.1]
    exact div_nonneg hnum hden
  have hderiv_nn : 0 ≤ -(energy (T ρ1 f) - K ρ1) / ρ1 :=
    ge_of_tendsto hslope_tend hslope_ev
  have hρ1_pos : 0 < ρ1 := hρ1_Ioo.1
  have := mul_nonneg hderiv_nn hρ1_pos.le
  rw [div_mul_cancel₀ _ hρ1_pos.ne'] at this
  linarith

end QStab.Cont

end

-- Source module: QStab.Stage2.Cont.CertDefs
section

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# Section 10.7 and (C) Lemma `continuationcert`: certificate definitions

The correlation-cell certificate conditions and the cover of `[1/4, 27/50]` for `(C)` Lemma
`continuationcert` (`refs/check/corrections_and_improvements.tex`, l. 498–564;
`refs/check/programs/continuation.py`), split out of `CertIface.lean` (statements unchanged) so that the
kernel certificate files `QStab/Stage2/Cont/Cert/*.lean` can import them and be imported by `CertIface.lean`:
* `CertAt ρ_a ρ_b ρ`: items (i)–(iv) of `(C)` Lemma `continuationcert` (l. 507–516).
* `contBreak`, `contBreaks`, `contCells`: the 98 closed correlation cells `[ρ_a, ρ_b]` covering
  `[1/4, 27/50]`.
* `contBreaks_bounds` (proved by `decide`) and `cert_cover` (proved by list induction): every
  `ρ ∈ [1/4, 27/50]` lies in a cell `[ρ_a, ρ_b] ∈ contCells` with `1/4 ≤ ρ_a < ρ_b ≤ 27/50`.
-/

namespace QStab.Cont

open Set Real

/-! ## Certificate conditions on a correlation cell (`(C)` Lemma `continuationcert`, l. 503–516) -/

/-- The certificate conditions (i)–(iv) of `(C)` Lemma `continuationcert` (l. 507–516) at a
correlation `ρ` inside a cell `[ρ_a, ρ_b]`, with window endpoints `b = ρ_a - 1/50`,
`c = ρ_b + 1/50`, and tail cutoff `y_1 = 199/200` (`continuation.py` l. 230–277). -/
structure CertAt (ρa ρb ρ : ℝ) : Prop where
  /-- Item (i): `0 < p_*(ρ)` (`(C)` l. 508; `continuation.py` l. 235). -/
  pstar_pos : 0 < pstar ρ
  /-- Item (i): `p_*(ρ) < 1` (`(C)` l. 508; `continuation.py` l. 235). -/
  pstar_lt_one : pstar ρ < 1
  /-- Item (i): `Φ(M(ρ)) > 0` (`(C)` l. 508; `continuation.py` l. 235). -/
  PhiM_pos : 0 < PhiM ρ
  /-- Item (i): `q_{\rm lo}(ρ) > 0` (`(C)` l. 508; `continuation.py` l. 238). -/
  qlo_pos : 0 < qlo ρ
  /-- Item (i): `t_1(ρ) + t_2(ρ) < 2` (`(C)` l. 508; `continuation.py` l. 245). -/
  absorb : t1 ρ + t2 ρ < 2
  /-- Item (ii): `Γ''(ρ, y) > 0` on `[b, y_1]` (`(C)` l. 509; `continuation.py` l. 251). -/
  TP_curv : ∀ y ∈ Icc (ρa - (etaCont : ℝ)) (y1Cont : ℝ), 0 < Gamma2 ρ y
  /-- Item (ii): on `[0, b]`, either `Γ(ρ, y) > 0` or `l_M(ρ, y) < 0` (`(C)` l. 509–510; `continuation.py` l. 253). -/
  TP_left : ∀ y ∈ Icc (0 : ℝ) (ρa - (etaCont : ℝ)), 0 < Gamma ρ y ∨ lM ρ y < 0
  /-- Item (ii): the tail inequality at `y_1 = 199/200` (`(M)` Lemma 10.9(d), l. 3548; `(C)` l. 510;
  `continuation.py` l. 255–257). -/
  TP_tail : 0 < (y1Cont : ℝ) * phi (y1Cont : ℝ) - (1 + pstar ρ) * Fsup ^ 2 - PhiM ρ + pstar ρ * M ρ
  /-- Item (iii): `(V1)` on `[x_*, 1)` (`(C)` l. 511; `continuation.py` l. 259). -/
  V1_tail : ∀ x ∈ Ico (xstar : ℝ) 1, PhiM ρ / (pi0 : ℝ) < P0 ρ x
  /-- Item (iii): `Q_w''(ρ, x) > 0` on `[b, c]` with `w = 7/5` (`(C)` l. 511; `continuation.py` l. 262). -/
  Q_curv : ∀ x ∈ Icc (ρa - (etaCont : ℝ)) (ρb + (etaCont : ℝ)), 0 < Qw2 (wMain : ℝ) ρ x
  /-- Item (iii): `Q_w(ρ, x) > 0` on `[0, b]` with `w = 7/5` (`(C)` l. 511–512; `continuation.py` l. 264). -/
  Q_left : ∀ x ∈ Icc (0 : ℝ) (ρa - (etaCont : ℝ)), 0 < Qw (wMain : ℝ) ρ x
  /-- Item (iii): `Q_w(ρ, x) > 0` on `[c, x_*]` with `w = 7/5` (`(C)` l. 511–512; `continuation.py` l. 266). -/
  Q_mid : ∀ x ∈ Icc (ρb + (etaCont : ℝ)) (xstar : ℝ), 0 < Qw (wMain : ℝ) ρ x
  /-- Item (iii): `Q_w(ρ, x) > 0` on `[x_*, 1)` with `w = 21/500` (`(C)` l. 512–513; `continuation.py` l. 268). -/
  Q_tail : ∀ x ∈ Ico (xstar : ℝ) 1, 0 < Qw (wTail : ℝ) ρ x
  /-- Item (iv): `(Ξ_+)'(ρ, x) > 0` on `[b, c]` (`(C)` l. 514; `continuation.py` l. 270). -/
  KA_deriv_minus : ∀ x ∈ Icc (ρa - (etaCont : ℝ)) (ρb + (etaCont : ℝ)), 0 < XiMinus1 ρ x
  /-- Item (iv): `(Ξ_-)'(ρ, x) > 0` on `[b, c]` (`(C)` l. 514; `continuation.py` l. 270). -/
  KA_deriv_plus : ∀ x ∈ Icc (ρa - (etaCont : ℝ)) (ρb + (etaCont : ℝ)), 0 < XiPlus1 ρ x
  /-- Item (iv): `Ξ_+(ρ, x) < 0` on `[0, b]` (`(C)` l. 514; `continuation.py` l. 272). -/
  KA_left_minus : ∀ x ∈ Icc (0 : ℝ) (ρa - (etaCont : ℝ)), XiMinus ρ x < 0
  /-- Item (iv): `Ξ_-(ρ, x) < 0` on `[0, b]` (`(C)` l. 514; `continuation.py` l. 272). -/
  KA_left_plus : ∀ x ∈ Icc (0 : ℝ) (ρa - (etaCont : ℝ)), XiPlus ρ x < 0
  /-- Item (iv): `Ξ_+(ρ, x) > 0` on `[c, 1)` (`(C)` l. 515; `continuation.py` l. 274). -/
  KA_right_minus : ∀ x ∈ Ico (ρb + (etaCont : ℝ)) 1, 0 < XiMinus ρ x
  /-- Item (iv): `Ξ_-(ρ, x) > 0` on `[c, 1)` (`(C)` l. 515; `continuation.py` l. 274). -/
  KA_right_plus : ∀ x ∈ Ico (ρb + (etaCont : ℝ)) 1, 0 < XiPlus ρ x

/-! ## The 98 correlation cells covering `[1/4, 27/50]` (`continuation.py` l. 279–304) -/

/-- Breakpoint formula `1/4 + 29 m / 25600` for `m ∈ [0, 256]`. -/
def contBreak (m : ℕ) : ℚ := 1 / 4 + 29 * (m : ℚ) / 25600

/-- The 99 breakpoint indices `m` produced by adaptive bisection in `continuation.py`:
step `1` on `[0, 10]` (10 cells), step `2` on `[10, 116]` (53 cells), step `4` on `[116, 256]` (35 cells). -/
def contBreaks : List ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10,
   12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50,
   52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90,
   92, 94, 96, 98, 100, 102, 104, 106, 108, 110, 112, 114, 116,
   120, 124, 128, 132, 136, 140, 144, 148, 152, 156, 160, 164, 168, 172, 176, 180,
   184, 188, 192, 196, 200, 204, 208, 212, 216, 220, 224, 228, 232, 236, 240, 244,
   248, 252, 256]

/-- The 98 correlation cells `(ρ_a, ρ_b)` covering `[1/4, 27/50]`. -/
def contCells : List (ℚ × ℚ) :=
  (contBreaks.zip contBreaks.tail).map (fun p => (contBreak p.1, contBreak p.2))

/-- Every consecutive pair `(m_1, m_2)` of breakpoint indices satisfies `m_1 < m_2 ≤ 256`. -/
theorem contBreaks_bounds :
    ∀ p ∈ contBreaks.zip contBreaks.tail, p.1 < p.2 ∧ p.2 ≤ 256 := by
  decide

private lemma chain_cover {α : Type*} (g : α → ℝ) :
    ∀ (a b : α) (l : List α) {x : ℝ},
      g a ≤ x → x ≤ g ((b :: l).getLast (List.cons_ne_nil b l)) →
      ∃ p ∈ List.zip (a :: b :: l) (b :: l), g p.1 ≤ x ∧ x ≤ g p.2
  | a, b, [], _, hax, hxb => ⟨(a, b), List.mem_cons_self, hax, hxb⟩
  | a, b, c :: l, x, hax, hlast => by
    rcases le_total x (g b) with hxb | hbx
    · exact ⟨(a, b), List.mem_cons_self, hax, hxb⟩
    · obtain ⟨p, hp, hp1, hp2⟩ := chain_cover g b c l hbx hlast
      exact ⟨p, List.mem_cons_of_mem _ hp, hp1, hp2⟩

/-- Coverage of `[1/4, 27/50]` by the 98 cells `contCells` (`(C)` l. 503–504; `continuation.py` l. 298–300). -/
theorem cert_cover {ρ : ℝ} (hρ : ρ ∈ Icc (1 / 4 : ℝ) (27 / 50)) :
    ∃ c ∈ contCells,
      (1 / 4 : ℝ) ≤ (c.1 : ℝ) ∧ (c.1 : ℝ) < (c.2 : ℝ) ∧ (c.2 : ℝ) ≤ 27 / 50 ∧
        ρ ∈ Icc (c.1 : ℝ) (c.2 : ℝ) := by
  have h0 : (contBreak 0 : ℝ) ≤ ρ := by
    have : (contBreak 0 : ℝ) = 1 / 4 := by norm_num [contBreak]
    linarith [hρ.1]
  have h256 : ρ ≤ (contBreak 256 : ℝ) := by
    have : (contBreak 256 : ℝ) = 27 / 50 := by norm_num [contBreak]
    linarith [hρ.2]
  obtain ⟨p, hp, hp1, hp2⟩ :=
    chain_cover (fun m : ℕ => (contBreak m : ℝ)) 0 1 (contBreaks.tail.tail) h0 h256
  have hmem : (contBreak p.1, contBreak p.2) ∈ contCells :=
    List.mem_map.mpr ⟨p, hp, rfl⟩
  obtain ⟨hplt, hple⟩ := contBreaks_bounds p hp
  have hp1_lt : (p.1 : ℝ) < (p.2 : ℝ) := by exact_mod_cast hplt
  have hp2_le : (p.2 : ℝ) ≤ 256 := by exact_mod_cast hple
  have hp1_nn : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg p.1
  refine ⟨(contBreak p.1, contBreak p.2), hmem, ?_, ?_, ?_, hp1, hp2⟩
  · dsimp only; unfold contBreak; push_cast; linarith
  · dsimp only; unfold contBreak; push_cast; linarith
  · dsimp only; unfold contBreak; push_cast; linarith

end QStab.Cont

end

-- Source module: QStab.Stage2.Cont.Cert.IvSound
section

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# C-B5 certificate: real semantics of the interval core `Iv`

Soundness of every operation of `QStab/Stage2/Cont/Cert/Iv.lean` (computational, W4) for the *weak*
membership `Iv.mem I x :↔ (I.ok = true → I.lo/S ≤ x ≤ I.hi/S)`
(design `scratch/cb5/DESIGN.md` §0; interface `scratch/cb5/W5_SPEC.lean`).

* `Iv.mem` and one lemma per operation: `mem_pt`, `mem_cst`, `mem_bad`, `mem_one`, `mem_add`, `mem_sub`,
  `mem_neg`, `mem_dbl`, `mem_mul`, `mem_sq`, `mem_inv`, `mem_sqrt`, `mem_divNat`, `mem_mulNat`, `mem_meet`,
  `mem_hullUp`, `mem_hullDn`, `mem_cube`, `mem_pow5`;
* the decision lemmas `pos_of_posB`, `neg_of_negB`, `nonneg_of_nonnegB`.

Rounding facts: `fdN`/`fdS` round down and `cdN`/`cdS` round up (`fdN_mul_le`, `le_cdN_mul`); the validated
square roots satisfy `sqrtLoN n ^ 2 ≤ n S ≤ sqrtHiN n ^ 2` (`sqrtLoN_mul_self_le`, `le_sqrtHiN_mul_self`).

This file contains no `sorry`.
-/

namespace QStab.Cont.Cert

open Iv

/-! ## Real semantics -/

/-- Real semantics (weak): if valid, `lo/S ≤ x ≤ hi/S`. -/
def Iv.mem (I : Iv) (x : ℝ) : Prop :=
  I.ok = true → (I.lo : ℝ) / (S : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ) / (S : ℝ)

theorem S_pos : (0 : ℝ) < (S : ℝ) := by unfold S; norm_num

theorem S_nat_pos : 0 < S := by unfold S; norm_num

/-! ## `Int` helpers -/

theorem ile_iff (a b : Int) : ile a b = true ↔ a ≤ b := by
  cases a <;> cases b <;> simp [ile, Int.negSucc_eq] <;> omega

theorem ilt_iff (a b : Int) : ilt a b = true ↔ a < b := by
  cases a <;> cases b <;> simp [ilt, Int.negSucc_eq] <;> omega

theorem imin_eq (a b : Int) : imin a b = min a b := by
  unfold imin
  cases h : ile a b
  · have : ¬ a ≤ b := fun h' => by simp [(ile_iff a b).mpr h'] at h
    simp [min_def, this]
  · have : a ≤ b := (ile_iff a b).mp h
    simp [this]

theorem imax_eq (a b : Int) : imax a b = max a b := by
  unfold imax
  cases h : ile a b
  · have : ¬ a ≤ b := fun h' => by simp [(ile_iff a b).mpr h'] at h
    simp [max_def, this]
  · have : a ≤ b := (ile_iff a b).mp h
    simp [this]

theorem fdN_mul_le (x : Int) {d : Nat} (hd : 0 < d) : fdN x d * (d : Int) ≤ x := by
  cases x with
  | ofNat n =>
    change ((n / d : Nat) : Int) * (d : Int) ≤ (n : Int)
    exact_mod_cast Nat.div_mul_le_self n d
  | negSucc n =>
    change Int.negSucc (n / d) * (d : Int) ≤ Int.negSucc n
    rw [Int.negSucc_eq, Int.negSucc_eq]
    have h := Nat.lt_div_mul_add (a := n) hd
    have h' : (n : Int) + 1 ≤ ((n / d : Nat) : Int) * d + d := by exact_mod_cast h
    nlinarith

theorem le_cdN_mul (x : Int) {d : Nat} (hd : 0 < d) : x ≤ cdN x d * (d : Int) := by
  cases x with
  | ofNat n =>
    change (n : Int) ≤ (((n + (d - 1)) / d : Nat) : Int) * (d : Int)
    have h := Nat.lt_div_mul_add (a := n + (d - 1)) hd
    have h3 : n ≤ (n + (d - 1)) / d * d := by omega
    exact_mod_cast h3
  | negSucc n =>
    change Int.negSucc n ≤ Int.negOfNat ((n + 1) / d) * (d : Int)
    rw [Int.negSucc_eq, Int.negOfNat_eq]
    have h := Nat.div_mul_le_self (n + 1) d
    have h' : (((n + 1) / d : Nat) : Int) * d ≤ (n : Int) + 1 := by exact_mod_cast h
    simp only [Int.ofNat_eq_natCast]
    nlinarith

theorem fdS_eq (x : Int) : fdS x = fdN x S := by
  cases x <;> rfl

theorem cdS_eq (x : Int) : cdS x = cdN x S := by
  cases x <;> rfl

/-- `⌊x/d⌋ ≤ x/d` in `ℝ`. -/
theorem fdN_le_div (x : Int) {d : Nat} (hd : 0 < d) : ((fdN x d : Int) : ℝ) ≤ (x : ℝ) / d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [le_div_iff₀ hd']
  exact_mod_cast fdN_mul_le x hd

/-- `x/d ≤ ⌈x/d⌉` in `ℝ`. -/
theorem div_le_cdN (x : Int) {d : Nat} (hd : 0 < d) : (x : ℝ) / d ≤ ((cdN x d : Int) : ℝ) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [div_le_iff₀ hd']
  exact_mod_cast le_cdN_mul x hd

theorem fdS_le_div (x : Int) : ((fdS x : Int) : ℝ) ≤ (x : ℝ) / S := by
  rw [fdS_eq]; exact fdN_le_div x S_nat_pos

theorem div_le_cdS (x : Int) : (x : ℝ) / S ≤ ((cdS x : Int) : ℝ) := by
  rw [cdS_eq]; exact div_le_cdN x S_nat_pos

/-- Lower rounding step: if `q ≤ m/S` (`q = fdS m`) and `m/S² ≤ r`, then `q/S ≤ r`. -/
theorem fdS_div_le {m : Int} {r : ℝ} (h : (m : ℝ) / S / S ≤ r) :
    ((fdS m : Int) : ℝ) / S ≤ r :=
  (div_le_div_of_nonneg_right (fdS_le_div m) S_pos.le).trans h

/-- Upper rounding step: if `r ≤ m/S²`, then `r ≤ cdS m / S`. -/
theorem le_cdS_div {m : Int} {r : ℝ} (h : r ≤ (m : ℝ) / S / S) :
    r ≤ ((cdS m : Int) : ℝ) / S :=
  h.trans (div_le_div_of_nonneg_right (div_le_cdS m) S_pos.le)

/-- Corner bounds for a product of real intervals. -/
theorem mul_mem_corners {a b c d x y : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
      x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  obtain ⟨hax, hxb⟩ := hx
  obtain ⟨hcy, hyd⟩ := hy
  constructor
  · rcases le_total 0 y with hy0 | hy0
    · have h1 : a * y ≤ x * y := mul_le_mul_of_nonneg_right hax hy0
      rcases le_total 0 a with ha0 | ha0
      · have h2 : a * c ≤ a * y := mul_le_mul_of_nonneg_left hcy ha0
        exact (min_le_left _ _).trans ((min_le_left _ _).trans (h2.trans h1))
      · have h2 : a * d ≤ a * y := mul_le_mul_of_nonpos_left hyd ha0
        exact (min_le_left _ _).trans ((min_le_right _ _).trans (h2.trans h1))
    · have h1 : b * y ≤ x * y := mul_le_mul_of_nonpos_right hxb hy0
      rcases le_total 0 b with hb0 | hb0
      · have h2 : b * c ≤ b * y := mul_le_mul_of_nonneg_left hcy hb0
        exact (min_le_right _ _).trans ((min_le_left _ _).trans (h2.trans h1))
      · have h2 : b * d ≤ b * y := mul_le_mul_of_nonpos_left hyd hb0
        exact (min_le_right _ _).trans ((min_le_right _ _).trans (h2.trans h1))
  · rcases le_total 0 y with hy0 | hy0
    · have h1 : x * y ≤ b * y := mul_le_mul_of_nonneg_right hxb hy0
      rcases le_total 0 b with hb0 | hb0
      · have h2 : b * y ≤ b * d := mul_le_mul_of_nonneg_left hyd hb0
        exact (h1.trans h2).trans ((le_max_right _ _).trans (le_max_right _ _))
      · have h2 : b * y ≤ b * c := mul_le_mul_of_nonpos_left hcy hb0
        exact (h1.trans h2).trans ((le_max_left _ _).trans (le_max_right _ _))
    · have h1 : x * y ≤ a * y := mul_le_mul_of_nonpos_right hax hy0
      rcases le_total 0 a with ha0 | ha0
      · have h2 : a * y ≤ a * d := mul_le_mul_of_nonneg_left hyd ha0
        exact (h1.trans h2).trans ((le_max_right _ _).trans (le_max_left _ _))
      · have h2 : a * y ≤ a * c := mul_le_mul_of_nonpos_left hcy ha0
        exact (h1.trans h2).trans ((le_max_left _ _).trans (le_max_left _ _))

/-! ## Validated square roots -/

/-- Validation of the lower root for an arbitrary proposed root `r` (never unfolds `isqrt`). -/
theorem cond_lo_mul_self_le (N r : Nat) :
    cond (Nat.ble (Nat.mul r r) N) r 0 * cond (Nat.ble (Nat.mul r r) N) r 0 ≤ N := by
  cases h : Nat.ble (Nat.mul r r) N
  · simp
  · simpa using Nat.le_of_ble_eq_true h

/-- Validation of the upper root for an arbitrary proposed root `r` (never unfolds `isqrt`). -/
theorem le_cond_hi_mul_self (N r : Nat) :
    N ≤ cond (Nat.ble N (Nat.mul r r)) r
          (cond (Nat.ble N (Nat.mul (Nat.succ r) (Nat.succ r))) (Nat.succ r) (Nat.succ N)) *
        cond (Nat.ble N (Nat.mul r r)) r
          (cond (Nat.ble N (Nat.mul (Nat.succ r) (Nat.succ r))) (Nat.succ r) (Nat.succ N)) := by
  cases h1 : Nat.ble N (Nat.mul r r)
  · cases h2 : Nat.ble N (Nat.mul (Nat.succ r) (Nat.succ r))
    · simp only [cond_false]
      change N ≤ (N + 1) * (N + 1)
      nlinarith
    · simpa using Nat.le_of_ble_eq_true h2
  · simpa using Nat.le_of_ble_eq_true h1

theorem sqrtLoN_mul_self_le (n : Nat) : sqrtLoN n * sqrtLoN n ≤ n * S :=
  cond_lo_mul_self_le (Nat.mul n S) (isqrt (Nat.mul n S))

theorem le_sqrtHiN_mul_self (n : Nat) : n * S ≤ sqrtHiN n * sqrtHiN n :=
  le_cond_hi_mul_self (Nat.mul n S) (isqrt (Nat.mul n S))

/-! ## One lemma per operation -/

theorem Iv.mem_pt (n : ℕ) : (pt n).mem ((n : ℝ) / (S : ℝ)) := by
  intro _
  simp [pt]

theorem Iv.mem_cst {lo hi : ℤ} {x : ℝ} (h1 : (lo : ℝ) / (S : ℝ) ≤ x) (h2 : x ≤ (hi : ℝ) / (S : ℝ)) :
    (cst lo hi).mem x :=
  fun _ => ⟨h1, h2⟩

theorem Iv.mem_bad (x : ℝ) : bad.mem x := by
  intro h
  simp [bad] at h

theorem Iv.mem_one : one.mem 1 := by
  have h := Iv.mem_pt S
  rwa [div_self S_pos.ne'] at h

theorem Iv.mem_add {a b : Iv} {x y : ℝ} (ha : a.mem x) (hb : b.mem y) : (add a b).mem (x + y) := by
  intro hok
  simp only [add, Bool.and_eq_true] at hok
  obtain ⟨h1, h2⟩ := ha hok.1
  obtain ⟨h3, h4⟩ := hb hok.2
  simp only [add, Int.add_def, Int.cast_add, add_div]
  exact ⟨by linarith, by linarith⟩

theorem Iv.mem_sub {a b : Iv} {x y : ℝ} (ha : a.mem x) (hb : b.mem y) : (sub a b).mem (x - y) := by
  intro hok
  simp only [sub, Bool.and_eq_true] at hok
  obtain ⟨h1, h2⟩ := ha hok.1
  obtain ⟨h3, h4⟩ := hb hok.2
  have e1 : Int.sub a.lo b.hi = a.lo - b.hi := rfl
  have e2 : Int.sub a.hi b.lo = a.hi - b.lo := rfl
  simp only [sub, e1, e2, Int.cast_sub, sub_div]
  exact ⟨by linarith, by linarith⟩

theorem Iv.mem_neg {a : Iv} {x : ℝ} (ha : a.mem x) : (neg a).mem (-x) := by
  intro hok
  obtain ⟨h1, h2⟩ := ha hok
  have e1 : Int.neg a.hi = -a.hi := rfl
  have e2 : Int.neg a.lo = -a.lo := rfl
  simp only [neg, e1, e2, Int.cast_neg, neg_div]
  exact ⟨by linarith, by linarith⟩

theorem Iv.mem_dbl {a : Iv} {x : ℝ} (ha : a.mem x) : (dbl a).mem (2 * x) := by
  intro hok
  obtain ⟨h1, h2⟩ := ha hok
  simp only [dbl, Int.add_def, Int.cast_add, add_div]
  exact ⟨by linarith, by linarith⟩

/-- Scaled form of membership: `lo ≤ x S ≤ hi`. -/
theorem Iv.scaled {a : Iv} {x : ℝ} (ha : a.mem x) (hok : a.ok = true) :
    (a.lo : ℝ) ≤ x * S ∧ x * S ≤ (a.hi : ℝ) := by
  obtain ⟨h1, h2⟩ := ha hok
  exact ⟨(div_le_iff₀ S_pos).mp h1, (le_div_iff₀ S_pos).mp h2⟩

theorem Iv.mem_mul {a b : Iv} {x y : ℝ} (ha : a.mem x) (hb : b.mem y) : (mul a b).mem (x * y) := by
  intro hok
  simp only [mul, Bool.and_eq_true] at hok
  obtain ⟨h1, h2⟩ := Iv.scaled ha hok.1
  obtain ⟨h3, h4⟩ := Iv.scaled hb hok.2
  obtain ⟨hc1, hc2⟩ := mul_mem_corners ⟨h1, h2⟩ ⟨h3, h4⟩
  have hS := S_pos
  have hxy : x * S * (y * S) / S / S = x * y := by field_simp
  simp only [mul, Int.mul_def, imin_eq, imax_eq]
  constructor
  · apply fdS_div_le
    push_cast
    rw [← hxy]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hc1 hS.le) hS.le
  · apply le_cdS_div
    push_cast
    rw [← hxy]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hc2 hS.le) hS.le

theorem Iv.mem_sq {a : Iv} {x : ℝ} (ha : a.mem x) : (sq a).mem (x ^ 2) := by
  have hS := S_pos
  have hx2 : x ^ 2 = x * S * (x * S) / S / S := by field_simp
  unfold sq
  simp only [Int.mul_def]
  cases h1 : ile 0 a.lo
  · cases h2 : ile a.hi 0
    · -- `lo < 0 < hi`
      intro hok
      obtain ⟨hl, hh⟩ := Iv.scaled ha hok
      simp only [cond_false]
      constructor
      · simp only [Int.cast_zero, zero_div]; positivity
      · apply le_cdS_div
        rw [imax_eq, hx2]
        apply div_le_div_of_nonneg_right _ hS.le
        apply div_le_div_of_nonneg_right _ hS.le
        push_cast
        rcases le_total 0 (x * S) with h0 | h0
        · exact le_max_of_le_right (by nlinarith)
        · exact le_max_of_le_left (by nlinarith)
    · -- `hi ≤ 0`
      intro hok
      obtain ⟨hl, hh⟩ := Iv.scaled ha hok
      have hhi : (a.hi : ℝ) ≤ 0 := by exact_mod_cast (ile_iff a.hi 0).mp h2
      simp only [cond_false, cond_true]
      constructor
      · apply fdS_div_le
        rw [hx2]
        apply div_le_div_of_nonneg_right _ hS.le
        apply div_le_div_of_nonneg_right _ hS.le
        push_cast
        nlinarith
      · apply le_cdS_div
        rw [hx2]
        apply div_le_div_of_nonneg_right _ hS.le
        apply div_le_div_of_nonneg_right _ hS.le
        push_cast
        nlinarith
  · -- `0 ≤ lo`
    intro hok
    obtain ⟨hl, hh⟩ := Iv.scaled ha hok
    have hlo : (0 : ℝ) ≤ a.lo := by exact_mod_cast (ile_iff 0 a.lo).mp h1
    simp only [cond_true]
    constructor
    · apply fdS_div_le
      rw [hx2]
      apply div_le_div_of_nonneg_right _ hS.le
      apply div_le_div_of_nonneg_right _ hS.le
      push_cast
      nlinarith
    · apply le_cdS_div
      rw [hx2]
      apply div_le_div_of_nonneg_right _ hS.le
      apply div_le_div_of_nonneg_right _ hS.le
      push_cast
      nlinarith

theorem Iv.mem_inv {a : Iv} {x : ℝ} (ha : a.mem x) : (inv a).mem x⁻¹ := by
  rcases a with ⟨lo, hi, ok⟩
  have hS := S_pos
  rcases lo with (_ | n) | n
  · exact Iv.mem_bad _
  · rcases hi with (_ | m) | m
    · exact Iv.mem_bad _
    · intro hok
      change ok = true at hok
      obtain ⟨hl, hh⟩ := Iv.scaled ha hok
      change ((Int.ofNat (n + 1) : Int) : ℝ) ≤ x * S at hl
      change x * S ≤ ((Int.ofNat (m + 1) : Int) : ℝ) at hh
      simp only [Int.ofNat_eq_natCast, Int.cast_natCast] at hl hh
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      push_cast at hl hh
      have hxS : 0 < x * S := lt_of_lt_of_le hn hl
      have hx : 0 < x := lt_of_mul_lt_mul_right (by rw [zero_mul]; exact hxS) hS.le
      change ((Int.ofNat (S2 / (m + 1)) : Int) : ℝ) / S ≤ x⁻¹ ∧
        x⁻¹ ≤ ((Int.ofNat ((S2 + n) / (n + 1)) : Int) : ℝ) / S
      simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
      have hS2 : ((S2 : ℕ) : ℝ) = (S : ℝ) * S := by unfold S2 S; norm_num
      constructor
      · -- `⌊S²/(m+1)⌋ / S ≤ S²/((m+1) S) = S/(m+1) ≤ x⁻¹`
        have h1 : ((S2 / (m + 1) : ℕ) : ℝ) ≤ (S2 : ℝ) / ((m : ℝ) + 1) := by
          have := Nat.cast_div_le (m := S2) (n := m + 1) (α := ℝ)
          simpa using this
        rw [div_le_iff₀ hS]
        calc ((S2 / (m + 1) : ℕ) : ℝ) ≤ (S2 : ℝ) / ((m : ℝ) + 1) := h1
          _ = S * S / ((m : ℝ) + 1) := by rw [hS2]
          _ ≤ x⁻¹ * S := by
            rw [div_le_iff₀ hm]
            have : x⁻¹ * S * ((m : ℝ) + 1) ≥ x⁻¹ * S * (x * S) :=
              mul_le_mul_of_nonneg_left hh (by positivity)
            have hxx : x⁻¹ * S * (x * S) = S * S := by field_simp
            linarith
      · -- `x⁻¹ ≤ S/(n+1) = S²/((n+1) S) ≤ ⌈S²/(n+1)⌉ / S`
        have hq := Nat.lt_div_mul_add (a := S2 + n) (b := n + 1) (by omega)
        have hq' : S2 ≤ (S2 + n) / (n + 1) * (n + 1) := by omega
        have hq'' : (S2 : ℝ) ≤ (((S2 + n) / (n + 1) : ℕ) : ℝ) * ((n : ℝ) + 1) := by
          exact_mod_cast hq'
        rw [le_div_iff₀ hS]
        have hxx : x⁻¹ * S * (x * S) = S * S := by field_simp
        have h3 : x⁻¹ * S * ((n : ℝ) + 1) ≤ x⁻¹ * S * (x * S) :=
          mul_le_mul_of_nonneg_left hl (by positivity)
        rw [hS2] at hq''
        nlinarith
    · exact Iv.mem_bad _
  · exact Iv.mem_bad _

theorem Iv.mem_sqrt {a : Iv} {x : ℝ} (ha : a.mem x) : (Iv.sqrt a).mem (Real.sqrt x) := by
  intro hok
  change a.ok = true at hok
  obtain ⟨hl, hh⟩ := Iv.scaled ha hok
  have hS := S_pos
  have hr := sqrtLoN_mul_self_le a.lo.toNat
  have hR := le_sqrtHiN_mul_self a.hi.toNat
  change ((Int.ofNat (sqrtLoN a.lo.toNat) : Int) : ℝ) / S ≤ Real.sqrt x ∧
    Real.sqrt x ≤ ((Int.ofNat (sqrtHiN a.hi.toNat) : Int) : ℝ) / S
  generalize sqrtLoN a.lo.toNat = r at hr ⊢
  generalize sqrtHiN a.hi.toNat = R at hR ⊢
  simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
  constructor
  · -- lower end
    rcases Nat.eq_zero_or_pos r with hr0 | hr0
    · rw [hr0]; simp [Real.sqrt_nonneg]
    · -- then `a.lo.toNat > 0`, so `a.lo > 0`
      have hpos : 0 < a.lo.toNat := by
        rcases Nat.eq_zero_or_pos a.lo.toNat with h0 | h0
        · rw [h0, Nat.zero_mul] at hr
          have : r * r = 0 := Nat.le_zero.mp hr
          have h := mul_self_eq_zero.mp this
          omega
        · exact h0
      have hlo : (a.lo.toNat : ℤ) = a.lo := Int.toNat_of_nonneg (by omega)
      have hlo' : ((a.lo.toNat : ℕ) : ℝ) = (a.lo : ℝ) := by exact_mod_cast hlo
      have hrr : (r : ℝ) * r ≤ (a.lo.toNat : ℝ) * S := by exact_mod_cast hr
      rw [hlo'] at hrr
      have hlo0 : (0 : ℝ) < a.lo := by rw [← hlo']; exact_mod_cast hpos
      have hx0 : 0 ≤ x := by
        have h1 : 0 < x * S := lt_of_lt_of_le hlo0 hl
        exact (lt_of_mul_lt_mul_right (by rw [zero_mul]; exact h1) hS.le).le
      rw [Real.le_sqrt (by positivity) hx0]
      rw [div_pow, div_le_iff₀ (by positivity)]
      have h2 : (a.lo : ℝ) * S ≤ x * S * S := mul_le_mul_of_nonneg_right hl hS.le
      nlinarith
  · -- upper end
    rcases le_or_gt x 0 with hx0 | hx0
    · rw [Real.sqrt_eq_zero'.mpr hx0]; positivity
    · have hxS : 0 < x * S := mul_pos hx0 hS
      have hhi0 : (0 : ℝ) < a.hi := lt_of_lt_of_le hxS hh
      have hhi : (a.hi.toNat : ℤ) = a.hi := Int.toNat_of_nonneg (by exact_mod_cast hhi0.le)
      have hhi' : ((a.hi.toNat : ℕ) : ℝ) = (a.hi : ℝ) := by exact_mod_cast hhi
      have hRR : (a.hi.toNat : ℝ) * S ≤ (R : ℝ) * R := by exact_mod_cast hR
      rw [hhi'] at hRR
      rw [Real.sqrt_le_left (by positivity), div_pow, le_div_iff₀ (by positivity)]
      have h2 : x * S * S ≤ (a.hi : ℝ) * S := mul_le_mul_of_nonneg_right hh hS.le
      nlinarith

theorem Iv.mem_divNat {a : Iv} {x : ℝ} (ha : a.mem x) {d : ℕ} (hd : 0 < d) :
    (divNat a d).mem (x / (d : ℝ)) := by
  intro hok
  change a.ok = true at hok
  obtain ⟨h1, h2⟩ := ha hok
  have hS := S_pos
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  change ((fdN a.lo d : Int) : ℝ) / S ≤ x / d ∧ x / d ≤ ((cdN a.hi d : Int) : ℝ) / S
  constructor
  · calc ((fdN a.lo d : Int) : ℝ) / S ≤ (a.lo : ℝ) / d / S :=
          div_le_div_of_nonneg_right (fdN_le_div a.lo hd) hS.le
      _ = (a.lo : ℝ) / S / d := by ring
      _ ≤ x / d := div_le_div_of_nonneg_right h1 hd'.le
  · calc x / d ≤ (a.hi : ℝ) / S / d := div_le_div_of_nonneg_right h2 hd'.le
      _ = (a.hi : ℝ) / d / S := by ring
      _ ≤ ((cdN a.hi d : Int) : ℝ) / S := div_le_div_of_nonneg_right (div_le_cdN a.hi hd) hS.le

theorem Iv.mem_mulNat {a : Iv} {x : ℝ} (ha : a.mem x) (n : ℕ) : (mulNat a n).mem (x * (n : ℝ)) := by
  intro hok
  change a.ok = true at hok
  obtain ⟨h1, h2⟩ := ha hok
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  change ((Int.mul a.lo (Int.ofNat n) : Int) : ℝ) / S ≤ x * n ∧
    x * n ≤ ((Int.mul a.hi (Int.ofNat n) : Int) : ℝ) / S
  simp only [Int.mul_def, Int.ofNat_eq_natCast, Int.cast_mul, Int.cast_natCast]
  constructor
  · calc (a.lo : ℝ) * n / S = (a.lo : ℝ) / S * n := by ring
      _ ≤ x * n := mul_le_mul_of_nonneg_right h1 hn
  · calc x * n ≤ (a.hi : ℝ) / S * n := mul_le_mul_of_nonneg_right h2 hn
      _ = (a.hi : ℝ) * n / S := by ring

theorem Iv.mem_meet {a b : Iv} {x : ℝ} (ha : a.mem x) (hb : b.mem x) : (meet a b).mem x := by
  unfold meet
  cases hA : a.ok
  · simpa [hA] using hb
  · cases hB : b.ok
    · simpa [hA, hB] using ha
    · intro _
      obtain ⟨h1, h2⟩ := ha hA
      obtain ⟨h3, h4⟩ := hb hB
      simp only [cond_true, imax_eq, imin_eq, Int.cast_max, Int.cast_min]
      have hS := S_pos
      constructor
      · rw [← max_div_div_right hS.le]
        exact max_le h1 h3
      · rw [← min_div_div_right hS.le]
        exact le_min h2 h4

/-- monotone hull: `a ∋ f(l)`, `b ∋ f(h)`, `f(l) ≤ y ≤ f(h)` -/
theorem Iv.mem_hullUp {a b : Iv} {u y v : ℝ} (ha : a.mem u) (hb : b.mem v) (h1 : u ≤ y) (h2 : y ≤ v) :
    (hullUp a b).mem y := by
  intro hok
  simp only [hullUp, Bool.and_eq_true] at hok
  exact ⟨(ha hok.1).1.trans h1, h2.trans (hb hok.2).2⟩

/-- antitone hull: `a ∋ f(l)` (the larger), `b ∋ f(h)` (the smaller), `f(h) ≤ y ≤ f(l)` -/
theorem Iv.mem_hullDn {a b : Iv} {u y v : ℝ} (ha : a.mem v) (hb : b.mem u) (h1 : u ≤ y) (h2 : y ≤ v) :
    (hullDn a b).mem y := by
  intro hok
  simp only [hullDn, Bool.and_eq_true] at hok
  exact ⟨(hb hok.2).1.trans h1, h2.trans (ha hok.1).2⟩

theorem Iv.mem_cube {a : Iv} {x : ℝ} (ha : a.mem x) : (cube a).mem (x ^ 3) := by
  have h := Iv.mem_mul (Iv.mem_sq ha) ha
  have e : x ^ 2 * x = x ^ 3 := by ring
  rw [e] at h
  exact h

theorem Iv.mem_pow5 {a : Iv} {x : ℝ} (ha : a.mem x) : (pow5 a).mem (x ^ 5) := by
  have h := Iv.mem_mul (Iv.mem_sq (Iv.mem_sq ha)) ha
  have e : (x ^ 2) ^ 2 * x = x ^ 5 := by ring
  rw [e] at h
  exact h

theorem Iv.pos_of_posB {a : Iv} {x : ℝ} (h : posB a = true) (ha : a.mem x) : 0 < x := by
  simp only [posB, Bool.and_eq_true] at h
  obtain ⟨hok, hlt⟩ := h
  have hlo : (0 : ℝ) < a.lo := by exact_mod_cast (ilt_iff 0 a.lo).mp hlt
  have := (Iv.scaled ha hok).1
  have hS := S_pos
  nlinarith

theorem Iv.neg_of_negB {a : Iv} {x : ℝ} (h : negB a = true) (ha : a.mem x) : x < 0 := by
  simp only [negB, Bool.and_eq_true] at h
  obtain ⟨hok, hlt⟩ := h
  have hhi : (a.hi : ℝ) < 0 := by exact_mod_cast (ilt_iff a.hi 0).mp hlt
  have := (Iv.scaled ha hok).2
  have hS := S_pos
  nlinarith

theorem Iv.nonneg_of_nonnegB {a : Iv} {x : ℝ} (h : nonnegB a = true) (ha : a.mem x) : 0 ≤ x := by
  simp only [nonnegB, Bool.and_eq_true] at h
  obtain ⟨hok, hle⟩ := h
  have hlo : (0 : ℝ) ≤ a.lo := by exact_mod_cast (ile_iff 0 a.lo).mp hle
  have := (Iv.scaled ha hok).1
  have hS := S_pos
  nlinarith

end QStab.Cont.Cert

end

-- Source module: QStab.Stage2.Cont.Cert.ElemSound
section

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# C-B5 certificate: soundness of the elementary evaluators

Real semantics of the elementary evaluators of `QStab/Stage2/Cont/Cert/Iv.lean` (W4):
`sigM`, `sigP` (`σ_∓`), `rs` (`σ^{-1/2}`), `phiOf`, `dphiOf`, `ddphiOf` (`φ, φ', φ''` from `σ_∓^{-1/2}`,
`(M)` Lemma 10.2), `DI` (`D`), `eI` (`e`, `(M)` Lemma 10.3(ii)), `sOfI` (`s(x)`), `s0I` (`s₀ = 2^{-1/4}`)
(interface `scratch/cb5/W5_SPEC.lean`). The `rpow` forms of `Defs.lean` are converted to square roots:
`σ^{-1/2} = (√σ)⁻¹`, `σ^{-k/2} = (σ^{-1/2})^k` (`σ > 0`), `u^{-3/2} = (u √u)⁻¹` (`u > 0`).

This file contains no `sorry`.
-/

namespace QStab.Cont.Cert

open Set Real Iv

/-! ## `rpow` conversions -/

theorem rpow_neg_half_eq_inv_sqrt {σ : ℝ} (hσ : 0 ≤ σ) : σ ^ (-(1 / 2 : ℝ)) = (Real.sqrt σ)⁻¹ := by
  rw [Real.rpow_neg hσ, Real.sqrt_eq_rpow]

theorem rpow_neg_half_pow {σ : ℝ} (hσ : 0 ≤ σ) (k : ℕ) :
    σ ^ (-((k : ℝ) / 2)) = (σ ^ (-(1 / 2 : ℝ))) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hσ]
  congr 1
  ring

theorem rpow_neg_three_halves {u : ℝ} (hu : 0 < u) : u ^ (-(3 / 2 : ℝ)) = (u * Real.sqrt u)⁻¹ := by
  rw [Real.rpow_neg hu.le, Real.sqrt_eq_rpow]
  congr 1
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hu, Real.rpow_one]

theorem sigmaM_pos' {x : ℝ} (hx : |x| < 1) : 0 < sigmaM x := by
  unfold sigmaM
  have := (abs_lt.mp hx).2
  linarith

theorem sigmaP_pos' {x : ℝ} (hx : |x| < 1) : 0 < sigmaP x := by
  unfold sigmaP
  have := (abs_lt.mp hx).1
  linarith

/-! ## Evaluators -/

theorem mem_sigM {X : Iv} {x : ℝ} (h : X.mem x) : (sigM X).mem (sigmaM x) := by
  have h2 := Iv.mem_divNat (Iv.mem_sub Iv.mem_one h) (d := 2) (by norm_num)
  unfold sigmaM
  simpa [sigM] using h2

theorem mem_sigP {X : Iv} {x : ℝ} (h : X.mem x) : (sigP X).mem (sigmaP x) := by
  have h2 := Iv.mem_divNat (Iv.mem_add Iv.mem_one h) (d := 2) (by norm_num)
  unfold sigmaP
  simpa [sigP] using h2

theorem mem_rs {A : Iv} {σ : ℝ} (hσ : 0 ≤ σ) (h : A.mem σ) : (rs A).mem (σ ^ (-(1 / 2 : ℝ))) := by
  rw [rpow_neg_half_eq_inv_sqrt hσ]
  exact Iv.mem_inv (Iv.mem_sqrt h)

theorem mem_phiOf {x : ℝ} {A B : Iv} (hA : A.mem (sigmaM x ^ (-(1 / 2 : ℝ))))
    (hB : B.mem (sigmaP x ^ (-(1 / 2 : ℝ)))) : (phiOf A B).mem (phi x) := by
  have h := Iv.mem_divNat (Iv.mem_sub hA hB) (d := 4) (by norm_num)
  unfold phi
  simpa [phiOf] using h

theorem mem_dphiOf {x : ℝ} (hx : |x| < 1) {A B : Iv} (hA : A.mem (sigmaM x ^ (-(1 / 2 : ℝ))))
    (hB : B.mem (sigmaP x ^ (-(1 / 2 : ℝ)))) : (dphiOf A B).mem (dphi x) := by
  have h := Iv.mem_divNat (Iv.mem_add (Iv.mem_cube hA) (Iv.mem_cube hB)) (d := 16) (by norm_num)
  have hM := rpow_neg_half_pow (sigmaM_pos' hx).le 3
  have hP := rpow_neg_half_pow (sigmaP_pos' hx).le 3
  unfold dphi
  rw [show (-(3 / 2 : ℝ)) = -(((3 : ℕ) : ℝ) / 2) by norm_num, hM, hP]
  simpa [dphiOf] using h

theorem mem_ddphiOf {x : ℝ} (hx : |x| < 1) {A B : Iv} (hA : A.mem (sigmaM x ^ (-(1 / 2 : ℝ))))
    (hB : B.mem (sigmaP x ^ (-(1 / 2 : ℝ)))) : (ddphiOf A B).mem (ddphi x) := by
  have h := Iv.mem_divNat (Iv.mem_mulNat (Iv.mem_sub (Iv.mem_pow5 hA) (Iv.mem_pow5 hB)) 3)
    (d := 64) (by norm_num)
  have hM := rpow_neg_half_pow (sigmaM_pos' hx).le 5
  have hP := rpow_neg_half_pow (sigmaP_pos' hx).le 5
  unfold ddphi
  rw [show (-(5 / 2 : ℝ)) = -(((5 : ℕ) : ℝ) / 2) by norm_num, hM, hP]
  have e : ∀ a b : ℝ, (a - b) * ((3 : ℕ) : ℝ) / ((64 : ℕ) : ℝ) = 3 * (a - b) / 64 := by
    intro a b; push_cast; ring
  rw [← e]
  exact h

theorem mem_DI {X : Iv} {x : ℝ} (h : X.mem x) : (DI X).mem (Spec.D x) := by
  unfold DI Spec.D
  exact Iv.mem_sqrt (Iv.mem_add Iv.mem_one (Iv.mem_sqrt (Iv.mem_sub Iv.mem_one (Iv.mem_sq h))))

/-- `s ∈ [0, s₀]` implies `s⁴ ≤ 1/2`. -/
theorem pow_four_le_half {s : ℝ} (hs : s ∈ Icc 0 s0) : s ^ 4 ≤ 1 / 2 := by
  have hs0 : s0 ^ 4 = 1 / 2 := by
    have h1 : s0 ^ 2 = Real.sqrt (1 / 2) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have h2 : s0 ^ 4 = (s0 ^ 2) ^ 2 := by ring
    rw [h2, h1, Real.sq_sqrt (by norm_num)]
  rw [← hs0]
  exact pow_le_pow_left₀ hs.1 hs.2 4

theorem mem_eI {X : Iv} {s : ℝ} (hs : s ∈ Icc 0 s0) (h : X.mem s) : (eI X).mem (eFun s) := by
  have hs2 := Iv.mem_sq h
  have hs4 := Iv.mem_sq hs2
  have hom := Iv.mem_sub Iv.mem_one hs4
  have hinner := Iv.mem_mul (Iv.mem_mul hs4 hs2) (Iv.mem_inv (Iv.mem_mul hom (Iv.mem_sqrt hom)))
  have hfin := Iv.mem_dbl (Iv.mem_sqrt (Iv.mem_add Iv.mem_one hinner))
  have hu : 0 < 1 - s ^ 4 := by linarith [pow_four_le_half hs]
  have he : eFun s = 2 * Real.sqrt (1 + (s ^ 2) ^ 2 * s ^ 2 *
      ((1 - (s ^ 2) ^ 2) * Real.sqrt (1 - (s ^ 2) ^ 2))⁻¹) := by
    unfold eFun
    rw [rpow_neg_three_halves hu, show (s ^ 2) ^ 2 = s ^ 4 by ring,
      show s ^ 4 * s ^ 2 = s ^ 6 by ring]
  rw [he]
  exact hfin

theorem mem_sOfI {X : Iv} {x : ℝ} (h : X.mem x) : (sOfI X).mem (sOf x) := by
  unfold sOfI sOf
  have h1 := mem_sigM h
  unfold sigmaM at h1
  exact Iv.mem_sqrt (Iv.mem_sqrt h1)

theorem mem_s0I : s0I.mem s0 := by
  unfold s0I s0
  have h := Iv.mem_pt 9223372036854775808
  have e : ((9223372036854775808 : ℕ) : ℝ) / (S : ℝ) = 1 / 2 := by
    unfold S; norm_num
  rw [e] at h
  exact Iv.mem_sqrt (Iv.mem_sqrt h)

end QStab.Cont.Cert

end

-- Source module: QStab.Stage2.Cont.Cert.FSound
section

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# C-B5 certificate: soundness of the `J`-table and of the enclosures `FI`, `FsupI`

Real semantics of the `J`-table interface of `QStab/Stage2/Cont/Cert/Iv.lean` (W4): the table property
`TabOK t` (every step of `stepOK` holds, as checked by the kernel chunks `JCheck*.lean`), and the enclosures
`FI t X ∋ F(x)` (`x ∈ X ⊆ [0, 1)`) and `FsupI t ∋ F(1) = J(s₀)`
(`(M)` Lemma 10.3, `(C)` l. 518–529; interface `scratch/cb5/W5_SPEC.lean`).

Mathematics. `e` is continuous, nondecreasing and convex on `[0, s₀]` (`eFun_convexOn`, `Scalar.lean`), so on
each grid step `[t_k, t_{k+1}]`, `t_k = k/4096`, Hermite–Hadamard gives
`e(m_k)/N ≤ ∫_{t_k}^{t_{k+1}} e ≤ (e(t_k) + e(t_{k+1}))/(2N)` (`integral_eFun_HH`). `stepOK` certifies
`lo_{k+1} - lo_k ≤ e(m_k)/N` and `hi_{k+1} - hi_k ≥ (e(t_k) + e(t_{k+1}))/(2N)` (`step_real`), hence by
telescoping `lo_k - lo_j ≤ J(t_k) - J(t_j) ≤ hi_k - hi_j` (`J_table_diff`, `table_diff`). With
`F(x) = F(1) - J(s(x))` (`F_eq_Fsup_sub_J`),
`F(x) = (J(t_K) - J(t_k)) + ∫_{t_K}^{s₀} e - ∫_{t_k}^{s(x)} e`, and the top and partial pieces are enclosed by
Hermite–Hadamard (`mem_topI`, `mem_pieceI`).

This file contains no `sorry`.
-/

namespace QStab.Cont.Cert

open Set Real Iv

/-! ## Real-analysis layer -/

private lemma fs_s0_nonneg : 0 ≤ s0 := Real.sqrt_nonneg _

private lemma fs_s0_pow_four : s0 ^ 4 = 1 / 2 := by
  have h1 : s0 ^ 2 = Real.sqrt (1 / 2) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have h2 : s0 ^ 4 = (s0 ^ 2) ^ 2 := by ring
  rw [h2, h1, Real.sq_sqrt (by norm_num)]

private lemma fs_eFun_nonneg (s : ℝ) : 0 ≤ eFun s := by unfold eFun; positivity

private lemma fs_sOf_nonneg (x : ℝ) : 0 ≤ sOf x := Real.sqrt_nonneg _

private lemma fs_sOf_le_s0 {x : ℝ} (hx : 0 ≤ x) : sOf x ≤ s0 := by
  unfold sOf s0
  apply Real.sqrt_le_sqrt
  apply Real.sqrt_le_sqrt
  linarith

private lemma fs_eFun_intervalIntegrable {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ s0) :
    IntervalIntegrable eFun MeasureTheory.volume a b :=
  (eFun_continuousOn.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab

/-- Hermite–Hadamard bounds for `e` on `[a, b] ⊆ [0, s₀]` (`(C)` l. 524–525). -/
theorem integral_eFun_HH {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ s0) :
    eFun ((a + b) / 2) * (b - a) ≤ ∫ s in a..b, eFun s ∧
      ∫ s in a..b, eFun s ≤ (eFun a + eFun b) / 2 * (b - a) :=
  hermite_hadamard_subinterval hab
    (eFun_convexOn.subset (Icc_subset_Icc ha hb) (convex_Icc a b))
    (eFun_continuousOn.mono (Icc_subset_Icc ha hb))

/-- `J b - J a = ∫_a^b e` for `0 ≤ a ≤ b ≤ s₀`. -/
theorem J_sub_J {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ s0) :
    J b - J a = ∫ s in a..b, eFun s := by
  unfold J
  rw [sub_eq_iff_eq_add', intervalIntegral.integral_add_adjacent_intervals
    (fs_eFun_intervalIntegrable le_rfl ha (hab.trans hb)) (fs_eFun_intervalIntegrable ha hab hb)]

private lemma fs_J_zero : J 0 = 0 := by
  unfold J
  simp

/-- `∫_a^b e ≤ ∫_a^c e` for `0 ≤ a ≤ b ≤ c ≤ s₀` (`e ≥ 0`). -/
theorem integral_eFun_mono_right {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hc : c ≤ s0) : ∫ s in a..b, eFun s ≤ ∫ s in a..c, eFun s := by
  have h1 := J_sub_J ha hab (hbc.trans hc)
  have h2 := J_sub_J ha (hab.trans hbc) hc
  have h3 := J_sub_J (ha.trans hab) hbc hc
  have h4 : 0 ≤ ∫ s in b..c, eFun s :=
    intervalIntegral.integral_nonneg hbc (fun s _ => fs_eFun_nonneg s)
  linarith

/-- Correlated telescoping of a real-valued `J`-table on the grid `t_k = k / N`, `k ≤ K`, `t_K ≤ s₀`:
if every step satisfies the midpoint (lower) and trapezoid (upper) inequalities, then
`lo k - lo j ≤ J (t_k) - J (t_j) ≤ hi k - hi j` for `j ≤ k ≤ K`. -/
theorem J_table_diff {N : ℝ} (hN : 0 < N) {K : ℕ} (hK : (K : ℝ) / N ≤ s0) {lo hi : ℕ → ℝ}
    (hlo : ∀ k < K, lo (k + 1) - lo k ≤ eFun ((2 * k + 1) / (2 * N)) / N)
    (hhi : ∀ k < K, (eFun (k / N) + eFun ((k + 1) / N)) / (2 * N) ≤ hi (k + 1) - hi k) :
    ∀ j k : ℕ, j ≤ k → k ≤ K →
      lo k - lo j ≤ J ((k : ℝ) / N) - J ((j : ℝ) / N) ∧
        J ((k : ℝ) / N) - J ((j : ℝ) / N) ≤ hi k - hi j := by
  intro j k hjk hkK
  induction k, hjk using Nat.le_induction with
  | base => simp
  | succ k hjk ih =>
    have hkK' : k < K := hkK
    obtain ⟨ih1, ih2⟩ := ih hkK'.le
    have ha : (0 : ℝ) ≤ (k : ℝ) / N := by positivity
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    have hab : (k : ℝ) / N ≤ ((k : ℝ) + 1) / N := by
      apply div_le_div_of_nonneg_right _ hN.le
      linarith
    have hb : ((k : ℝ) + 1) / N ≤ s0 := by
      refine le_trans ?_ hK
      apply div_le_div_of_nonneg_right _ hN.le
      have : ((k + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hkK'
      rw [hcast] at this
      exact this
    obtain ⟨hHH1, hHH2⟩ := integral_eFun_HH ha hab hb
    have hJ := J_sub_J ha hab hb
    have hmid : ((k : ℝ) / N + ((k : ℝ) + 1) / N) / 2 = (2 * k + 1) / (2 * N) := by
      field_simp; ring
    have hlen : ((k : ℝ) + 1) / N - (k : ℝ) / N = 1 / N := by
      field_simp; ring
    rw [hmid, hlen] at hHH1
    rw [hlen] at hHH2
    have hs1 := hlo k hkK'
    have hs2 := hhi k hkK'
    rw [hcast]
    constructor
    · have : eFun ((2 * k + 1) / (2 * N)) / N = eFun ((2 * k + 1) / (2 * N)) * (1 / N) := by ring
      linarith
    · have : (eFun (k / N) + eFun ((k + 1) / N)) / (2 * N) =
          (eFun (k / N) + eFun ((k + 1) / N)) / 2 * (1 / N) := by
        field_simp
      linarith

/-! ## The grid `t_k = k / 4096` inside `[0, s₀]` -/

/-- `t_K = 3444/4096 ≤ s₀` (since `(3444/4096)^4 ≤ 1/2 = s₀^4`). -/
theorem KT_div_le_s0 : (3444 : ℝ) / 4096 ≤ s0 :=
  le_of_pow_le_pow_left₀ (n := 4) (by norm_num) fs_s0_nonneg (by rw [fs_s0_pow_four]; norm_num)

theorem KT_cast : ((KT : ℕ) : ℝ) = 3444 := by unfold KT; norm_num

theorem S_eq : (S : ℝ) = 18446744073709551616 := by unfold S; norm_num

theorem grid_real (k : ℕ) : ((gridN k : ℕ) : ℝ) / S = (k : ℝ) / 4096 := by
  change ((k * GS : ℕ) : ℝ) / S = (k : ℝ) / 4096
  rw [Nat.cast_mul, S_eq]
  unfold GS
  push_cast
  ring

theorem kGS_real (k : ℕ) : ((Nat.mul k GS : ℕ) : ℝ) / S = (k : ℝ) / 4096 :=
  grid_real k

theorem mid_real (k : ℕ) : ((midN k : ℕ) : ℝ) / S = (2 * (k : ℝ) + 1) / (2 * 4096) := by
  change (((2 * k + 1) * 2251799813685248 : ℕ) : ℝ) / S = (2 * (k : ℝ) + 1) / (2 * 4096)
  rw [S_eq]
  push_cast
  ring

theorem grid_mem {k : ℕ} (hk : k ≤ KT) : (k : ℝ) / 4096 ∈ Icc 0 s0 := by
  refine ⟨by positivity, le_trans ?_ KT_div_le_s0⟩
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have : (k : ℝ) ≤ (KT : ℕ) := by exact_mod_cast hk
  rwa [KT_cast] at this

theorem mid_mem {k : ℕ} (hk : k < KT) : (2 * (k : ℝ) + 1) / (2 * 4096) ∈ Icc 0 s0 := by
  refine ⟨by positivity, le_trans ?_ KT_div_le_s0⟩
  have : (k : ℝ) + 1 ≤ (KT : ℕ) := by exact_mod_cast hk
  rw [KT_cast] at this
  rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
  nlinarith

/-! ## Rounding helpers -/

private lemma fs_toNat_le {z : ℤ} {v : ℝ} (h : (z : ℝ) / S ≤ v) (hv : 0 ≤ v) :
    ((z.toNat : ℕ) : ℝ) ≤ v * S := by
  rcases le_or_gt 0 z with hz | hz
  · have : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hz
    rw [this]
    exact (div_le_iff₀ S_pos).mp h
  · have : z.toNat = 0 := Int.toNat_eq_zero.mpr hz.le
    rw [this, Nat.cast_zero]
    exact mul_nonneg hv S_pos.le

private lemma fs_le_toNat {z : ℤ} {v : ℝ} (h : v ≤ (z : ℝ) / S) : v * S ≤ ((z.toNat : ℕ) : ℝ) := by
  have h1 : v * S ≤ (z : ℝ) := (le_div_iff₀ S_pos).mp h
  have h2 : (z : ℝ) ≤ ((z.toNat : ℕ) : ℝ) := by exact_mod_cast Int.self_le_toNat z
  linarith

private lemma fs_toNat_div_le {z : ℤ} {v : ℝ} (h : (z : ℝ) / S ≤ v) (hv : 0 ≤ v) :
    ((z.toNat : ℕ) : ℝ) / S ≤ v :=
  (div_le_iff₀ S_pos).mpr (fs_toNat_le h hv)

private lemma fs_le_toNat_div {z : ℤ} {v : ℝ} (h : v ≤ (z : ℝ) / S) : v ≤ ((z.toNat : ℕ) : ℝ) / S :=
  (le_div_iff₀ S_pos).mpr (fs_le_toNat h)

private lemma fs_ceil8192 (x : ℕ) : (x : ℝ) / 8192 ≤ (((x + 8191) / 8192 : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := x + 8191) (b := 8192) (by norm_num)
  have h' : x ≤ (x + 8191) / 8192 * 8192 := by omega
  have h'' : (x : ℝ) ≤ (((x + 8191) / 8192 : ℕ) : ℝ) * 8192 := by exact_mod_cast h'
  rw [div_le_iff₀ (by norm_num)]
  exact h''

/-! ## The table property and the step inequalities -/

/-- The table property checked by the kernel chunks. -/
def TabOK (t : JT) : Prop := ∀ k < KT, stepOK t k = true

theorem stepOK_of_tabOK {t : JT} {n k : ℕ} (h : tabOK t n k (eI (pt (gridN k))) = true) :
    ∀ j, k ≤ j → j < k + n → stepOK t j = true := by
  induction n generalizing k with
  | zero => intro j h1 h2; omega
  | succ n ih =>
    intro j h1 h2
    have h' : stepOK' t k (eI (pt (gridN k))) (eI (pt (gridN (Nat.succ k)))) = true ∧
        tabOK t n (Nat.succ k) (eI (pt (gridN (Nat.succ k)))) = true := by
      have := h
      simp only [tabOK, Bool.and_eq_true] at this
      exact this
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h'.1
    · exact ih h'.2 j hlt (by omega)

/-- Real form of one certified step (`k < K`): midpoint lower and trapezoid upper increments. -/
theorem step_real {t : JT} {k : ℕ} (hk : k < KT) (h : stepOK t k = true) :
    ((JT.get t (k + 1)).1 : ℝ) / S - ((JT.get t k).1 : ℝ) / S ≤
        eFun ((2 * (k : ℝ) + 1) / (2 * 4096)) / 4096 ∧
      (eFun ((k : ℝ) / 4096) + eFun (((k : ℝ) + 1) / 4096)) / (2 * 4096) ≤
        ((JT.get t (k + 1)).2 : ℝ) / S - ((JT.get t k).2 : ℝ) / S := by
  have hS := S_pos
  -- memberships of the three `e`-evaluations
  have hem := mem_eI (by rw [mid_real]; exact mid_mem hk) (Iv.mem_pt (midN k))
  rw [mid_real] at hem
  have he0 := mem_eI (by rw [grid_real]; exact grid_mem hk.le) (Iv.mem_pt (gridN k))
  rw [grid_real] at he0
  have he1 := mem_eI (by rw [grid_real]; exact grid_mem hk) (Iv.mem_pt (gridN (k + 1)))
  rw [grid_real] at he1
  have hc1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  rw [hc1] at he1
  -- the Boolean step
  have h' : (eI (pt (midN k))).ok = true ∧ (eI (pt (gridN k))).ok = true ∧
      (eI (pt (gridN (k + 1)))).ok = true ∧
      (JT.get t (k + 1)).1 ≤ (JT.get t k).1 + (eI (pt (midN k))).lo.toNat / 4096 ∧
      (JT.get t k).2 + ((eI (pt (gridN k))).hi.toNat + (eI (pt (gridN (k + 1)))).hi.toNat + 8191) / 8192
        ≤ (JT.get t (k + 1)).2 := by
    have := h
    simp only [stepOK, stepOK', Bool.and_eq_true, Nat.ble_eq] at this
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := this
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨hok_m, hok0, hok1, hlo, hhi⟩ := h'
  generalize eI (pt (midN k)) = em at hem hok_m hlo
  generalize eI (pt (gridN k)) = e0 at he0 hok0 hhi
  generalize eI (pt (gridN (k + 1))) = e1 at he1 hok1 hhi
  obtain ⟨hm1, _⟩ := hem hok_m
  obtain ⟨_, h02⟩ := he0 hok0
  obtain ⟨_, h12⟩ := he1 hok1
  constructor
  · -- lower increment
    have hle : ((em.lo.toNat : ℕ) : ℝ) ≤ eFun ((2 * (k : ℝ) + 1) / (2 * 4096)) * S :=
      fs_toNat_le hm1 (fs_eFun_nonneg _)
    have hdiv : (((em.lo.toNat / 4096 : ℕ) : ℕ) : ℝ) ≤ ((em.lo.toNat : ℕ) : ℝ) / 4096 :=
      Nat.cast_div_le
    have hlo' : ((JT.get t (k + 1)).1 : ℝ) ≤ ((JT.get t k).1 : ℝ) + ((em.lo.toNat / 4096 : ℕ) : ℝ) := by
      exact_mod_cast hlo
    rw [← sub_div, div_le_iff₀ hS]
    have : eFun ((2 * (k : ℝ) + 1) / (2 * 4096)) / 4096 * S =
        eFun ((2 * (k : ℝ) + 1) / (2 * 4096)) * S / 4096 := by ring
    rw [this]
    linarith
  · -- upper increment
    have h0' : eFun ((k : ℝ) / 4096) * S ≤ ((e0.hi.toNat : ℕ) : ℝ) := fs_le_toNat h02
    have h1' : eFun (((k : ℝ) + 1) / 4096) * S ≤ ((e1.hi.toNat : ℕ) : ℝ) := fs_le_toNat h12
    have hceil := fs_ceil8192 (e0.hi.toNat + e1.hi.toNat)
    have hhi' : ((JT.get t k).2 : ℝ) + (((e0.hi.toNat + e1.hi.toNat + 8191) / 8192 : ℕ) : ℝ) ≤
        ((JT.get t (k + 1)).2 : ℝ) := by exact_mod_cast hhi
    push_cast at hceil
    rw [← sub_div, le_div_iff₀ hS]
    have : (eFun ((k : ℝ) / 4096) + eFun (((k : ℝ) + 1) / 4096)) / (2 * 4096) * S =
        (eFun ((k : ℝ) / 4096) * S + eFun (((k : ℝ) + 1) / 4096) * S) / 8192 := by ring
    rw [this]
    have h3 : (eFun ((k : ℝ) / 4096) * S + eFun (((k : ℝ) + 1) / 4096) * S) / 8192 ≤
        (((e0.hi.toNat : ℕ) : ℝ) + ((e1.hi.toNat : ℕ) : ℝ)) / 8192 :=
      div_le_div_of_nonneg_right (by linarith) (by norm_num)
    linarith

/-- Correlated table differences from `TabOK`: `lo_k - lo_j ≤ J(t_k) - J(t_j) ≤ hi_k - hi_j`. -/
theorem table_diff {t : JT} (ht : TabOK t) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ KT) :
    ((JT.get t k).1 : ℝ) / S - ((JT.get t j).1 : ℝ) / S ≤ J ((k : ℝ) / 4096) - J ((j : ℝ) / 4096) ∧
      J ((k : ℝ) / 4096) - J ((j : ℝ) / 4096) ≤
        ((JT.get t k).2 : ℝ) / S - ((JT.get t j).2 : ℝ) / S := by
  have hK : ((KT : ℕ) : ℝ) / 4096 ≤ s0 := by rw [KT_cast]; exact KT_div_le_s0
  have key := J_table_diff (N := 4096) (by norm_num) hK
    (lo := fun i => ((JT.get t i).1 : ℝ) / S) (hi := fun i => ((JT.get t i).2 : ℝ) / S)
    (fun i hi => by
      have := (step_real hi (ht i hi)).1
      simpa using this)
    (fun i hi => by
      have := (step_real hi (ht i hi)).2
      simpa using this)
    j k hjk hk
  exact key

/-! ## Partial and top pieces -/

private lemma fs_evenDown_spec {a lo : ℕ} (h : a ≤ lo) :
    a ≤ evenDown a lo ∧ evenDown a lo ≤ lo ∧
      2 * Nat.div (Nat.add a (evenDown a lo)) 2 = a + evenDown a lo := by
  unfold evenDown
  change a ≤ a + 2 * ((lo - a) / 2) ∧ a + 2 * ((lo - a) / 2) ≤ lo ∧
    2 * ((a + (a + 2 * ((lo - a) / 2))) / 2) = a + (a + 2 * ((lo - a) / 2))
  omega

private lemma fs_two_S : ((36893488147419103232 : ℕ) : ℝ) = 2 * (S : ℝ) := by
  rw [S_eq]; norm_num

private lemma fs_cast_le {m n : ℕ} (h : m ≤ n) : (m : ℝ) / S ≤ (n : ℝ) / S :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) S_pos.le

private lemma fs_mid_real {a b m : ℕ} (h : 2 * m = a + b) :
    (m : ℝ) / S = ((a : ℝ) / S + (b : ℝ) / S) / 2 := by
  have h' : (2 : ℝ) * (m : ℝ) = (a : ℝ) + (b : ℝ) := by
    have := congrArg (fun n : ℕ => (n : ℝ)) h
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using this
  have hS := S_pos
  field_simp
  linarith

/-- The midpoint lower bound in scaled integers: `fdS(e_lo (b - a)) / S ≤ ∫_{a/S}^{b/S} e`. -/
private lemma fs_lower {a b m : ℕ} {em : Iv} {I : ℝ} (hab : a ≤ b) (hm : 2 * m = a + b)
    (hb : (b : ℝ) / S ≤ s0) (hI : ∫ u in (a : ℝ) / S..(b : ℝ) / S, eFun u ≤ I)
    (hem : em.mem (eFun ((m : ℝ) / S))) (hok : em.ok = true) :
    ((fdS (Int.mul em.lo (Int.ofNat (Nat.sub b a))) : Int) : ℝ) / S ≤ I := by
  have hS := S_pos
  have hScast : ∀ n : ℕ, (0 : ℝ) ≤ (n : ℝ) / S := fun n => by positivity
  apply fdS_div_le
  have ha_b := fs_cast_le hab
  have hHH := (integral_eFun_HH (hScast a) ha_b hb).1
  rw [← fs_mid_real hm] at hHH
  have hba0 : (0 : ℝ) ≤ (b : ℝ) / S - (a : ℝ) / S := by linarith
  have h1 : (em.lo : ℝ) / S * ((b : ℝ) / S - (a : ℝ) / S) ≤
      eFun ((m : ℝ) / S) * ((b : ℝ) / S - (a : ℝ) / S) :=
    mul_le_mul_of_nonneg_right (hem hok).1 hba0
  have hsub : ((Nat.sub b a : ℕ) : ℝ) = (b : ℝ) - a := Nat.cast_sub hab
  have h2 : ((Int.mul em.lo (Int.ofNat (Nat.sub b a)) : Int) : ℝ) / S / S =
      (em.lo : ℝ) / S * ((b : ℝ) / S - (a : ℝ) / S) := by
    simp only [Int.mul_def, Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast]
    rw [hsub]
    field_simp
  rw [h2]
  linarith

/-- The trapezoid upper bound in scaled integers: `∫_{a/S}^{h/S} e ≤ cdN((ea + eh)(h - a), 2S) / S`. -/
private lemma fs_upper {a h : ℕ} {ea eh : Iv} {I : ℝ} (hah : a ≤ h) (hh : (h : ℝ) / S ≤ s0)
    (hI : I ≤ ∫ u in (a : ℝ) / S..(h : ℝ) / S, eFun u)
    (hea : ea.mem (eFun ((a : ℝ) / S))) (heh : eh.mem (eFun ((h : ℝ) / S)))
    (hoka : ea.ok = true) (hokh : eh.ok = true) :
    I ≤ ((cdN (Int.mul (Int.add ea.hi eh.hi) (Int.ofNat (Nat.sub h a))) 36893488147419103232 :
      Int) : ℝ) / S := by
  have hS := S_pos
  have hScast : ∀ n : ℕ, (0 : ℝ) ≤ (n : ℝ) / S := fun n => by positivity
  apply le_trans _ (div_le_div_of_nonneg_right (div_le_cdN _ (by norm_num)) hS.le)
  have ha_h := fs_cast_le hah
  have hHH := (integral_eFun_HH (hScast a) ha_h hh).2
  have hha0 : (0 : ℝ) ≤ (h : ℝ) / S - (a : ℝ) / S := by linarith
  have h1 : (eFun ((a : ℝ) / S) + eFun ((h : ℝ) / S)) / 2 * ((h : ℝ) / S - (a : ℝ) / S) ≤
      ((ea.hi : ℝ) / S + (eh.hi : ℝ) / S) / 2 * ((h : ℝ) / S - (a : ℝ) / S) := by
    have := (hea hoka).2
    have := (heh hokh).2
    exact mul_le_mul_of_nonneg_right (by linarith) hha0
  have hsub : ((Nat.sub h a : ℕ) : ℝ) = (h : ℝ) - a := Nat.cast_sub hah
  have h2 : ((Int.mul (Int.add ea.hi eh.hi) (Int.ofNat (Nat.sub h a)) : Int) : ℝ) /
      ((36893488147419103232 : ℕ) : ℝ) / S =
      ((ea.hi : ℝ) / S + (eh.hi : ℝ) / S) / 2 * ((h : ℝ) / S - (a : ℝ) / S) := by
    simp only [Int.mul_def, Int.add_def, Int.cast_mul, Int.cast_add, Int.ofNat_eq_natCast,
      Int.cast_natCast]
    rw [hsub, fs_two_S]
    field_simp
  rw [h2]
  linarith

/-- Midpoint/trapezoid enclosure of a piece `∫_{a/S}^{s} e`, `s ∈ [lo/S, hi/S]`, `hi/S ≤ s₀`. -/
theorem mem_pieceI {a lo hi : ℕ} {s : ℝ} (hs1 : (lo : ℝ) / S ≤ s) (hs2 : s ≤ (hi : ℝ) / S)
    (hhi : (hi : ℝ) / S ≤ s0) : (pieceI a lo hi).mem (∫ u in (a : ℝ) / S..s, eFun u) := by
  have hS := S_pos
  have hScast : ∀ n : ℕ, (0 : ℝ) ≤ (n : ℝ) / S := fun n => by positivity
  unfold pieceI
  dsimp only
  intro hok
  dsimp only at hok ⊢
  simp only [Bool.and_eq_true, Nat.ble_eq] at hok
  obtain ⟨⟨⟨⟨hokm, hoka⟩, hokh⟩, hal⟩, hlh⟩ := hok
  obtain ⟨hab, hbl, hm2⟩ := fs_evenDown_spec hal
  generalize evenDown a lo = b at hab hbl hm2 hokm ⊢
  generalize Nat.div (Nat.add a b) 2 = m at hm2 hokm ⊢
  have hlo_hi := fs_cast_le hlh
  have ha_lo := fs_cast_le hal
  have hb_lo := fs_cast_le hbl
  have ha_b := fs_cast_le hab
  have hs0 : s ≤ s0 := hs2.trans hhi
  have hm_mem : (m : ℝ) / S ∈ Icc 0 s0 := by
    refine ⟨hScast m, ?_⟩
    rw [fs_mid_real hm2]
    linarith
  have hemM := mem_eI hm_mem (Iv.mem_pt m)
  have heaM := mem_eI ⟨hScast a, by linarith⟩ (Iv.mem_pt a)
  have hehM := mem_eI ⟨hScast hi, hhi⟩ (Iv.mem_pt hi)
  generalize eI (pt m) = em at hemM hokm ⊢
  generalize eI (pt a) = ea at heaM hoka ⊢
  generalize eI (pt hi) = eh at hehM hokh ⊢
  constructor
  · exact fs_lower hab hm2 (hb_lo.trans (hs1.trans hs0))
      (integral_eFun_mono_right (hScast a) ha_b (hb_lo.trans hs1) hs0) hemM hokm
  · exact fs_upper (hal.trans hlh) hhi
      (integral_eFun_mono_right (hScast a) (ha_lo.trans hs1) hs2 hhi) heaM hehM hoka hokh

/-- `e(s₀) = 2√2 = √8`. -/
private lemma fs_sqrt8 : Real.sqrt 8 = eFun s0 := by
  rw [eFun_s0, show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]

private lemma fs_s0I_ok : s0I.ok = true := rfl

/-- Enclosure of the top piece `∫_{t_K}^{s₀} e` (midpoint below, trapezoid with `e(s₀) = √8` above). -/
theorem mem_topI : topI.mem (∫ u in (3444 : ℝ) / 4096..s0, eFun u) := by
  have hS := S_pos
  have hKs0 := KT_div_le_s0
  have hScast : ∀ n : ℕ, (0 : ℝ) ≤ (n : ℝ) / S := fun n => by positivity
  have htK_real : ((Nat.mul KT GS : ℕ) : ℝ) / S = 3444 / 4096 := by
    have h := grid_real KT
    rw [KT_cast] at h
    exact h
  have hs0M := mem_s0I
  have he8M := Iv.mem_sqrt (Iv.mem_pt 147573952589676412928)
  have h8 : ((147573952589676412928 : ℕ) : ℝ) / S = 8 := by rw [S_eq]; norm_num
  rw [h8, fs_sqrt8] at he8M
  unfold topI
  dsimp only
  generalize s0I = s0v at hs0M ⊢
  generalize Iv.sqrt (pt 147573952589676412928) = e8 at he8M ⊢
  generalize Nat.mul KT GS = tK at htK_real ⊢
  intro hok
  dsimp only at hok ⊢
  simp only [Bool.and_eq_true, Nat.ble_eq] at hok
  obtain ⟨⟨⟨⟨hok0, hokm⟩, hokK⟩, hok8⟩, htK⟩ := hok
  obtain ⟨hs0l, hs0h⟩ := hs0M hok0
  have hs0l' : ((s0v.lo.toNat : ℕ) : ℝ) / S ≤ s0 := fs_toNat_div_le hs0l fs_s0_nonneg
  have hs0h' : s0 ≤ ((s0v.hi.toNat : ℕ) : ℝ) / S := fs_le_toNat_div hs0h
  generalize s0v.lo.toNat = s0l at hs0l' htK hokm ⊢
  generalize s0v.hi.toNat = s0h at hs0h' ⊢
  obtain ⟨hab, hbl, hm2⟩ := fs_evenDown_spec htK
  generalize evenDown tK s0l = b at hab hbl hm2 hokm ⊢
  generalize Nat.div (Nat.add tK b) 2 = m at hm2 hokm ⊢
  have htb := fs_cast_le hab
  have hbs := fs_cast_le hbl
  have hm_mem : (m : ℝ) / S ∈ Icc 0 s0 := by
    refine ⟨hScast m, ?_⟩
    rw [fs_mid_real hm2]
    linarith
  have hemM := mem_eI hm_mem (Iv.mem_pt m)
  have heKM := mem_eI (s := (tK : ℝ) / S) ⟨hScast tK, by rw [htK_real]; exact hKs0⟩ (Iv.mem_pt tK)
  generalize eI (pt m) = em at hemM hokm ⊢
  generalize eI (pt tK) = eK at heKM hokK ⊢
  have htK_s0h : tK ≤ s0h := by
    have h1 : (tK : ℝ) / S ≤ (s0h : ℝ) / S := by rw [htK_real]; linarith
    exact Nat.cast_le.mp ((div_le_div_iff_of_pos_right hS).mp h1)
  constructor
  · -- lower: midpoint on `[t_K, b] ⊆ [t_K, s₀]`
    have hmono := integral_eFun_mono_right (hScast tK) htb (hbs.trans hs0l') le_rfl
    rw [htK_real] at hmono
    have h := fs_lower hab hm2 (hbs.trans hs0l') (I := ∫ u in (3444 : ℝ) / 4096..s0, eFun u)
      (by rw [htK_real]; exact hmono) hemM hokm
    exact h
  · -- upper: trapezoid on `[t_K, s0h/S] ⊇ [t_K, s₀]`, with `e(s0h/S)` replaced by `e(s₀) ≤ e8`
    -- direct trapezoid on `[t_K, s₀]` and widening of the length to `s0h/S - t_K`
    apply le_trans _ (div_le_div_of_nonneg_right (div_le_cdN _ (by norm_num)) hS.le)
    have hHH := (integral_eFun_HH (a := 3444 / 4096) (b := s0) (by norm_num) hKs0 le_rfl).2
    have hst0 : (0 : ℝ) ≤ s0 - 3444 / 4096 := by linarith
    have hlen : s0 - 3444 / 4096 ≤ (s0h : ℝ) / S - (tK : ℝ) / S := by rw [htK_real]; linarith
    have heK2 := (heKM hokK).2
    have he82 := (he8M hok8).2
    rw [htK_real] at heK2
    have h1 : (eFun (3444 / 4096) + eFun s0) / 2 * (s0 - 3444 / 4096) ≤
        ((eK.hi : ℝ) / S + (e8.hi : ℝ) / S) / 2 * ((s0h : ℝ) / S - (tK : ℝ) / S) := by
      apply mul_le_mul (by linarith) hlen hst0
      have := fs_eFun_nonneg (3444 / 4096)
      have := fs_eFun_nonneg s0
      linarith
    have hsub : ((Nat.sub s0h tK : ℕ) : ℝ) = (s0h : ℝ) - tK := Nat.cast_sub htK_s0h
    have h2 : ((Int.mul (Int.add eK.hi e8.hi) (Int.ofNat (Nat.sub s0h tK)) : Int) : ℝ) /
        ((36893488147419103232 : ℕ) : ℝ) / S =
        ((eK.hi : ℝ) / S + (e8.hi : ℝ) / S) / 2 * ((s0h : ℝ) / S - (tK : ℝ) / S) := by
      simp only [Int.mul_def, Int.add_def, Int.cast_mul, Int.cast_add, Int.ofNat_eq_natCast,
        Int.cast_natCast]
      rw [hsub, fs_two_S]
      field_simp
    rw [h2]
    linarith

/-! ## `F(1)` and `F(x)` -/

private lemma fs_mem_diff {t : JT} (ht : TabOK t) {k : ℕ} (hk : k ≤ KT) :
    (⟨Int.subNatNat (JT.get t KT).1 (JT.get t k).1, Int.subNatNat (JT.get t KT).2 (JT.get t k).2,
      true⟩ : Iv).mem (J (3444 / 4096) - J ((k : ℝ) / 4096)) := by
  intro _
  obtain ⟨h1, h2⟩ := table_diff ht hk le_rfl
  rw [KT_cast] at h1 h2
  simp only [Int.subNatNat_eq_coe, Int.cast_sub, Int.cast_natCast, sub_div]
  exact ⟨h1, h2⟩

/-- `F(1) = J(s₀) ∈ FsupI t` for a valid table. -/
theorem mem_FsupI {t : JT} (ht : TabOK t) : (FsupI t).mem Fsup := by
  have hd := fs_mem_diff ht (Nat.zero_le KT)
  have h := Iv.mem_add hd mem_topI
  have hval : J (3444 / 4096) - J (((0 : ℕ) : ℝ) / 4096) + ∫ u in (3444 : ℝ) / 4096..s0, eFun u =
      Fsup := by
    rw [Nat.cast_zero, zero_div, fs_J_zero, sub_zero, ← J_sub_J (by norm_num) KT_div_le_s0 le_rfl]
    unfold Fsup
    ring
  rw [hval] at h
  exact h

/-- `F(x) ∈ FI t X` for every `x ∈ X ∩ [0, 1)`, for a valid table. -/
theorem mem_FI {t : JT} (ht : TabOK t) {X : Iv} {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (h : X.mem x) :
    (FI t X).mem (F x) := by
  have hS := S_pos
  unfold FI
  cases hX : ile X.hi 0
  · simp only [cond_false]
    have hsI := mem_sOfI h
    have hs0M := mem_s0I
    generalize sOfI X = sI at hsI ⊢
    intro hok
    have hok' : (sub (add ⟨Int.subNatNat (JT.get t KT).1 (JT.get t (sI.lo.toNat / GS)).1,
        Int.subNatNat (JT.get t KT).2 (JT.get t (sI.lo.toNat / GS)).2, true⟩ topI)
        (pieceI (Nat.mul (sI.lo.toNat / GS) GS) sI.lo.toNat sI.hi.toNat)).ok = true ∧
        X.ok = true ∧ sI.ok = true ∧ sI.hi.toNat ≤ s0I.lo.toNat ∧ sI.lo.toNat / GS ≤ KT := by
      have := hok
      simp only [Bool.and_eq_true, Nat.ble_eq] at this
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := this
      exact ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨hrok, _, hsIok, hshi, hkK⟩ := hok'
    have hs0l : ((s0I.lo.toNat : ℕ) : ℝ) / S ≤ s0 :=
      fs_toNat_div_le (hs0M fs_s0I_ok).1 fs_s0_nonneg
    generalize s0I.lo.toNat = s0l at hshi hs0l
    obtain ⟨hsl, hsh⟩ := hsI hsIok
    have hs_nonneg := fs_sOf_nonneg x
    have hs1 : ((sI.lo.toNat : ℕ) : ℝ) / S ≤ sOf x := fs_toNat_div_le hsl hs_nonneg
    have hs2 : sOf x ≤ ((sI.hi.toNat : ℕ) : ℝ) / S := fs_le_toNat_div hsh
    have hhi : ((sI.hi.toNat : ℕ) : ℝ) / S ≤ s0 := (fs_cast_le hshi).trans hs0l
    have hkS : ((sI.lo.toNat / GS : ℕ) : ℝ) / 4096 ≤ sOf x := by
      have h1 : Nat.mul (sI.lo.toNat / GS) GS ≤ sI.lo.toNat := by
        change sI.lo.toNat / GS * GS ≤ sI.lo.toNat
        exact Nat.div_mul_le_self _ GS
      have h2 := fs_cast_le h1
      rw [kGS_real] at h2
      linarith
    have hP := mem_pieceI (a := Nat.mul (sI.lo.toNat / GS) GS) hs1 hs2 hhi
    rw [kGS_real] at hP
    have hD := fs_mem_diff ht hkK
    have hr := Iv.mem_sub (Iv.mem_add hD mem_topI) hP
    have hs0 : sOf x ≤ s0 := fs_sOf_le_s0 hx.1
    have e1 := J_sub_J (by norm_num) KT_div_le_s0 le_rfl
    have e2 := J_sub_J (by positivity) hkS hs0
    have e3 := F_eq_Fsup_sub_J hx
    have hval : J (3444 / 4096) - J (((sI.lo.toNat / GS : ℕ) : ℝ) / 4096) +
        (∫ u in (3444 : ℝ) / 4096..s0, eFun u) -
        (∫ u in ((sI.lo.toNat / GS : ℕ) : ℝ) / 4096..sOf x, eFun u) = F x := by
      unfold Fsup at e3
      linarith
    rw [hval] at hr
    exact hr hrok
  · simp only [cond_true]
    intro hok
    have hhi : (X.hi : ℝ) ≤ 0 := by exact_mod_cast (ile_iff X.hi 0).mp hX
    have hx0 : x = 0 := by
      have h1 := (h hok).2
      have h2 : (X.hi : ℝ) / S ≤ 0 := div_nonpos_of_nonpos_of_nonneg hhi hS.le
      linarith [hx.1]
    rw [hx0, F_zero]
    simp

end QStab.Cont.Cert

end

-- Source module: QStab.Stage2.Cont.CertLemmas
section

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# Section 10.7: Analytic and algebraic helper lemmas for the continuation certificate

Provides the auxiliary monotone functions, exact algebraic rearrangements, and 1-D / 2-D
Mean Value Theorem enclosure lemmas used by the continuation certificate checker (`C-B5`,
`scratch/b10/ultra_test.py`):

1. **Monotone auxiliary functions `uAux` and `vAux` on `[0, 1)`**:
   * `uAux y = y F'(y) - F(y)` with `uAux 0 = 0`, `uAux' y = y F''(y)`, `uAux_monoOn`, `uAux_nonneg`.
   * `vAux y = φ(y) + y φ'(y) - 2 F(y) F'(y)` with `vAux 0 = 0`, `vAux' y = (φ''(y) / F'(y)) uAux(y)`,
     `vAux_monoOn`, `vAux_nonneg`.
2. **Exact algebraic identities** cancelling correlated terms in interval arithmetic:
   * `Gamma1_eq_vAux`, `Gamma2_eq_uAux`, `pstar_eq_vAux_div_dM`, `dpstar_eq_uAux`
   * `Qw_eq_completed_sq`, `P0_eq_cancel_F_sq`, `XiMinus_eq_completed_sq`, `XiPlus_eq_completed_sq`,
     `XiMinus1_eq_factored`, `XiPlus1_eq_factored`
   * `Gamma2_lower_bound_on_Icc` (`Gxx` leaf check).
3. **1-D and 2-D MVT enclosure lemmas** (`bound_any` midpoint, left-endpoint, and right-endpoint
   enclosures).
-/

namespace QStab.Cont

open Set Real

/-! ## Basic derivative and monotonicity helpers -/

private lemma monotoneOn_of_hasDerivAt_nonneg' {D : Set ℝ} (hD : Convex ℝ D) {f f' : ℝ → ℝ}
    (hd : ∀ x ∈ D, HasDerivAt f (f' x) x) (h0 : ∀ x ∈ D, 0 ≤ f' x) : MonotoneOn f D :=
  monotoneOn_of_hasDerivWithinAt_nonneg hD
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => h0 x (interior_subset hx))

private lemma abs_lt_one_of_mem_Ico' {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : |x| < 1 :=
  abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩

/-- `F'(x)^2 = φ'(x)` on `(-1, 1)`. -/
theorem dF_sq {x : ℝ} (hx : |x| < 1) : dF x ^ 2 = dphi x :=
  Real.sq_sqrt (dphi_pos hx).le

/-- `2 F''(x) = φ''(x) / F'(x)` on `(-1, 1)`. -/
theorem two_mul_ddF_eq {x : ℝ} (hx : |x| < 1) : 2 * ddF x = ddphi x / dF x := by
  unfold ddF
  have hdF : dF x ≠ 0 := (dF_pos hx).ne'
  field_simp

/-- `F''(x) ≥ 0` on `[0, 1)`. -/
theorem ddF_nonneg {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : 0 ≤ ddF x := by
  unfold ddF
  exact div_nonneg (ddphi_nonneg hx) (mul_nonneg zero_le_two (dF_pos (abs_lt_one_of_mem_Ico' hx)).le)

/-- `F` is nondecreasing on `[0, 1)`. -/
theorem F_monoOn : MonotoneOn F (Ico 0 1) :=
  (F_strictMonoOn.mono (fun _ hx => ⟨by linarith [hx.1], hx.2⟩)).monotoneOn

/-- `M'(ρ) = 2 F(ρ) F'(ρ) > 0` for `ρ ∈ (0, 1)`. -/
theorem dM_pos_of_mem_Ioo {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) : 0 < dM ρ := by
  unfold dM
  have hF := F_pos hρ
  have hdF := dF_pos (abs_lt.mpr ⟨by linarith [hρ.1], hρ.2⟩)
  positivity

/-! ## 1. The two monotone auxiliary functions `uAux` and `vAux` on `[0, 1)` -/

/-- The auxiliary function `u(y) = y F'(y) - F(y)` (`ultra_test.py` l. 90, 170). -/
noncomputable def uAux (y : ℝ) : ℝ := y * dF y - F y

/-- `uAux 0 = 0`. -/
theorem uAux_zero : uAux 0 = 0 := by
  unfold uAux
  rw [zero_mul, F_zero, sub_zero]

/-- `uAux'(y) = y F''(y)` for `|y| < 1`. -/
theorem hasDerivAt_uAux {y : ℝ} (hy : |y| < 1) : HasDerivAt uAux (y * ddF y) y := by
  unfold uAux
  have hd : (1 * dF y + y * ddF y) - dF y = y * ddF y := by ring
  rw [← hd]
  exact ((hasDerivAt_id y).mul (hasDerivAt_dF hy)).sub (hasDerivAt_F hy)

/-- `uAux` is nondecreasing on `[0, 1)` since `uAux'(y) = y F''(y) ≥ 0`. -/
theorem uAux_monoOn : MonotoneOn uAux (Ico 0 1) :=
  monotoneOn_of_hasDerivAt_nonneg' (convex_Ico 0 1)
    (fun _ hy => hasDerivAt_uAux (abs_lt_one_of_mem_Ico' hy))
    (fun _ hy => mul_nonneg hy.1 (ddF_nonneg hy))

/-- `uAux(y) ≥ 0` for `y ∈ [0, 1)`. -/
theorem uAux_nonneg {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) : 0 ≤ uAux y := by
  rw [← uAux_zero]
  exact uAux_monoOn ⟨le_rfl, zero_lt_one⟩ hy hy.1

/-- The auxiliary function `v(y) = φ(y) + y φ'(y) - 2 F(y) F'(y)` (`ultra_test.py` l. 22–26). -/
noncomputable def vAux (y : ℝ) : ℝ := phi y + y * dphi y - 2 * F y * dF y

/-- `vAux 0 = 0`. -/
theorem vAux_zero : vAux 0 = 0 := by
  unfold vAux
  rw [phi_zero, F_zero]
  ring

/-- `vAux'(y) = (φ''(y) / F'(y)) uAux(y)` for `|y| < 1`, since `2 φ'(y) - 2 F'(y)^2 = 0` and
`2 F''(y) = φ''(y) / F'(y)`. -/
theorem hasDerivAt_vAux {y : ℝ} (hy : |y| < 1) :
    HasDerivAt vAux (ddphi y / dF y * uAux y) y := by
  unfold vAux
  have hdF : dF y ≠ 0 := (dF_pos hy).ne'
  have hsq : dF y ^ 2 = dphi y := dF_sq hy
  have hd : dphi y + (1 * dphi y + y * ddphi y) -
      (2 * dF y * dF y + 2 * F y * ddF y) = ddphi y / dF y * uAux y := by
    unfold ddF uAux
    field_simp
    linear_combination -2 * dF y * hsq
  rw [← hd]
  exact ((hasDerivAt_phi hy).add ((hasDerivAt_id y).mul (hasDerivAt_dphi hy))).sub
    (((hasDerivAt_F hy).const_mul 2).mul (hasDerivAt_dF hy))

/-- `vAux` is nondecreasing on `[0, 1)` since `vAux'(y) = (φ''(y) / F'(y)) uAux(y) ≥ 0`. -/
theorem vAux_monoOn : MonotoneOn vAux (Ico 0 1) :=
  monotoneOn_of_hasDerivAt_nonneg' (convex_Ico 0 1)
    (fun _ hy => hasDerivAt_vAux (abs_lt_one_of_mem_Ico' hy))
    (fun _ hy => mul_nonneg
      (div_nonneg (ddphi_nonneg hy) (dF_pos (abs_lt_one_of_mem_Ico' hy)).le)
      (uAux_nonneg hy))

/-- `vAux(y) ≥ 0` for `y ∈ [0, 1)`. -/
theorem vAux_nonneg {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) : 0 ≤ vAux y := by
  rw [← vAux_zero]
  exact vAux_monoOn ⟨le_rfl, zero_lt_one⟩ hy hy.1

/-! ## 2. Exact algebraic identities (`ultra_test.py` l. 88–139, 165–172) -/

/-- `Γ'(ρ, y) = vAux(y) - 2 p_*(ρ) F(y) F'(y)` (`ultra_test.py` l. 125–127). -/
theorem Gamma1_eq_vAux (ρ y : ℝ) :
    Gamma1 ρ y = vAux y - 2 * pstar ρ * F y * dF y := by
  unfold Gamma1 vAux Theta1
  ring

/-- `Γ''(ρ, y) = (φ''(y) / F'(y)) (uAux(y) - p_*(ρ) F(y)) - 2 p_*(ρ) φ'(y)` for `|y| < 1`
(`ultra_test.py` l. 96, 170–171). -/
theorem Gamma2_eq_uAux (ρ : ℝ) {y : ℝ} (hy : |y| < 1) :
    Gamma2 ρ y = (ddphi y / dF y) * (uAux y - pstar ρ * F y) - 2 * pstar ρ * dphi y := by
  unfold Gamma2 Theta2 ddF uAux
  have hdF : dF y ≠ 0 := (dF_pos hy).ne'
  field_simp
  ring

/-- `p_*(ρ) = vAux(ρ) / M'(ρ)` when `M'(ρ) ≠ 0` (`ultra_test.py` l. 95). -/
theorem pstar_eq_vAux_div_dM' {ρ : ℝ} (hdM : dM ρ ≠ 0) :
    pstar ρ = vAux ρ / dM ρ := by
  have h2 : 2 * F ρ * dF ρ = dM ρ := rfl
  unfold pstar vAux
  rw [h2]
  field_simp

/-- `p_*(ρ) = vAux(ρ) / M'(ρ)` for `ρ ∈ (0, 1)` (`ultra_test.py` l. 95). -/
theorem pstar_eq_vAux_div_dM {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    pstar ρ = vAux ρ / dM ρ :=
  pstar_eq_vAux_div_dM' (dM_pos_of_mem_Ioo hρ).ne'

/-- `p_*'(ρ) = Γ''(ρ, ρ) / M'(ρ)`. -/
theorem dpstar_eq_Gamma2_div_dM (ρ : ℝ) :
    dpstar ρ = Gamma2 ρ ρ / dM ρ := by
  unfold dpstar Gamma2 Theta2
  ring

/-- `p_*'(ρ) = ((φ''(ρ) / F'(ρ)) (uAux(ρ) - p_*(ρ) F(ρ)) - 2 p_*(ρ) φ'(ρ)) / M'(ρ)` for `|ρ| < 1`
(`ultra_test.py` l. 96). -/
theorem dpstar_eq_uAux {ρ : ℝ} (hρ : |ρ| < 1) :
    dpstar ρ = ((ddphi ρ / dF ρ) * (uAux ρ - pstar ρ * F ρ) - 2 * pstar ρ * dphi ρ) / dM ρ := by
  rw [dpstar_eq_Gamma2_div_dM, Gamma2_eq_uAux ρ hρ]

/-- Completed-square form of `Q_w`:
`Q_w(ρ, x) = 5/4 - (1/5) (Θ(ρ, x) - 5/2)^2 - w R(ρ, x)^2 + Z(ρ, x)` (`ultra_test.py` l. 114). -/
theorem Qw_eq_completed_sq (w ρ x : ℝ) :
    Qw w ρ x = 5 / 4 - (1 / 5) * (Theta ρ x - 5 / 2) ^ 2 - w * (R ρ x) ^ 2 + Z ρ x := by
  unfold Qw C0
  push_cast
  ring

/-- Exact cancellation of `F(x)^2` in `P_0(ρ, x)`:
`P_0(ρ, x) = (α(ρ) x)(2 F(x) - α(ρ) x) - M(ρ) + Z(ρ, x)` (`ultra_test.py` l. 116–117). -/
theorem P0_eq_cancel_F_sq' (ρ x : ℝ) :
    P0 ρ x = (alpha ρ * x) * (2 * F x - alpha ρ * x) - M ρ + Z ρ x := by
  unfold P0 Theta R
  ring

/-- Exact cancellation of `F(x)^2` in `P_0(ρ, x) - Φ(M(ρ)) / π_0` (`ultra_test.py` l. 116–117). -/
theorem P0_eq_cancel_F_sq (ρ x : ℝ) :
    P0 ρ x - PhiM ρ / (pi0 : ℝ) =
      (alpha ρ * x) * (2 * F x - alpha ρ * x) - M ρ + Z ρ x - PhiM ρ / (pi0 : ℝ) := by
  rw [P0_eq_cancel_F_sq']

/-- Completed-square form of `Ξ_+` (`Xm` in `ultra_test.py` l. 119):
`Ξ_+(ρ, x) = (11/25)(F(x) - 25/22)^2 - 25/44 - (11/25) M(ρ) + α(ρ) x`. -/
theorem XiMinus_eq_completed_sq (ρ x : ℝ) :
    XiMinus ρ x = (11 / 25) * (F x - 25 / 22) ^ 2 - 25 / 44 - (11 / 25) * M ρ + alpha ρ * x := by
  unfold XiMinus Theta R k0
  push_cast
  ring

/-- Completed-square form of `Ξ_-` (`Xp` in `ultra_test.py` l. 121):
`Ξ_-(ρ, x) = (11/25)(F(x) + 25/22)^2 - 25/44 - (11/25) M(ρ) - α(ρ) x`. -/
theorem XiPlus_eq_completed_sq (ρ x : ℝ) :
    XiPlus ρ x = (11 / 25) * (F x + 25 / 22) ^ 2 - 25 / 44 - (11 / 25) * M ρ - alpha ρ * x := by
  unfold XiPlus Theta R k0
  push_cast
  ring

/-- Factored form of `(Ξ_+)'` (`Xmx` in `ultra_test.py` l. 136):
`XiMinus1 ρ x = ((22/25) F(x) - 1) F'(x) + α(ρ)`. -/
theorem XiMinus1_eq_factored (ρ x : ℝ) :
    XiMinus1 ρ x = ((22 / 25) * F x - 1) * dF x + alpha ρ := by
  unfold XiMinus1 Theta1 R1 k0
  push_cast
  ring

/-- Factored form of `(Ξ_-)'` (`Xpx` in `ultra_test.py` l. 138):
`XiPlus1 ρ x = ((22/25) F(x) + 1) F'(x) - α(ρ)`. -/
theorem XiPlus1_eq_factored (ρ x : ℝ) :
    XiPlus1 ρ x = ((22 / 25) * F x + 1) * dF x - alpha ρ := by
  unfold XiPlus1 Theta1 R1 k0
  push_cast
  ring

/-- Monotone leaf lower bound for `Γ''(ρ, y)` on `y ∈ [l, h] ⊆ [0, 1)` (`Gxx` in `ultra_test.py`
l. 165–172): if `0 ≤ p_*(ρ) ≤ ps_hi` and `0 ≤ u_lo ≤ uAux(l) - ps_hi * F(h)`, then
`(φ''(l) / F'(h)) * u_lo - 2 * ps_hi * φ'(h) ≤ Γ''(ρ, y)`. -/
theorem Gamma2_lower_bound_on_Icc {ρ l h y ps_hi u_lo : ℝ}
    (hl : 0 ≤ l) (hh : h < 1) (hy : y ∈ Icc l h)
    (hps0 : 0 ≤ pstar ρ) (hps : pstar ρ ≤ ps_hi)
    (hu0 : 0 ≤ u_lo) (hu : u_lo ≤ uAux l - ps_hi * F h) :
    (ddphi l / dF h) * u_lo - 2 * ps_hi * dphi h ≤ Gamma2 ρ y := by
  have hl_mem : l ∈ Ico (0 : ℝ) 1 := ⟨hl, by linarith [hy.1, hy.2]⟩
  have hh_mem : h ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hy.1, hy.2], hh⟩
  have hy_mem : y ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hy_abs : |y| < 1 := abs_lt_one_of_mem_Ico' hy_mem
  have hh_abs : |h| < 1 := abs_lt_one_of_mem_Ico' hh_mem
  have hu_le : uAux l ≤ uAux y := uAux_monoOn hl_mem hy_mem hy.1
  have hF_le : F y ≤ F h := F_monoOn hy_mem hh_mem hy.2
  have hF_nn : 0 ≤ F y := F_nonneg hy_mem
  have hpsF : pstar ρ * F y ≤ ps_hi * F h :=
    mul_le_mul hps hF_le hF_nn (hps0.trans hps)
  have hu_diff : u_lo ≤ uAux y - pstar ρ * F y := by linarith
  have hddphi_le : ddphi l ≤ ddphi y := ddphi_monoOn hl_mem hy_mem hy.1
  have hddphi_nn : 0 ≤ ddphi l := ddphi_nonneg hl_mem
  have hdF_le : dF y ≤ dF h := dF_monoOn hy_mem hh_mem hy.2
  have hdF_pos : 0 < dF y := dF_pos hy_abs
  have hdiv_le : ddphi l / dF h ≤ ddphi y / dF y :=
    div_le_div₀ (hddphi_nn.trans hddphi_le) hddphi_le hdF_pos hdF_le
  have hdiv_nn : 0 ≤ ddphi l / dF h := div_nonneg hddphi_nn (dF_pos hh_abs).le
  have hmul_le : (ddphi l / dF h) * u_lo ≤ (ddphi y / dF y) * (uAux y - pstar ρ * F y) :=
    mul_le_mul hdiv_le hu_diff hu0 (hdiv_nn.trans hdiv_le)
  have hdphi_le : dphi y ≤ dphi h := dphi_monoOn hy_mem hh_mem hy.2
  have hdphi_nn : 0 ≤ dphi y := (dphi_pos hy_abs).le
  have hps_dphi : pstar ρ * dphi y ≤ ps_hi * dphi h :=
    mul_le_mul hps hdphi_le hdphi_nn (hps0.trans hps)
  rw [Gamma2_eq_uAux ρ hy_abs]
  linarith

/-! ## 3. 1-D and 2-D Mean Value Theorem enclosures (`bound_any` in `ultra_test.py` l. 141–162) -/

/-- Linear MVT bound on `[a, b]`: if `g' ∈ [d_lo, d_hi]` on `[a, b]` with `a ≤ b`, then
`d_lo * (b - a) ≤ g b - g a ≤ d_hi * (b - a)`. -/
theorem mvt_sub_bounds {g g' : ℝ → ℝ} {a b d_lo d_hi : ℝ} (hab : a ≤ b)
    (hd : ∀ z ∈ Icc a b, HasDerivAt g (g' z) z)
    (hlo : ∀ z ∈ Icc a b, d_lo ≤ g' z) (hhi : ∀ z ∈ Icc a b, g' z ≤ d_hi) :
    d_lo * (b - a) ≤ g b - g a ∧ g b - g a ≤ d_hi * (b - a) := by
  have hm_lo : MonotoneOn (fun z => g z - d_lo * z) (Icc a b) := by
    refine monotoneOn_of_hasDerivAt_nonneg' (f' := fun z => g' z - d_lo * 1)
      (convex_Icc a b) (fun z hz => ?_) (fun z hz => ?_)
    · exact (hd z hz).sub ((hasDerivAt_id z).const_mul d_lo)
    · have := hlo z hz; linarith
  have hm_hi : MonotoneOn (fun z => d_hi * z - g z) (Icc a b) := by
    refine monotoneOn_of_hasDerivAt_nonneg' (f' := fun z => d_hi * 1 - g' z)
      (convex_Icc a b) (fun z hz => ?_) (fun z hz => ?_)
    · exact ((hasDerivAt_id z).const_mul d_hi).sub (hd z hz)
    · have := hhi z hz; linarith
  have h1 := hm_lo ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have h2 := hm_hi ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  dsimp only at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- General 1-D MVT enclosure on `[l, h]` around any basepoint `c ∈ [l, h]`:
if `g' ∈ [d_lo, d_hi]` on `[l, h]`, then for all `x ∈ [l, h]`,
`g c + min (d_lo * (x - c)) (d_hi * (x - c)) ≤ g x ≤ g c + max (d_lo * (x - c)) (d_hi * (x - c))`. -/
theorem mvt_on_Icc {g g' : ℝ → ℝ} {l h c x d_lo d_hi : ℝ}
    (hc : c ∈ Icc l h) (hx : x ∈ Icc l h)
    (hd : ∀ z ∈ Icc l h, HasDerivAt g (g' z) z)
    (hlo : ∀ z ∈ Icc l h, d_lo ≤ g' z) (hhi : ∀ z ∈ Icc l h, g' z ≤ d_hi) :
    g c + min (d_lo * (x - c)) (d_hi * (x - c)) ≤ g x ∧
      g x ≤ g c + max (d_lo * (x - c)) (d_hi * (x - c)) := by
  rcases le_total c x with hcx | hxc
  · have hsub : Icc c x ⊆ Icc l h := Icc_subset_Icc hc.1 hx.2
    obtain ⟨h1, h2⟩ := mvt_sub_bounds hcx (fun z hz => hd z (hsub hz))
      (fun z hz => hlo z (hsub hz)) (fun z hz => hhi z (hsub hz))
    refine ⟨?_, ?_⟩
    · have : min (d_lo * (x - c)) (d_hi * (x - c)) ≤ d_lo * (x - c) := min_le_left _ _
      linarith
    · have : d_hi * (x - c) ≤ max (d_lo * (x - c)) (d_hi * (x - c)) := le_max_right _ _
      linarith
  · have hsub : Icc x c ⊆ Icc l h := Icc_subset_Icc hx.1 hc.2
    obtain ⟨h1, h2⟩ := mvt_sub_bounds hxc (fun z hz => hd z (hsub hz))
      (fun z hz => hlo z (hsub hz)) (fun z hz => hhi z (hsub hz))
    refine ⟨?_, ?_⟩
    · have : min (d_lo * (x - c)) (d_hi * (x - c)) ≤ d_hi * (x - c) := min_le_right _ _
      linarith
    · have : d_lo * (x - c) ≤ max (d_lo * (x - c)) (d_hi * (x - c)) := le_max_left _ _
      linarith

/-- Symmetric interval multiplication helper: for `x ∈ [l, h]` and `m = (l + h) / 2`,
`-max |d_lo| |d_hi| * ((h - l) / 2) ≤ min (d_lo * (x - m)) (d_hi * (x - m))` and
`max (d_lo * (x - m)) (d_hi * (x - m)) ≤ max |d_lo| |d_hi| * ((h - l) / 2)`. -/
theorem midpoint_shift_bounds {l h x d_lo d_hi : ℝ} (hx : x ∈ Icc l h) :
    let m := (l + h) / 2;
    -(max |d_lo| |d_hi| * ((h - l) / 2)) ≤ min (d_lo * (x - m)) (d_hi * (x - m)) ∧
      max (d_lo * (x - m)) (d_hi * (x - m)) ≤ max |d_lo| |d_hi| * ((h - l) / 2) := by
  intro m
  have hm_def : m = (l + h) / 2 := rfl
  have hxm : |x - m| ≤ (h - l) / 2 :=
    abs_le.mpr ⟨by linarith [hx.1, hm_def], by linarith [hx.2, hm_def]⟩
  have hM_nn : 0 ≤ max |d_lo| |d_hi| := le_trans (abs_nonneg d_lo) (le_max_left _ _)
  have h1 : |d_lo * (x - m)| ≤ max |d_lo| |d_hi| * ((h - l) / 2) := by
    rw [abs_mul]
    exact mul_le_mul (le_max_left _ _) hxm (abs_nonneg _) hM_nn
  have h2 : |d_hi * (x - m)| ≤ max |d_lo| |d_hi| * ((h - l) / 2) := by
    rw [abs_mul]
    exact mul_le_mul (le_max_right _ _) hxm (abs_nonneg _) hM_nn
  obtain ⟨h1_lo, h1_hi⟩ := abs_le.mp h1
  obtain ⟨h2_lo, h2_hi⟩ := abs_le.mp h2
  exact ⟨le_min h1_lo h2_lo, max_le h1_hi h2_hi⟩

/-- 1-D Midpoint MVT enclosure (`ultra_test.py` l. 154): for `m = (l + h) / 2` and `x ∈ [l, h]`,
if `g' ∈ [d_lo, d_hi]` on `[l, h]`, then
`g m - max |d_lo| |d_hi| * ((h - l) / 2) ≤ g m + min (d_lo * (x - m)) (d_hi * (x - m)) ≤ g x`
and `g x ≤ g m + max (d_lo * (x - m)) (d_hi * (x - m)) ≤ g m + max |d_lo| |d_hi| * ((h - l) / 2)`. -/
theorem mvt_midpoint {g g' : ℝ → ℝ} {l h x d_lo d_hi : ℝ} (hx : x ∈ Icc l h)
    (hd : ∀ z ∈ Icc l h, HasDerivAt g (g' z) z)
    (hlo : ∀ z ∈ Icc l h, d_lo ≤ g' z) (hhi : ∀ z ∈ Icc l h, g' z ≤ d_hi) :
    let m := (l + h) / 2;
    (g m - max |d_lo| |d_hi| * ((h - l) / 2) ≤ g m + min (d_lo * (x - m)) (d_hi * (x - m)) ∧
      g m + min (d_lo * (x - m)) (d_hi * (x - m)) ≤ g x) ∧
      (g x ≤ g m + max (d_lo * (x - m)) (d_hi * (x - m)) ∧
        g m + max (d_lo * (x - m)) (d_hi * (x - m)) ≤ g m + max |d_lo| |d_hi| * ((h - l) / 2)) := by
  intro m
  have hm_def : m = (l + h) / 2 := rfl
  have hm : m ∈ Icc l h := ⟨by linarith [hx.1, hx.2, hm_def], by linarith [hx.1, hx.2, hm_def]⟩
  obtain ⟨hmvt_lo, hmvt_hi⟩ := mvt_on_Icc hm hx hd hlo hhi
  obtain ⟨hsh_lo, hsh_hi⟩ := midpoint_shift_bounds (d_lo := d_lo) (d_hi := d_hi) hx
  exact ⟨⟨by linarith, hmvt_lo⟩, ⟨hmvt_hi, by linarith⟩⟩

/-- Direct lower-bound corollary of `mvt_midpoint`. -/
theorem mvt_midpoint_lower {g g' : ℝ → ℝ} {l h x d_lo d_hi : ℝ} (hx : x ∈ Icc l h)
    (hd : ∀ z ∈ Icc l h, HasDerivAt g (g' z) z)
    (hlo : ∀ z ∈ Icc l h, d_lo ≤ g' z) (hhi : ∀ z ∈ Icc l h, g' z ≤ d_hi) :
    g ((l + h) / 2) - max |d_lo| |d_hi| * ((h - l) / 2) ≤ g x := by
  have h := mvt_midpoint hx hd hlo hhi
  exact h.1.1.trans h.1.2

/-- Direct upper-bound corollary of `mvt_midpoint`. -/
theorem mvt_midpoint_upper {g g' : ℝ → ℝ} {l h x d_lo d_hi : ℝ} (hx : x ∈ Icc l h)
    (hd : ∀ z ∈ Icc l h, HasDerivAt g (g' z) z)
    (hlo : ∀ z ∈ Icc l h, d_lo ≤ g' z) (hhi : ∀ z ∈ Icc l h, g' z ≤ d_hi) :
    g x ≤ g ((l + h) / 2) + max |d_lo| |d_hi| * ((h - l) / 2) := by
  have h := mvt_midpoint hx hd hlo hhi
  exact h.2.1.trans h.2.2

/-- 1-D Left-endpoint MVT enclosure (`mul_nonneg` in `ultra_test.py` l. 14–16, 156–158):
for `x ∈ [l, h]`, if `g' ∈ [d_lo, d_hi]` on `[l, x]`, then
`g l + min 0 (d_lo * (h - l)) ≤ g x ≤ g l + max 0 (d_hi * (h - l))`. -/
theorem mvt_left_endpoint {g g' : ℝ → ℝ} {l h x d_lo d_hi : ℝ} (hx : x ∈ Icc l h)
    (hd : ∀ z ∈ Icc l h, HasDerivAt g (g' z) z)
    (hlo : ∀ z ∈ Icc l h, d_lo ≤ g' z) (hhi : ∀ z ∈ Icc l h, g' z ≤ d_hi) :
    g l + min 0 (d_lo * (h - l)) ≤ g x ∧ g x ≤ g l + max 0 (d_hi * (h - l)) := by
  have hsub : Icc l x ⊆ Icc l h := Icc_subset_Icc_right hx.2
  obtain ⟨h1, h2⟩ := mvt_sub_bounds hx.1 (fun z hz => hd z (hsub hz))
    (fun z hz => hlo z (hsub hz)) (fun z hz => hhi z (hsub hz))
  have hxl_nn : 0 ≤ x - l := sub_nonneg.mpr hx.1
  have hxl_le : x - l ≤ h - l := by linarith [hx.2]
  refine ⟨?_, ?_⟩
  · rcases le_total 0 d_lo with hd0 | hd0
    · have : 0 ≤ d_lo * (x - l) := mul_nonneg hd0 hxl_nn
      have : min 0 (d_lo * (h - l)) ≤ 0 := min_le_left _ _
      linarith
    · have : d_lo * (h - l) ≤ d_lo * (x - l) := mul_le_mul_of_nonpos_left hxl_le hd0
      have : min 0 (d_lo * (h - l)) ≤ d_lo * (h - l) := min_le_right _ _
      linarith
  · rcases le_total 0 d_hi with hd0 | hd0
    · have : d_hi * (x - l) ≤ d_hi * (h - l) := mul_le_mul_of_nonneg_left hxl_le hd0
      have : d_hi * (h - l) ≤ max 0 (d_hi * (h - l)) := le_max_right _ _
      linarith
    · have : d_hi * (x - l) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hd0 hxl_nn
      have : 0 ≤ max 0 (d_hi * (h - l)) := le_max_left _ _
      linarith

/-- 1-D Right-endpoint MVT enclosure (`mul_nonpos` in `ultra_test.py` l. 18–20, 159–161):
for `x ∈ [l, h]`, if `g' ∈ [d_lo, d_hi]` on `[x, h]`, then
`g h + min 0 (-d_hi * (h - l)) ≤ g x ≤ g h + max 0 (-d_lo * (h - l))`. -/
theorem mvt_right_endpoint {g g' : ℝ → ℝ} {l h x d_lo d_hi : ℝ} (hx : x ∈ Icc l h)
    (hd : ∀ z ∈ Icc l h, HasDerivAt g (g' z) z)
    (hlo : ∀ z ∈ Icc l h, d_lo ≤ g' z) (hhi : ∀ z ∈ Icc l h, g' z ≤ d_hi) :
    g h + min 0 (-d_hi * (h - l)) ≤ g x ∧ g x ≤ g h + max 0 (-d_lo * (h - l)) := by
  have hsub : Icc x h ⊆ Icc l h := Icc_subset_Icc_left hx.1
  obtain ⟨h1, h2⟩ := mvt_sub_bounds hx.2 (fun z hz => hd z (hsub hz))
    (fun z hz => hlo z (hsub hz)) (fun z hz => hhi z (hsub hz))
  have hhx_nn : 0 ≤ h - x := sub_nonneg.mpr hx.2
  have hhx_le : h - x ≤ h - l := by linarith [hx.1]
  refine ⟨?_, ?_⟩
  · rcases le_total 0 (-d_hi) with hd0 | hd0
    · have : 0 ≤ -d_hi * (h - x) := mul_nonneg hd0 hhx_nn
      have : min 0 (-d_hi * (h - l)) ≤ 0 := min_le_left _ _
      linarith
    · have : -d_hi * (h - l) ≤ -d_hi * (h - x) := mul_le_mul_of_nonpos_left hhx_le hd0
      have : min 0 (-d_hi * (h - l)) ≤ -d_hi * (h - l) := min_le_right _ _
      linarith
  · rcases le_total 0 (-d_lo) with hd0 | hd0
    · have : -d_lo * (h - x) ≤ -d_lo * (h - l) := mul_le_mul_of_nonneg_left hhx_le hd0
      have : -d_lo * (h - l) ≤ max 0 (-d_lo * (h - l)) := le_max_right _ _
      linarith
    · have : -d_lo * (h - x) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hd0 hhx_nn
      have : 0 ≤ max 0 (-d_lo * (h - l)) := le_max_left _ _
      linarith

/-- 2-variable `(ρ, x)` Midpoint MVT enclosure (`bound_any` branch 1 in `ultra_test.py` l. 154):
for `ρ ∈ [ρa, ρb]` (with `ρm = (ρa + ρb) / 2`) and `x ∈ [l, h]` (with `xm = (l + h) / 2`),
if `∂_x f(ρm, ·) ∈ [dx_lo, dx_hi]` on `[l, h]` and `∂_ρ f(·, x) ∈ [dr_lo, dr_hi]` on `[ρa, ρb]`, then
`f ρm xm - max |dx_lo| |dx_hi| * ((h - l) / 2) - max |dr_lo| |dr_hi| * ((ρb - ρa) / 2) ≤ f ρ x`
and
`f ρ x ≤ f ρm xm + max |dx_lo| |dx_hi| * ((h - l) / 2) + max |dr_lo| |dr_hi| * ((ρb - ρa) / 2)`. -/
theorem bound_any_midpoint {f f_x f_ρ : ℝ → ℝ → ℝ}
    {ρa ρb ρ l h x dx_lo dx_hi dr_lo dr_hi : ℝ}
    (hρ : ρ ∈ Icc ρa ρb) (hx : x ∈ Icc l h)
    (hdx : ∀ z ∈ Icc l h, HasDerivAt (f ((ρa + ρb) / 2)) (f_x ((ρa + ρb) / 2) z) z)
    (hdx_lo : ∀ z ∈ Icc l h, dx_lo ≤ f_x ((ρa + ρb) / 2) z)
    (hdx_hi : ∀ z ∈ Icc l h, f_x ((ρa + ρb) / 2) z ≤ dx_hi)
    (hdr : ∀ r ∈ Icc ρa ρb, HasDerivAt (fun r => f r x) (f_ρ r x) r)
    (hdr_lo : ∀ r ∈ Icc ρa ρb, dr_lo ≤ f_ρ r x)
    (hdr_hi : ∀ r ∈ Icc ρa ρb, f_ρ r x ≤ dr_hi) :
    let ρm := (ρa + ρb) / 2
    let xm := (l + h) / 2
    f ρm xm - max |dx_lo| |dx_hi| * ((h - l) / 2) - max |dr_lo| |dr_hi| * ((ρb - ρa) / 2) ≤ f ρ x ∧
      f ρ x ≤ f ρm xm + max |dx_lo| |dx_hi| * ((h - l) / 2) +
        max |dr_lo| |dr_hi| * ((ρb - ρa) / 2) := by
  intro ρm xm
  have hx_lo := mvt_midpoint_lower hx hdx hdx_lo hdx_hi
  have hx_hi := mvt_midpoint_upper hx hdx hdx_lo hdx_hi
  have hr_lo := mvt_midpoint_lower hρ hdr hdr_lo hdr_hi
  have hr_hi := mvt_midpoint_upper hρ hdr hdr_lo hdr_hi
  exact ⟨by linarith, by linarith⟩

/-- 2-variable `(ρ, x)` Left-endpoint MVT enclosure (`bound_any` branch 2 in `ultra_test.py` l. 157):
for `ρ ∈ [ρa, ρb]` (with `ρm = (ρa + ρb) / 2`) and `x ∈ [l, h]`,
if `∂_x f(ρm, ·) ∈ [dx_lo, dx_hi]` on `[l, h]` and `∂_ρ f(·, x) ∈ [dr_lo, dr_hi]` on `[ρa, ρb]`, then
`f ρm l + min 0 (dx_lo * (h - l)) - max |dr_lo| |dr_hi| * ((ρb - ρa) / 2) ≤ f ρ x`
and
`f ρ x ≤ f ρm l + max 0 (dx_hi * (h - l)) + max |dr_lo| |dr_hi| * ((ρb - ρa) / 2)`. -/
theorem bound_any_left {f f_x f_ρ : ℝ → ℝ → ℝ}
    {ρa ρb ρ l h x dx_lo dx_hi dr_lo dr_hi : ℝ}
    (hρ : ρ ∈ Icc ρa ρb) (hx : x ∈ Icc l h)
    (hdx : ∀ z ∈ Icc l h, HasDerivAt (f ((ρa + ρb) / 2)) (f_x ((ρa + ρb) / 2) z) z)
    (hdx_lo : ∀ z ∈ Icc l h, dx_lo ≤ f_x ((ρa + ρb) / 2) z)
    (hdx_hi : ∀ z ∈ Icc l h, f_x ((ρa + ρb) / 2) z ≤ dx_hi)
    (hdr : ∀ r ∈ Icc ρa ρb, HasDerivAt (fun r => f r x) (f_ρ r x) r)
    (hdr_lo : ∀ r ∈ Icc ρa ρb, dr_lo ≤ f_ρ r x)
    (hdr_hi : ∀ r ∈ Icc ρa ρb, f_ρ r x ≤ dr_hi) :
    let ρm := (ρa + ρb) / 2
    f ρm l + min 0 (dx_lo * (h - l)) - max |dr_lo| |dr_hi| * ((ρb - ρa) / 2) ≤ f ρ x ∧
      f ρ x ≤ f ρm l + max 0 (dx_hi * (h - l)) + max |dr_lo| |dr_hi| * ((ρb - ρa) / 2) := by
  intro ρm
  obtain ⟨hx_lo, hx_hi⟩ := mvt_left_endpoint hx hdx hdx_lo hdx_hi
  have hr_lo := mvt_midpoint_lower hρ hdr hdr_lo hdr_hi
  have hr_hi := mvt_midpoint_upper hρ hdr hdr_lo hdr_hi
  exact ⟨by linarith, by linarith⟩

/-- 2-variable `(ρ, x)` Right-endpoint MVT enclosure (`bound_any` branch 3 in `ultra_test.py` l. 160):
for `ρ ∈ [ρa, ρb]` (with `ρm = (ρa + ρb) / 2`) and `x ∈ [l, h]`,
if `∂_x f(ρm, ·) ∈ [dx_lo, dx_hi]` on `[l, h]` and `∂_ρ f(·, x) ∈ [dr_lo, dr_hi]` on `[ρa, ρb]`, then
`f ρm h + min 0 (-dx_hi * (h - l)) - max |dr_lo| |dr_hi| * ((ρb - ρa) / 2) ≤ f ρ x`
and
`f ρ x ≤ f ρm h + max 0 (-dx_lo * (h - l)) + max |dr_lo| |dr_hi| * ((ρb - ρa) / 2)`. -/
theorem bound_any_right {f f_x f_ρ : ℝ → ℝ → ℝ}
    {ρa ρb ρ l h x dx_lo dx_hi dr_lo dr_hi : ℝ}
    (hρ : ρ ∈ Icc ρa ρb) (hx : x ∈ Icc l h)
    (hdx : ∀ z ∈ Icc l h, HasDerivAt (f ((ρa + ρb) / 2)) (f_x ((ρa + ρb) / 2) z) z)
    (hdx_lo : ∀ z ∈ Icc l h, dx_lo ≤ f_x ((ρa + ρb) / 2) z)
    (hdx_hi : ∀ z ∈ Icc l h, f_x ((ρa + ρb) / 2) z ≤ dx_hi)
    (hdr : ∀ r ∈ Icc ρa ρb, HasDerivAt (fun r => f r x) (f_ρ r x) r)
    (hdr_lo : ∀ r ∈ Icc ρa ρb, dr_lo ≤ f_ρ r x)
    (hdr_hi : ∀ r ∈ Icc ρa ρb, f_ρ r x ≤ dr_hi) :
    let ρm := (ρa + ρb) / 2
    f ρm h + min 0 (-dx_hi * (h - l)) - max |dr_lo| |dr_hi| * ((ρb - ρa) / 2) ≤ f ρ x ∧
      f ρ x ≤ f ρm h + max 0 (-dx_lo * (h - l)) + max |dr_lo| |dr_hi| * ((ρb - ρa) / 2) := by
  intro ρm
  obtain ⟨hx_lo, hx_hi⟩ := mvt_right_endpoint hx hdx hdx_lo hdx_hi
  have hr_lo := mvt_midpoint_lower hρ hdr hdr_lo hdr_hi
  have hr_hi := mvt_midpoint_upper hρ hdr hdr_lo hdr_hi
  exact ⟨by linarith, by linarith⟩

end QStab.Cont

end

-- Source module: QStab.Stage2.Cont.Cert.CheckerSound
section

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# C-B5 certificate: soundness of the cell checker

`checkCell_sound`: if the J-table `t` passes the table check (`TabOK t`, `FSound.lean`) and
`checkCell t m₁ m₂ = true` (`Checker.lean`), then `CertAt ρ_a ρ_b ρ` holds for every `ρ` in the cell
`[ρ_a, ρ_b] = [contBreak m₁, contBreak m₂]` (`CertDefs.lean`; `(C)` Lemma `continuationcert`,
`refs/check/corrections_and_improvements.tex` l. 498–555; design `scratch/cb5/DESIGN.md`).

* `PD.Sound`, `XD.Sound`, `RD.Sound`: the real meaning of point data, x-data and ρ-data (every field encloses
  the corresponding real function value, weak `Iv.mem` semantics of `IvSound.lean`).
* `pdOf_sound` (enclosures at exact points: `mem_FI`, elementary evaluators of `ElemSound.lean`),
  `boxXD_sound` (monotone hulls: `F_monoOn`, `phi_monoOn`, `dphi_monoOn`, `ddphi_monoOn`, `dF_monoOn`,
  `uAux_monoOn`, `vAux_monoOn`, `D_antitoneOn`), `tailXD_sound` (boxes `[l, 1)`: `F x ∈ [F l, F(1)]` by
  `F_monoOn`, `F_le_Fsup`, and `D x ∈ [D 1, D l] = [1, D l]`, valid for all `x < 1`).
* `centerRD_sound`, `cellRD_sound`, `refine_sound` (ρ-mean-value form with `hasDerivAt_M`, `hasDerivAt_PhiM`,
  `hasDerivAt_pstar`, `hasDerivAt_lam`, `hasDerivAt_alpha`; `pstar_eq_vAux_div_dM`, `dpstar_eq_uAux`).
* `vt_sound`, `vtT_sound`: the value tests (`f(ρ, x) ∈ f(ρ_m, x_0) + ∂_x f · (x - x_0) + ∂_ρ f · (ρ - ρ_m)`
  via `mvt_exists`), instantiated for `Γ`, `l_M`, `Q_w`, `P_0 - Φ(M)/π_0`, `Ξ_±` with the exact derivative
  lemmas of `Scalar.lean` and the algebraic forms of `CertLemmas.lean`; natural tests for `Q_w''`, `(Ξ_±)'`;
  `testGxx_sound` via `Gamma2_lower_bound_on_Icc`.
* `bis_sound`, `bisT_sound`: complete coverage of each x-range by the checker's bisection.
* `scalarOK_sound`: items (i) and the tail inequality of (ii).
-/

namespace QStab.Cont.Cert

open Set Real Iv

/-! ## Basics -/

theorem S_ne : (S : ℝ) ≠ 0 := S_pos.ne'

/-- The real number `n / S`. -/
noncomputable abbrev xr (n : ℕ) : ℝ := (n : ℝ) / (S : ℝ)

theorem xr_nonneg (n : ℕ) : 0 ≤ xr n := div_nonneg (Nat.cast_nonneg n) S_pos.le

theorem xr_lt_one {n : ℕ} (h : n < S) : xr n < 1 := by
  rw [xr, div_lt_one S_pos]; exact_mod_cast h

theorem xr_le_xr {m n : ℕ} (h : m ≤ n) : xr m ≤ xr n :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) S_pos.le

theorem xr_mem_Ico {n : ℕ} (h : n < S) : xr n ∈ Ico (0 : ℝ) 1 := ⟨xr_nonneg n, xr_lt_one h⟩

theorem abs_lt_one_of_Ico {x : ℝ} (h : x ∈ Ico (0 : ℝ) 1) : |x| < 1 := by
  rw [abs_of_nonneg h.1]; exact h.2

theorem xr_S : xr S = 1 := div_self S_ne

theorem xr_pos {n : ℕ} (h : 0 < n) : 0 < xr n := div_pos (by exact_mod_cast h) S_pos

/-- Membership in an interval with natural endpoints. -/
theorem mem_cst_nat {a b : ℕ} {x : ℝ} (h1 : xr a ≤ x) (h2 : x ≤ xr b) :
    (cst (Int.ofNat a) (Int.ofNat b)).mem x :=
  Iv.mem_cst (by simpa using h1) (by simpa using h2)

/-! ## Point data -/

/-- Soundness of point data at `x = n/S ∈ [0, 1)`. -/
structure PD.Sound (p : PD) : Prop where
  hlt : p.n < S
  hf : p.f.mem (F (xr p.n))
  hph : p.ph.mem (phi (xr p.n))
  hpp : p.pp.mem (dphi (xr p.n))
  hppp : p.ppp.mem (ddphi (xr p.n))
  hfp : p.fp.mem (dF (xr p.n))
  hdd : p.dd.mem (Spec.D (xr p.n))

theorem pdOf_sound {t : JT} (ht : TabOK t) {n : ℕ} (hn : n < S) : (pdOf t n).Sound := by
  have hx := xr_mem_Ico hn
  have hxa := abs_lt_one_of_Ico hx
  have hX : (pt n).mem (xr n) := Iv.mem_pt n
  have hσm : 0 ≤ sigmaM (xr n) := by unfold sigmaM; linarith [hx.2]
  have hσp : 0 ≤ sigmaP (xr n) := by unfold sigmaP; linarith [hx.1]
  have hA := mem_rs hσm (mem_sigM hX)
  have hB := mem_rs hσp (mem_sigP hX)
  have hpp := mem_dphiOf hxa hA hB
  exact ⟨hn, mem_FI ht hx hX, mem_phiOf hA hB, hpp, mem_ddphiOf hxa hA hB, Iv.mem_sqrt hpp, mem_DI hX⟩

theorem PD.Sound.hu {p : PD} (h : p.Sound) : p.u.mem (uAux (xr p.n)) :=
  Iv.mem_sub (Iv.mem_mul (Iv.mem_pt _) h.hfp) h.hf

theorem PD.Sound.hv {p : PD} (h : p.Sound) : p.v.mem (vAux (xr p.n)) := by
  have e : vAux (xr p.n) =
      phi (xr p.n) + xr p.n * dphi (xr p.n) - 2 * (F (xr p.n) * dF (xr p.n)) := by
    unfold vAux; ring
  rw [e]
  exact Iv.mem_sub (Iv.mem_add h.hph (Iv.mem_mul (Iv.mem_pt _) h.hpp)) (Iv.mem_dbl (Iv.mem_mul h.hf h.hfp))

theorem PD.Sound.hk {p : PD} (h : p.Sound) : p.k.mem (xr p.n * phi (xr p.n)) :=
  Iv.mem_mul (Iv.mem_pt _) h.hph

/-! ## x-data -/

/-- Soundness of x-data at the abscissa `x`. -/
structure XD.Sound (z : XD) (x : ℝ) : Prop where
  hx : z.x.mem x
  hf : z.f.mem (F x)
  hph : z.ph.mem (phi x)
  hpp : z.pp.mem (dphi x)
  hppp : z.ppp.mem (ddphi x)
  hfp : z.fp.mem (dF x)
  hdd : z.dd.mem (Spec.D x)
  hu : z.u.mem (uAux x)
  hv : z.v.mem (vAux x)

theorem PD.Sound.xd {p : PD} (h : p.Sound) : p.xd.Sound (xr p.n) :=
  ⟨Iv.mem_pt _, h.hf, h.hph, h.hpp, h.hppp, h.hfp, h.hdd, h.hu, h.hv⟩

theorem boxXD_sound {a b : PD} (ha : a.Sound) (hb : b.Sound) {x : ℝ}
    (hx : x ∈ Icc (xr a.n) (xr b.n)) : (boxXD a b).Sound x := by
  have hl := xr_mem_Ico ha.hlt
  have hh := xr_mem_Ico hb.hlt
  have hxI : x ∈ Ico (0 : ℝ) 1 := ⟨(xr_nonneg _).trans hx.1, lt_of_le_of_lt hx.2 hh.2⟩
  have hl' : xr a.n ∈ Icc (0 : ℝ) 1 := ⟨hl.1, hl.2.le⟩
  have hh' : xr b.n ∈ Icc (0 : ℝ) 1 := ⟨hh.1, hh.2.le⟩
  have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hxI.1, hxI.2.le⟩
  exact ⟨mem_cst_nat hx.1 hx.2,
    Iv.mem_hullUp ha.hf hb.hf (F_monoOn hl hxI hx.1) (F_monoOn hxI hh hx.2),
    Iv.mem_hullUp ha.hph hb.hph (phi_monoOn hl hxI hx.1) (phi_monoOn hxI hh hx.2),
    Iv.mem_hullUp ha.hpp hb.hpp (dphi_monoOn hl hxI hx.1) (dphi_monoOn hxI hh hx.2),
    Iv.mem_hullUp ha.hppp hb.hppp (ddphi_monoOn hl hxI hx.1) (ddphi_monoOn hxI hh hx.2),
    Iv.mem_hullUp ha.hfp hb.hfp (dF_monoOn hl hxI hx.1) (dF_monoOn hxI hh hx.2),
    Iv.mem_hullDn ha.hdd hb.hdd (D_antitoneOn hx' hh' hx.2) (D_antitoneOn hl' hx' hx.1),
    Iv.mem_hullUp ha.hu hb.hu (uAux_monoOn hl hxI hx.1) (uAux_monoOn hxI hh hx.2),
    Iv.mem_hullUp ha.hv hb.hv (vAux_monoOn hl hxI hx.1) (vAux_monoOn hxI hh hx.2)⟩

theorem D_one : Spec.D 1 = 1 := by
  unfold Spec.D; norm_num

theorem tailXD_sound {a : PD} (ha : a.Sound) {fs : Iv} (hfs : fs.mem Fsup) {x : ℝ}
    (hx : x ∈ Ico (xr a.n) 1) : (tailXD a fs).Sound x := by
  have hl := xr_mem_Ico ha.hlt
  have hxI : x ∈ Ico (0 : ℝ) 1 := ⟨(xr_nonneg _).trans hx.1, hx.2⟩
  have hl' : xr a.n ∈ Icc (0 : ℝ) 1 := ⟨hl.1, hl.2.le⟩
  have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hxI.1, hxI.2.le⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨mem_cst_nat hx.1 (by rw [xr_S]; exact hx.2.le),
    Iv.mem_hullUp ha.hf hfs (F_monoOn hl hxI hx.1) (F_le_Fsup hxI),
    Iv.mem_bad _, Iv.mem_bad _, Iv.mem_bad _, Iv.mem_bad _, ?_, Iv.mem_bad _, Iv.mem_bad _⟩
  intro hok
  have hD := ha.hdd hok
  have hD1 : Spec.D 1 ≤ Spec.D x := D_antitoneOn hx' h1 hx.2.le
  have hDl : Spec.D x ≤ Spec.D (xr a.n) := D_antitoneOn hl' hx' hx.1
  rw [D_one] at hD1
  refine ⟨?_, hDl.trans hD.2⟩
  show ((Int.ofNat S : ℤ) : ℝ) / (S : ℝ) ≤ Spec.D x
  have : ((Int.ofNat S : ℤ) : ℝ) / (S : ℝ) = 1 := by
    rw [Int.ofNat_eq_natCast, Int.cast_natCast]; exact div_self S_ne
  rw [this]; exact hD1

/-! ## Mean-value helper -/

theorem mvt_exists {g g' : ℝ → ℝ} {a b x x0 : ℝ} (hx : x ∈ Icc a b) (hx0 : x0 ∈ Icc a b)
    (hd : ∀ z ∈ Icc a b, HasDerivAt g (g' z) z) : ∃ ξ ∈ Icc a b, g x = g x0 + g' ξ * (x - x0) := by
  rcases lt_trichotomy x x0 with hlt | heq | hgt
  · obtain ⟨ξ, hξ, hξd⟩ := exists_hasDerivAt_eq_slope g g' hlt
      (fun z hz => (hd z ⟨hx.1.trans hz.1, hz.2.trans hx0.2⟩).continuousAt.continuousWithinAt)
      (fun z hz => hd z ⟨hx.1.trans hz.1.le, hz.2.le.trans hx0.2⟩)
    refine ⟨ξ, ⟨hx.1.trans hξ.1.le, hξ.2.le.trans hx0.2⟩, ?_⟩
    have hne : x0 - x ≠ 0 := sub_ne_zero.mpr hlt.ne'
    rw [hξd]; field_simp; ring
  · exact ⟨x0, hx0, by rw [heq]; ring⟩
  · obtain ⟨ξ, hξ, hξd⟩ := exists_hasDerivAt_eq_slope g g' hgt
      (fun z hz => (hd z ⟨hx0.1.trans hz.1, hz.2.trans hx.2⟩).continuousAt.continuousWithinAt)
      (fun z hz => hd z ⟨hx0.1.trans hz.1.le, hz.2.le.trans hx.2⟩)
    refine ⟨ξ, ⟨hx0.1.trans hξ.1.le, hξ.2.le.trans hx.2⟩, ?_⟩
    have hne : x - x0 ≠ 0 := sub_ne_zero.mpr hgt.ne'
    rw [hξd]; field_simp; ring

/-! ## Building blocks -/

theorem mem_MOf {f : Iv} {ρ : ℝ} (h : f.mem (F ρ)) : (MOf f).mem (M ρ) := Iv.mem_sq h

theorem mem_dMOf {f fp : Iv} {ρ : ℝ} (hf : f.mem (F ρ)) (hfp : fp.mem (dF ρ)) :
    (dMOf f fp).mem (dM ρ) := by
  have e : dM ρ = 2 * (F ρ * dF ρ) := by unfold dM; ring
  rw [e]; exact Iv.mem_dbl (Iv.mem_mul hf hfp)

theorem mem_psOf {v dMI : Iv} {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hv : v.mem (vAux ρ))
    (hdM : dMI.mem (dM ρ)) : (psOf v dMI).mem (pstar ρ) := by
  rw [pstar_eq_vAux_div_dM hρ, div_eq_mul_inv]; exact Iv.mem_mul hv (Iv.mem_inv hdM)

theorem mem_lamOf {dMI ph : Iv} {ρ : ℝ} (hdM : dMI.mem (dM ρ)) (hph : ph.mem (phi ρ)) :
    (lamOf dMI ph).mem (lam ρ) := by
  unfold lam; rw [div_eq_mul_inv]; exact Iv.mem_mul hdM (Iv.mem_inv hph)

theorem mem_alOf {f r : Iv} {ρ : ℝ} (hf : f.mem (F ρ)) (hr : r.mem ρ) : (alOf f r).mem (alpha ρ) := by
  unfold alpha; rw [div_eq_mul_inv]; exact Iv.mem_mul hf (Iv.mem_inv hr)

theorem mem_ddFOf {ppp fp : Iv} {x : ℝ} (hppp : ppp.mem (ddphi x)) (hfp : fp.mem (dF x)) :
    (ddFOf ppp fp).mem (ddF x) := by
  unfold ddF; rw [div_eq_mul_inv]; exact Iv.mem_mul hppp (Iv.mem_inv (Iv.mem_dbl hfp))

theorem mem_dpsOf {ppp fp u ps f pp dMI : Iv} {ρ : ℝ} (hρ : |ρ| < 1) (hppp : ppp.mem (ddphi ρ))
    (hfp : fp.mem (dF ρ)) (hu : u.mem (uAux ρ)) (hps : ps.mem (pstar ρ)) (hf : f.mem (F ρ))
    (hpp : pp.mem (dphi ρ)) (hdM : dMI.mem (dM ρ)) : (dpsOf ppp fp u ps f pp dMI).mem (dpstar ρ) := by
  rw [dpstar_eq_uAux hρ]
  have e : ((ddphi ρ / dF ρ) * (uAux ρ - pstar ρ * F ρ) - 2 * pstar ρ * dphi ρ) / dM ρ =
      ((ddphi ρ * (dF ρ)⁻¹) * (uAux ρ - pstar ρ * F ρ) - 2 * (pstar ρ * dphi ρ)) * (dM ρ)⁻¹ := by
    ring
  rw [e]
  exact Iv.mem_mul (Iv.mem_sub (Iv.mem_mul (Iv.mem_mul hppp (Iv.mem_inv hfp))
    (Iv.mem_sub hu (Iv.mem_mul hps hf))) (Iv.mem_dbl (Iv.mem_mul hps hpp))) (Iv.mem_inv hdM)

theorem mem_dlamOf {pp f fpp ph lamI : Iv} {ρ : ℝ} (hpp : pp.mem (dphi ρ)) (hf : f.mem (F ρ))
    (hfpp : fpp.mem (ddF ρ)) (hph : ph.mem (phi ρ)) (hlam : lamI.mem (lam ρ)) :
    (dlamOf pp f fpp ph lamI).mem (dlam ρ) := by
  unfold dlam
  have e : (2 * dphi ρ + 2 * F ρ * ddF ρ) / phi ρ - lam ρ * dphi ρ / phi ρ =
      (2 * dphi ρ + 2 * (F ρ * ddF ρ)) * (phi ρ)⁻¹ - (lam ρ * dphi ρ) * (phi ρ)⁻¹ := by ring
  rw [e]
  exact Iv.mem_sub (Iv.mem_mul (Iv.mem_add (Iv.mem_dbl hpp) (Iv.mem_dbl (Iv.mem_mul hf hfpp)))
    (Iv.mem_inv hph)) (Iv.mem_mul (Iv.mem_mul hlam hpp) (Iv.mem_inv hph))

theorem mem_dalOf {u r : Iv} {ρ : ℝ} (hρ : ρ ≠ 0) (hu : u.mem (uAux ρ)) (hr : r.mem ρ) :
    (dalOf u r).mem (dalpha ρ) := by
  have e : dalpha ρ = uAux ρ * (ρ ^ 2)⁻¹ := by unfold dalpha uAux; field_simp
  rw [e]; exact Iv.mem_mul hu (Iv.mem_inv (Iv.mem_sq hr))

theorem mem_thOf {f MI : Iv} {ρ x : ℝ} (hf : f.mem (F x)) (hM : MI.mem (M ρ)) :
    (thOf f MI).mem (Theta ρ x) := Iv.mem_sub (Iv.mem_sq hf) hM

theorem mem_t1Of {f fp : Iv} {x : ℝ} (hf : f.mem (F x)) (hfp : fp.mem (dF x)) :
    (t1Of f fp).mem (Theta1 x) := by
  have e : Theta1 x = 2 * (F x * dF x) := by unfold Theta1; ring
  rw [e]; exact Iv.mem_dbl (Iv.mem_mul hf hfp)

theorem mem_ROf {f al X : Iv} {ρ x : ℝ} (hf : f.mem (F x)) (hal : al.mem (alpha ρ)) (hX : X.mem x) :
    (ROf f al X).mem (R ρ x) := Iv.mem_sub hf (Iv.mem_mul hal hX)

theorem mem_R1Of {fp al : Iv} {ρ x : ℝ} (hfp : fp.mem (dF x)) (hal : al.mem (alpha ρ)) :
    (R1Of fp al).mem (R1 ρ x) := Iv.mem_sub hfp hal

theorem mem_ZOf {lamI ddx ddr : Iv} {ρ x : ℝ} (hlam : lamI.mem (lam ρ)) (hx : ddx.mem (Spec.D x))
    (hr : ddr.mem (Spec.D ρ)) : (ZOf lamI ddx ddr).mem (Z ρ x) :=
  Iv.mem_mul hlam (Iv.mem_sub hx hr)

/-! ## ρ-data -/

/-- Soundness of ρ-data at the correlation `ρ`. -/
structure RD.Sound (r : RD) (ρ : ℝ) : Prop where
  hr : r.r.mem ρ
  hf : r.f.mem (F ρ)
  hM : r.M.mem (QStab.Cont.M ρ)
  hPM : r.PM.mem (PhiM ρ)
  hps : r.ps.mem (pstar ρ)
  hlam : r.lam.mem (QStab.Cont.lam ρ)
  hal : r.al.mem (alpha ρ)
  hdd : r.dd.mem (Spec.D ρ)
  hdM : r.dM.mem (QStab.Cont.dM ρ)
  hdPM : r.dPM.mem (dPhiM ρ)
  hdps : r.dps.mem (dpstar ρ)
  hdlam : r.dlam.mem (QStab.Cont.dlam ρ)
  hdal : r.dal.mem (dalpha ρ)

theorem centerRD_sound {p : PD} (hp : p.Sound) (hpos : 0 < p.n) : (centerRD p).Sound (xr p.n) := by
  have hρ : xr p.n ∈ Ioo (0 : ℝ) 1 := ⟨xr_pos hpos, xr_lt_one hp.hlt⟩
  have hM := mem_MOf hp.hf
  have hdM := mem_dMOf hp.hf hp.hfp
  exact ⟨Iv.mem_pt _, hp.hf, hM, Iv.mem_sub hp.hk hM, mem_psOf hρ hp.hv hdM, mem_lamOf hdM hp.hph,
    mem_alOf hp.hf (Iv.mem_pt _), hp.hdd, hdM, Iv.mem_bad _, Iv.mem_bad _, Iv.mem_bad _, Iv.mem_bad _⟩

theorem cellRD_sound {a b : PD} (ha : a.Sound) (hb : b.Sound) (hpos : 0 < a.n) {ρ : ℝ}
    (hρ : ρ ∈ Icc (xr a.n) (xr b.n)) : (cellRD a b).Sound ρ := by
  have hz := boxXD_sound ha hb hρ
  have hρ01 : ρ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le (xr_pos hpos) hρ.1, lt_of_le_of_lt hρ.2 (xr_lt_one hb.hlt)⟩
  have hρa : |ρ| < 1 := by rw [abs_of_pos hρ01.1]; exact hρ01.2
  have hl := xr_mem_Ico ha.hlt
  have hh := xr_mem_Ico hb.hlt
  have hρI : ρ ∈ Ico (0 : ℝ) 1 := ⟨hρ01.1.le, hρ01.2⟩
  have hM := mem_MOf hz.hf
  have hdM := mem_dMOf hz.hf hz.hfp
  have hps := mem_psOf hρ01 hz.hv hdM
  have hlam := mem_lamOf hdM hz.hph
  have hK : (hullUp a.k b.k).mem (K ρ) :=
    Iv.mem_hullUp ha.hk hb.hk (mul_phi_monoOn hl hρI hρ.1) (mul_phi_monoOn hρI hh hρ.2)
  exact ⟨hz.hx, hz.hf, hM, Iv.mem_sub hK hM, hps, hlam, mem_alOf hz.hf hz.hx, hz.hdd, hdM,
    Iv.mem_mul hps hdM, mem_dpsOf hρa hz.hppp hz.hfp hz.hu hps hz.hf hz.hpp hdM,
    mem_dlamOf hz.hpp hz.hf (mem_ddFOf hz.hppp hz.hfp) hz.hph hlam, mem_dalOf hρ01.1.ne' hz.hu hz.hx⟩

/-- One refined component: `v(ρ) ∈ meet c (m + c' · d)`. -/
theorem mem_refine1 {g g' : ℝ → ℝ} {a b ρ ρm : ℝ} {C Cm D d : Iv} (hρ : ρ ∈ Icc a b)
    (hρm : ρm ∈ Icc a b) (hd : ∀ z ∈ Icc a b, HasDerivAt g (g' z) z) (hC : C.mem (g ρ))
    (hCm : Cm.mem (g ρm)) (hD : ∀ z ∈ Icc a b, D.mem (g' z)) (hdd : d.mem (ρ - ρm)) :
    (meet C (add Cm (mul D d))).mem (g ρ) := by
  obtain ⟨ξ, hξ, e⟩ := mvt_exists hρ hρm hd
  refine Iv.mem_meet hC ?_
  rw [e]; exact Iv.mem_add hCm (Iv.mem_mul (hD ξ hξ) hdd)

theorem refine_sound {c m : RD} {d : Iv} {a b ρm : ℝ} (hab : Icc a b ⊆ Ioo (0 : ℝ) 1)
    (hc : ∀ ρ ∈ Icc a b, c.Sound ρ) (hρm : ρm ∈ Icc a b) (hm : m.Sound ρm)
    (hd : ∀ ρ ∈ Icc a b, d.mem (ρ - ρm)) : ∀ ρ ∈ Icc a b, (refine c m d).Sound ρ := by
  intro ρ hρ
  have hcρ := hc ρ hρ
  exact ⟨hcρ.hr, hcρ.hf,
    mem_refine1 hρ hρm (fun z hz => hasDerivAt_M (hab hz)) hcρ.hM hm.hM (fun z hz => (hc z hz).hdM) (hd ρ hρ),
    mem_refine1 hρ hρm (fun z hz => hasDerivAt_PhiM (hab hz)) hcρ.hPM hm.hPM (fun z hz => (hc z hz).hdPM)
      (hd ρ hρ),
    mem_refine1 hρ hρm (fun z hz => hasDerivAt_pstar (hab hz)) hcρ.hps hm.hps (fun z hz => (hc z hz).hdps)
      (hd ρ hρ),
    mem_refine1 hρ hρm (fun z hz => hasDerivAt_lam (hab hz)) hcρ.hlam hm.hlam (fun z hz => (hc z hz).hdlam)
      (hd ρ hρ),
    mem_refine1 hρ hρm (fun z hz => hasDerivAt_alpha (hab hz)) hcρ.hal hm.hal (fun z hz => (hc z hz).hdal)
      (hd ρ hρ),
    hcρ.hdd, hcρ.hdM, hcρ.hdPM, hcρ.hdps, hcρ.hdlam, hcρ.hdal⟩

/-! ## Value tests -/

theorem Iv.mem_congr {I : Iv} {x y : ℝ} (h : I.mem x) (e : x = y) : I.mem y := e ▸ h

/-- The certified sign: `pos = true` means `0 < y`, `pos = false` means `y < 0`. -/
def SignOK (pos : Bool) (y : ℝ) : Prop := (pos = true → 0 < y) ∧ (pos = false → y < 0)

theorem signOK_of_good {pos : Bool} {v DR : Iv} {y z : ℝ}
    (h : cond pos (posB (add v DR)) (negB (add v DR)) = true) (hv : v.mem y) (hz : DR.mem z) :
    SignOK pos (y + z) := by
  have hm := Iv.mem_add hv hz
  cases pos with
  | true => exact ⟨fun _ => Iv.pos_of_posB h hm, fun h' => absurd h' (by decide)⟩
  | false => exact ⟨fun h' => absurd h' (by decide), fun _ => Iv.neg_of_negB h hm⟩

theorem cast_subNatNat_div (p q : ℕ) : ((Int.subNatNat p q : ℤ) : ℝ) / (S : ℝ) = xr p - xr q := by
  rw [Int.subNatNat_eq_coe]; push_cast; ring

theorem mem_shift_mid {a c b : ℕ} {x : ℝ} (hx : x ∈ Icc (xr a) (xr b)) :
    (cst (Int.subNatNat a c) (Int.subNatNat b c)).mem (x - xr c) :=
  Iv.mem_cst (by rw [cast_subNatNat_div]; linarith [hx.1]) (by rw [cast_subNatNat_div]; linarith [hx.2])

theorem mem_shift_left {a b : ℕ} {x : ℝ} (hx : x ∈ Icc (xr a) (xr b)) :
    (cst 0 (Int.subNatNat b a)).mem (x - xr a) :=
  Iv.mem_cst (by rw [Int.cast_zero, zero_div]; linarith [hx.1])
    (by rw [cast_subNatNat_div]; linarith [hx.2])

theorem mem_shift_right {a b : ℕ} {x : ℝ} (hx : x ∈ Icc (xr a) (xr b)) :
    (cst (Int.subNatNat a b) 0).mem (x - xr b) :=
  Iv.mem_cst (by rw [cast_subNatNat_div]; linarith [hx.1])
    (by rw [Int.cast_zero, zero_div]; linarith [hx.2])

/-- Soundness of the value test `vt` on a box inside `[0, 1)`. -/
theorem vt_sound {val dx dr : RD → XD → Iv} {f fx fr : ℝ → ℝ → ℝ}
    (hval : ∀ r z ρ x, RD.Sound r ρ → XD.Sound z x → (val r z).mem (f ρ x))
    (hdx : ∀ r z ρ x, RD.Sound r ρ → XD.Sound z x → (dx r z).mem (fx ρ x))
    (hdr : ∀ r z ρ x, RD.Sound r ρ → XD.Sound z x → (dr r z).mem (fr ρ x))
    (hfx : ∀ ρ x, |x| < 1 → HasDerivAt (f ρ) (fx ρ x) x)
    (hfr : ∀ ρ x, ρ ∈ Ioo (0 : ℝ) 1 → HasDerivAt (fun r => f r x) (fr ρ x) ρ)
    {pos : Bool} {cm cr : RD} {dR : Iv} {ra rb ρm : ℝ}
    (hcell : Icc ra rb ⊆ Ioo (0 : ℝ) 1) (hρm : ρm ∈ Icc ra rb) (hcm : cm.Sound ρm)
    (hcr : ∀ ρ ∈ Icc ra rb, cr.Sound ρ) (hdR : ∀ ρ ∈ Icc ra rb, dR.mem (ρ - ρm))
    {a m b : PD} (ha : a.Sound) (hm : m.Sound) (hb : b.Sound) (ham : a.n ≤ m.n) (hmb : m.n ≤ b.n)
    (h : vt val dx dr pos cm cr dR a m b = true) :
    ∀ ρ ∈ Icc ra rb, ∀ x ∈ Icc (xr a.n) (xr b.n), SignOK pos (f ρ x) := by
  intro ρ hρ x hx
  have hbx := boxXD_sound ha hb hx
  obtain ⟨ξ, hξ, eρ⟩ := mvt_exists (g := fun r => f r x) (g' := fun r => fr r x) hρ hρm
    (fun z hz => hfr z x (hcell hz))
  have hDR : (mul (dr cr (boxXD a b)) dR).mem (fr ξ x * (ρ - ρm)) :=
    Iv.mem_mul (hdr _ _ _ _ (hcr ξ hξ) hbx) (hdR ρ hρ)
  have hbnd : ∀ y ∈ Icc (xr a.n) (xr b.n), |y| < 1 := fun y hy =>
    abs_lt_one_of_Ico ⟨(xr_nonneg _).trans hy.1, lt_of_le_of_lt hy.2 (xr_lt_one hb.hlt)⟩
  have hbase : ∀ p : PD, p.Sound → xr p.n ∈ Icc (xr a.n) (xr b.n) → ∀ I : Iv, I.mem (x - xr p.n) →
      (add (val cm p.xd) (mul (dx cm (boxXD a b)) I)).mem (f ρm x) := by
    intro p hp hpx I hI
    obtain ⟨η, hη, ex⟩ := mvt_exists (g := f ρm) (g' := fx ρm) hx hpx
      (fun z hz => hfx ρm z (hbnd z hz))
    rw [ex]
    exact Iv.mem_add (hval _ _ _ _ hcm hp.xd) (Iv.mem_mul (hdx _ _ _ _ hcm (boxXD_sound ha hb hη)) hI)
  have ha' : xr a.n ∈ Icc (xr a.n) (xr b.n) := ⟨le_rfl, xr_le_xr (ham.trans hmb)⟩
  have hm' : xr m.n ∈ Icc (xr a.n) (xr b.n) := ⟨xr_le_xr ham, xr_le_xr hmb⟩
  have hb' : xr b.n ∈ Icc (xr a.n) (xr b.n) := ⟨xr_le_xr (ham.trans hmb), le_rfl⟩
  rw [show f ρ x = f ρm x + fr ξ x * (ρ - ρm) from eρ]
  simp only [vt, Bool.or_eq_true] at h
  rcases h with h | (h | h) | h
  · exact signOK_of_good h (hval _ _ _ _ hcm hbx) hDR
  · exact signOK_of_good h (hbase m hm hm' _ (mem_shift_mid hx)) hDR
  · exact signOK_of_good h (hbase a ha ha' _ (mem_shift_left hx)) hDR
  · exact signOK_of_good h (hbase b hb hb' _ (mem_shift_right hx)) hDR

/-- Soundness of the tail value test `vtT` on `[l, 1)`. -/
theorem vtT_sound {val dr : RD → XD → Iv} {f fr : ℝ → ℝ → ℝ}
    (hval : ∀ r z ρ x, RD.Sound r ρ → XD.Sound z x → (val r z).mem (f ρ x))
    (hdr : ∀ r z ρ x, RD.Sound r ρ → XD.Sound z x → (dr r z).mem (fr ρ x))
    (hfr : ∀ ρ x, ρ ∈ Ioo (0 : ℝ) 1 → HasDerivAt (fun r => f r x) (fr ρ x) ρ)
    {pos : Bool} {cm cr : RD} {dR fs : Iv} {ra rb ρm : ℝ}
    (hcell : Icc ra rb ⊆ Ioo (0 : ℝ) 1) (hρm : ρm ∈ Icc ra rb) (hcm : cm.Sound ρm)
    (hcr : ∀ ρ ∈ Icc ra rb, cr.Sound ρ) (hdR : ∀ ρ ∈ Icc ra rb, dR.mem (ρ - ρm))
    (hfs : fs.mem Fsup) {a : PD} (ha : a.Sound) (h : vtT val dr pos cm cr dR fs a = true) :
    ∀ ρ ∈ Icc ra rb, ∀ x ∈ Ico (xr a.n) 1, SignOK pos (f ρ x) := by
  intro ρ hρ x hx
  have hbx := tailXD_sound ha hfs hx
  obtain ⟨ξ, hξ, eρ⟩ := mvt_exists (g := fun r => f r x) (g' := fun r => fr r x) hρ hρm
    (fun z hz => hfr z x (hcell hz))
  rw [show f ρ x = f ρm x + fr ξ x * (ρ - ρm) from eρ]
  simp only [vtT] at h
  exact signOK_of_good h (hval _ _ _ _ hcm hbx) (Iv.mem_mul (hdr _ _ _ _ (hcr ξ hξ) hbx) (hdR ρ hρ))

/-! ## The value-test formulas -/

theorem c54_mem : c54.mem (5 / 4) :=
  Iv.mem_congr (Iv.mem_pt 23058430092136939520) (by norm_num [S])

theorem c52_mem : c52.mem (5 / 2) :=
  Iv.mem_congr (Iv.mem_pt 46116860184273879040) (by norm_num [S])

theorem c2522_mem : c2522.mem (25 / 22) := Iv.mem_cst (by norm_num [S]) (by norm_num [S])

theorem c2544_mem : c2544.mem (25 / 44) := Iv.mem_cst (by norm_num [S]) (by norm_num [S])

theorem wmul_mem {a : Iv} {y : ℝ} (h : a.mem y) (wn wd : ℕ) (hwd : 0 < wd) :
    (wmul wn wd a).mem ((wn : ℝ) / (wd : ℝ) * y) :=
  Iv.mem_congr (Iv.mem_divNat (Iv.mem_mulNat h wn) hwd) (by ring)

section kinds

variable (r : RD) (z : XD) (ρ x : ℝ) (hr : r.Sound ρ) (hz : z.Sound x)
include hr hz

theorem valG_mem : (valG r z).mem (Gamma ρ x) :=
  Iv.mem_add (Iv.mem_sub (Iv.mem_sub (Iv.mem_mul hz.hx hz.hph)
    (Iv.mem_mul (Iv.mem_add Iv.mem_one hr.hps) (Iv.mem_sq hz.hf))) hr.hPM) (Iv.mem_mul hr.hps hr.hM)

theorem dxG_mem : (dxG r z).mem (Gamma1 ρ x) :=
  Iv.mem_congr (Iv.mem_sub hz.hv (Iv.mem_dbl (Iv.mem_mul hr.hps (Iv.mem_mul hz.hf hz.hfp))))
    (by rw [Gamma1_eq_vAux]; ring)

theorem drG_mem : (drG r z).mem (dGamma_rho ρ x) :=
  Iv.mem_congr (Iv.mem_neg (Iv.mem_mul hr.hdps (mem_thOf hz.hf hr.hM))) (by unfold dGamma_rho; ring)

theorem valL_mem : (valL r z).mem (lM ρ x) :=
  Iv.mem_add hr.hPM (Iv.mem_mul hr.hps (mem_thOf hz.hf hr.hM))

theorem dxL_mem : (dxL r z).mem (pstar ρ * Theta1 x) :=
  Iv.mem_mul hr.hps (mem_t1Of hz.hf hz.hfp)

theorem drL_mem : (drL r z).mem (dlM_rho ρ x) :=
  Iv.mem_mul hr.hdps (mem_thOf hz.hf hr.hM)

theorem valQ_mem (wn wd : ℕ) (hwd : 0 < wd) :
    (valQ wn wd r z).mem (Qw ((wn : ℝ) / (wd : ℝ)) ρ x) :=
  Iv.mem_congr (Iv.mem_add (Iv.mem_sub (Iv.mem_sub c54_mem (Iv.mem_divNat (Iv.mem_sq
      (Iv.mem_sub (mem_thOf hz.hf hr.hM) c52_mem)) (by norm_num : 0 < 5)))
      (wmul_mem (Iv.mem_sq (mem_ROf hz.hf hr.hal hz.hx)) wn wd hwd)) (mem_ZOf hr.hlam hz.hdd hr.hdd))
    (by rw [Qw_eq_completed_sq]; push_cast; ring)

theorem dxQ_mem (wn wd : ℕ) (hwd : 0 < wd) :
    (dxQ wn wd r z).mem (Qw1 ((wn : ℝ) / (wd : ℝ)) ρ x) :=
  Iv.mem_congr (Iv.mem_sub (Iv.mem_sub (Iv.mem_sub (mem_t1Of hz.hf hz.hfp)
      (Iv.mem_dbl (wmul_mem (Iv.mem_mul (mem_ROf hz.hf hr.hal hz.hx) (mem_R1Of hz.hfp hr.hal)) wn wd hwd)))
      (Iv.mem_mul hr.hlam hz.hph))
      (Iv.mem_divNat (Iv.mem_dbl (Iv.mem_mul (mem_thOf hz.hf hr.hM) (mem_t1Of hz.hf hz.hfp)))
        (by norm_num : 0 < 5)))
    (by unfold Qw1 Z1 C0; push_cast; ring)

theorem drQ_mem (wn wd : ℕ) (hwd : 0 < wd) :
    (drQ wn wd r z).mem (dQw_rho ((wn : ℝ) / (wd : ℝ)) ρ x) :=
  Iv.mem_congr (Iv.mem_add (Iv.mem_add (Iv.mem_dbl (wmul_mem (Iv.mem_mul (Iv.mem_mul
      (mem_ROf hz.hf hr.hal hz.hx) hr.hdal) hz.hx) wn wd hwd))
      (Iv.mem_mul hr.hdlam (Iv.mem_sub hz.hdd hr.hdd)))
      (Iv.mem_divNat (Iv.mem_dbl (Iv.mem_mul (mem_thOf hz.hf hr.hM) hr.hdM)) (by norm_num : 0 < 5)))
    (by unfold dQw_rho C0; push_cast; ring)

theorem valP_mem : (valP r z).mem (P0 ρ x - PhiM ρ / (pi0 : ℝ)) :=
  Iv.mem_congr (Iv.mem_sub (Iv.mem_add (Iv.mem_sub (Iv.mem_mul (Iv.mem_mul hr.hal hz.hx)
      (Iv.mem_sub (Iv.mem_dbl hz.hf) (Iv.mem_mul hr.hal hz.hx))) hr.hM) (mem_ZOf hr.hlam hz.hdd hr.hdd))
      (Iv.mem_divNat (Iv.mem_mulNat hr.hPM 250) (by norm_num : 0 < 3)))
    (by rw [P0_eq_cancel_F_sq]; unfold pi0; push_cast; ring)

theorem dxP_mem : (dxP r z).mem (P01 ρ x) :=
  Iv.mem_congr (Iv.mem_sub (Iv.mem_sub (mem_t1Of hz.hf hz.hfp)
      (Iv.mem_dbl (Iv.mem_mul (mem_ROf hz.hf hr.hal hz.hx) (mem_R1Of hz.hfp hr.hal))))
      (Iv.mem_mul hr.hlam hz.hph))
    (by unfold P01 Z1; ring)

theorem drP_mem : (drP r z).mem (dP_rho ρ x) :=
  Iv.mem_congr (Iv.mem_sub (Iv.mem_add (Iv.mem_dbl (Iv.mem_mul (Iv.mem_mul
      (mem_ROf hz.hf hr.hal hz.hx) hr.hdal) hz.hx)) (Iv.mem_mul hr.hdlam (Iv.mem_sub hz.hdd hr.hdd)))
      (Iv.mem_divNat (Iv.mem_mulNat hr.hdPM 250) (by norm_num : 0 < 3)))
    (by unfold dP_rho pi0; push_cast; ring)

theorem valXm_mem : (valXm r z).mem (XiMinus ρ x) :=
  Iv.mem_congr (Iv.mem_add (Iv.mem_sub (Iv.mem_sub (wmul_mem (Iv.mem_sq (Iv.mem_sub hz.hf c2522_mem))
      11 25 (by norm_num)) c2544_mem) (wmul_mem hr.hM 11 25 (by norm_num))) (Iv.mem_mul hr.hal hz.hx))
    (by rw [XiMinus_eq_completed_sq]; push_cast; ring)

theorem dxXm_mem : (dxXm r z).mem (XiMinus1 ρ x) :=
  Iv.mem_congr (Iv.mem_add (Iv.mem_mul (Iv.mem_sub (wmul_mem hz.hf 22 25 (by norm_num)) Iv.mem_one)
      hz.hfp) hr.hal)
    (by rw [XiMinus1_eq_factored]; push_cast; ring)

theorem drXm_mem : (drXm r z).mem (dXiMinus_rho ρ x) :=
  Iv.mem_congr (Iv.mem_add (Iv.mem_neg (wmul_mem hr.hdM 11 25 (by norm_num))) (Iv.mem_mul hr.hdal hz.hx))
    (by unfold dXiMinus_rho k0; push_cast; ring)

theorem valXp_mem : (valXp r z).mem (XiPlus ρ x) :=
  Iv.mem_congr (Iv.mem_sub (Iv.mem_sub (Iv.mem_sub (wmul_mem (Iv.mem_sq (Iv.mem_add hz.hf c2522_mem))
      11 25 (by norm_num)) c2544_mem) (wmul_mem hr.hM 11 25 (by norm_num))) (Iv.mem_mul hr.hal hz.hx))
    (by rw [XiPlus_eq_completed_sq]; push_cast; ring)

theorem dxXp_mem : (dxXp r z).mem (XiPlus1 ρ x) :=
  Iv.mem_congr (Iv.mem_sub (Iv.mem_mul (Iv.mem_add (wmul_mem hz.hf 22 25 (by norm_num)) Iv.mem_one)
      hz.hfp) hr.hal)
    (by rw [XiPlus1_eq_factored]; push_cast; ring)

theorem drXp_mem : (drXp r z).mem (dXiPlus_rho ρ x) :=
  Iv.mem_congr (Iv.mem_sub (Iv.mem_neg (wmul_mem hr.hdM 11 25 (by norm_num))) (Iv.mem_mul hr.hdal hz.hx))
    (by unfold dXiPlus_rho k0; push_cast; ring)

theorem valQxx_mem (wn wd : ℕ) (hwd : 0 < wd) :
    (valQxx wn wd r z).mem (Qw2 ((wn : ℝ) / (wd : ℝ)) ρ x) := by
  have hfpp := mem_ddFOf hz.hppp hz.hfp
  have ht2 : (add (dbl z.pp) (dbl (mul z.f (ddFOf z.ppp z.fp)))).mem (Theta2 x) :=
    Iv.mem_congr (Iv.mem_add (Iv.mem_dbl hz.hpp) (Iv.mem_dbl (Iv.mem_mul hz.hf hfpp)))
      (by unfold Theta2; ring)
  exact Iv.mem_congr (Iv.mem_sub (Iv.mem_sub (Iv.mem_sub ht2 (Iv.mem_dbl (wmul_mem (Iv.mem_add
      (Iv.mem_sq (mem_R1Of hz.hfp hr.hal)) (Iv.mem_mul (mem_ROf hz.hf hr.hal hz.hx) hfpp)) wn wd hwd)))
      (Iv.mem_mul hr.hlam hz.hpp))
      (Iv.mem_divNat (Iv.mem_dbl (Iv.mem_add (Iv.mem_sq (mem_t1Of hz.hf hz.hfp))
        (Iv.mem_mul (mem_thOf hz.hf hr.hM) ht2))) (by norm_num : 0 < 5)))
    (by unfold Qw2 Z2 C0; push_cast; ring)

end kinds

/-! ## Coverage by bisection -/

theorem pdOf_n (t : JT) (n : ℕ) : (pdOf t n).n = n := rfl

theorem bis_sound {t : JT} (ht : TabOK t) {test : PD → PD → PD → Bool} {P : ℝ → Prop}
    (htest : ∀ a m b : PD, a.Sound → m.Sound → b.Sound → a.n ≤ m.n → m.n ≤ b.n →
      test a m b = true → ∀ x ∈ Icc (xr a.n) (xr b.n), P x) :
    ∀ (n : ℕ) (a b : PD), a.Sound → b.Sound → a.n ≤ b.n → bis t test n a b = true →
      ∀ x ∈ Icc (xr a.n) (xr b.n), P x := by
  intro n
  induction n with
  | zero => intro a b _ _ _ h; simp [bis] at h
  | succ n ih =>
    intro a b ha hb hab h x hx
    have e : Nat.div (Nat.add a.n b.n) 2 = (a.n + b.n) / 2 := rfl
    have hmn : (a.n + b.n) / 2 < S := lt_of_le_of_lt (by omega) hb.hlt
    have hm := pdOf_sound ht hmn
    have ham : a.n ≤ (pdOf t ((a.n + b.n) / 2)).n := by rw [pdOf_n]; omega
    have hmb : (pdOf t ((a.n + b.n) / 2)).n ≤ b.n := by rw [pdOf_n]; omega
    simp only [bis, Bool.or_eq_true, Bool.and_eq_true, e] at h
    rcases h with h | ⟨h1, h2⟩
    · exact htest a _ b ha hm hb ham hmb h x hx
    · rcases le_total x (xr (pdOf t ((a.n + b.n) / 2)).n) with hxm | hxm
      · exact ih a _ ha hm ham h1 x ⟨hx.1, hxm⟩
      · exact ih _ b hm hb hmb h2 x ⟨hxm, hx.2⟩

theorem bisT_sound {t : JT} (ht : TabOK t) {testT : PD → Bool} {test : PD → PD → PD → Bool}
    {P : ℝ → Prop} (htestT : ∀ a : PD, a.Sound → testT a = true → ∀ x ∈ Ico (xr a.n) 1, P x)
    (htest : ∀ a m b : PD, a.Sound → m.Sound → b.Sound → a.n ≤ m.n → m.n ≤ b.n →
      test a m b = true → ∀ x ∈ Icc (xr a.n) (xr b.n), P x) :
    ∀ (n : ℕ) (a : PD), a.Sound → bisT t testT test n a = true → ∀ x ∈ Ico (xr a.n) 1, P x := by
  intro n
  induction n with
  | zero => intro a _ h; simp [bisT] at h
  | succ n ih =>
    intro a ha h x hx
    have e : Nat.div (Nat.add a.n S) 2 = (a.n + S) / 2 := rfl
    have hlt := ha.hlt
    have hmn : (a.n + S) / 2 < S := by omega
    have hm := pdOf_sound ht hmn
    have ham : a.n ≤ (pdOf t ((a.n + S) / 2)).n := by rw [pdOf_n]; omega
    simp only [bisT, Bool.or_eq_true, Bool.and_eq_true, e] at h
    rcases h with h | ⟨h1, h2⟩
    · exact htestT a ha h x hx
    · rcases le_total x (xr (pdOf t ((a.n + S) / 2)).n) with hxm | hxm
      · exact bis_sound ht htest n a _ ha hm ham h1 x ⟨hx.1, hxm⟩
      · exact ih _ hm h2 x ⟨hxm, hx.2⟩

/-! ## The leaf tests -/

section tests

variable {cm cr : RD} {dR : Iv} {ra rb ρm : ℝ}
  (hcell : Icc ra rb ⊆ Ioo (0 : ℝ) 1) (hρm : ρm ∈ Icc ra rb) (hcm : cm.Sound ρm)
  (hcr : ∀ ρ ∈ Icc ra rb, cr.Sound ρ) (hdR : ∀ ρ ∈ Icc ra rb, dR.mem (ρ - ρm))
include hcell hρm hcm hcr hdR

theorem testTPl_sound {a m b : PD} (ha : a.Sound) (hm : m.Sound) (hb : b.Sound) (ham : a.n ≤ m.n)
    (hmb : m.n ≤ b.n) (h : testTPl cm cr dR a m b = true) :
    ∀ ρ ∈ Icc ra rb, ∀ y ∈ Icc (xr a.n) (xr b.n), 0 < Gamma ρ y ∨ lM ρ y < 0 := by
  intro ρ hρ y hy
  simp only [testTPl, Bool.or_eq_true] at h
  rcases h with h | h
  · exact Or.inr ((vt_sound (f := lM) (fx := fun ρ y => pstar ρ * Theta1 y) (fr := dlM_rho)
      valL_mem dxL_mem drL_mem (fun ρ y hy => hasDerivAt_lM ρ hy) (fun ρ y hρ => hasDerivAt_lM_rho hρ y)
      hcell hρm hcm hcr hdR ha hm hb ham hmb h ρ hρ y hy).2 rfl)
  · exact Or.inl ((vt_sound (f := Gamma) (fx := Gamma1) (fr := dGamma_rho)
      valG_mem dxG_mem drG_mem (fun ρ y hy => hasDerivAt_Gamma ρ hy)
      (fun ρ y hρ => hasDerivAt_Gamma_rho hρ y)
      hcell hρm hcm hcr hdR ha hm hb ham hmb h ρ hρ y hy).1 rfl)

theorem testQ_sound (wn wd : ℕ) (hwd : 0 < wd) {a m b : PD} (ha : a.Sound) (hm : m.Sound) (hb : b.Sound)
    (ham : a.n ≤ m.n) (hmb : m.n ≤ b.n) (h : testQ wn wd cm cr dR a m b = true) :
    ∀ ρ ∈ Icc ra rb, ∀ x ∈ Icc (xr a.n) (xr b.n), 0 < Qw ((wn : ℝ) / (wd : ℝ)) ρ x := by
  intro ρ hρ x hx
  exact (vt_sound (f := Qw ((wn : ℝ) / (wd : ℝ))) (fx := Qw1 ((wn : ℝ) / (wd : ℝ)))
    (fr := dQw_rho ((wn : ℝ) / (wd : ℝ)))
    (fun r z ρ x hr hz => valQ_mem r z ρ x hr hz wn wd hwd)
    (fun r z ρ x hr hz => dxQ_mem r z ρ x hr hz wn wd hwd)
    (fun r z ρ x hr hz => drQ_mem r z ρ x hr hz wn wd hwd)
    (fun ρ x hx => hasDerivAt_Qw _ ρ hx) (fun ρ x hρ => hasDerivAt_Qw_rho _ hρ x)
    hcell hρm hcm hcr hdR ha hm hb ham hmb h ρ hρ x hx).1 rfl

theorem testQT_sound (wn wd : ℕ) (hwd : 0 < wd) {fs : Iv} (hfs : fs.mem Fsup) {a : PD} (ha : a.Sound)
    (h : vtT (valQ wn wd) (drQ wn wd) true cm cr dR fs a = true) :
    ∀ ρ ∈ Icc ra rb, ∀ x ∈ Ico (xr a.n) 1, 0 < Qw ((wn : ℝ) / (wd : ℝ)) ρ x := by
  intro ρ hρ x hx
  exact (vtT_sound (f := Qw ((wn : ℝ) / (wd : ℝ))) (fr := dQw_rho ((wn : ℝ) / (wd : ℝ)))
    (fun r z ρ x hr hz => valQ_mem r z ρ x hr hz wn wd hwd)
    (fun r z ρ x hr hz => drQ_mem r z ρ x hr hz wn wd hwd)
    (fun ρ x hρ => hasDerivAt_Qw_rho _ hρ x)
    hcell hρm hcm hcr hdR hfs ha h ρ hρ x hx).1 rfl

theorem testP_sound {a m b : PD} (ha : a.Sound) (hm : m.Sound) (hb : b.Sound)
    (ham : a.n ≤ m.n) (hmb : m.n ≤ b.n) (h : vt valP dxP drP true cm cr dR a m b = true) :
    ∀ ρ ∈ Icc ra rb, ∀ x ∈ Icc (xr a.n) (xr b.n), 0 < P0 ρ x - PhiM ρ / (pi0 : ℝ) := by
  intro ρ hρ x hx
  exact (vt_sound (f := fun ρ x => P0 ρ x - PhiM ρ / (pi0 : ℝ)) (fx := P01) (fr := dP_rho)
    valP_mem dxP_mem drP_mem (fun ρ x hx => (hasDerivAt_P0 ρ hx).sub_const _)
    (fun ρ x hρ => hasDerivAt_P_rho hρ x)
    hcell hρm hcm hcr hdR ha hm hb ham hmb h ρ hρ x hx).1 rfl

theorem testPT_sound {fs : Iv} (hfs : fs.mem Fsup) {a : PD} (ha : a.Sound)
    (h : vtT valP drP true cm cr dR fs a = true) :
    ∀ ρ ∈ Icc ra rb, ∀ x ∈ Ico (xr a.n) 1, 0 < P0 ρ x - PhiM ρ / (pi0 : ℝ) := by
  intro ρ hρ x hx
  exact (vtT_sound (f := fun ρ x => P0 ρ x - PhiM ρ / (pi0 : ℝ)) (fr := dP_rho)
    valP_mem drP_mem (fun ρ x hρ => hasDerivAt_P_rho hρ x)
    hcell hρm hcm hcr hdR hfs ha h ρ hρ x hx).1 rfl

theorem testKA_sound (pos : Bool) {a m b : PD} (ha : a.Sound) (hm : m.Sound) (hb : b.Sound)
    (ham : a.n ≤ m.n) (hmb : m.n ≤ b.n) (h : testKA pos cm cr dR a m b = true) :
    ∀ ρ ∈ Icc ra rb, ∀ x ∈ Icc (xr a.n) (xr b.n), SignOK pos (XiMinus ρ x) ∧ SignOK pos (XiPlus ρ x) := by
  intro ρ hρ x hx
  simp only [testKA, Bool.and_eq_true] at h
  exact ⟨vt_sound (f := XiMinus) (fx := XiMinus1) (fr := dXiMinus_rho) valXm_mem dxXm_mem drXm_mem
      (fun ρ x hx => hasDerivAt_XiMinus ρ hx) (fun ρ x hρ => hasDerivAt_XiMinus_rho hρ x)
      hcell hρm hcm hcr hdR ha hm hb ham hmb h.1 ρ hρ x hx,
    vt_sound (f := XiPlus) (fx := XiPlus1) (fr := dXiPlus_rho) valXp_mem dxXp_mem drXp_mem
      (fun ρ x hx => hasDerivAt_XiPlus ρ hx) (fun ρ x hρ => hasDerivAt_XiPlus_rho hρ x)
      hcell hρm hcm hcr hdR ha hm hb ham hmb h.2 ρ hρ x hx⟩

theorem testKAT_sound {fs : Iv} (hfs : fs.mem Fsup) {a : PD} (ha : a.Sound)
    (h : (vtT valXm drXm true cm cr dR fs a && vtT valXp drXp true cm cr dR fs a) = true) :
    ∀ ρ ∈ Icc ra rb, ∀ x ∈ Ico (xr a.n) 1, 0 < XiMinus ρ x ∧ 0 < XiPlus ρ x := by
  intro ρ hρ x hx
  simp only [Bool.and_eq_true] at h
  exact ⟨(vtT_sound (f := XiMinus) (fr := dXiMinus_rho) valXm_mem drXm_mem
      (fun ρ x hρ => hasDerivAt_XiMinus_rho hρ x) hcell hρm hcm hcr hdR hfs ha h.1 ρ hρ x hx).1 rfl,
    (vtT_sound (f := XiPlus) (fr := dXiPlus_rho) valXp_mem drXp_mem
      (fun ρ x hρ => hasDerivAt_XiPlus_rho hρ x) hcell hρm hcm hcr hdR hfs ha h.2 ρ hρ x hx).1 rfl⟩

end tests

theorem testQxx_sound {cr : RD} {ra rb : ℝ} (hcr : ∀ ρ ∈ Icc ra rb, cr.Sound ρ) {a m b : PD}
    (ha : a.Sound) (hb : b.Sound) (h : testQxx cr a m b = true) :
    ∀ ρ ∈ Icc ra rb, ∀ x ∈ Icc (xr a.n) (xr b.n), 0 < Qw2 (((7 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) ρ x :=
  fun ρ hρ x hx => Iv.pos_of_posB h
    (valQxx_mem cr _ ρ x (hcr ρ hρ) (boxXD_sound ha hb hx) 7 5 (by norm_num))

theorem testKAd_sound {cr : RD} {ra rb : ℝ} (hcr : ∀ ρ ∈ Icc ra rb, cr.Sound ρ) {a m b : PD}
    (ha : a.Sound) (hb : b.Sound) (h : testKAd cr a m b = true) :
    ∀ ρ ∈ Icc ra rb, ∀ x ∈ Icc (xr a.n) (xr b.n), 0 < XiMinus1 ρ x ∧ 0 < XiPlus1 ρ x := by
  intro ρ hρ x hx
  simp only [testKAd, Bool.and_eq_true] at h
  exact ⟨Iv.pos_of_posB h.1 (dxXm_mem cr _ ρ x (hcr ρ hρ) (boxXD_sound ha hb hx)),
    Iv.pos_of_posB h.2 (dxXp_mem cr _ ρ x (hcr ρ hρ) (boxXD_sound ha hb hx))⟩

theorem testGxx_sound {cr : RD} {ra rb : ℝ} (hcr : ∀ ρ ∈ Icc ra rb, cr.Sound ρ)
    (hps0 : ∀ ρ ∈ Icc ra rb, 0 ≤ pstar ρ) {a m b : PD} (ha : a.Sound) (hb : b.Sound)
    (h : testGxx cr a m b = true) :
    ∀ ρ ∈ Icc ra rb, ∀ y ∈ Icc (xr a.n) (xr b.n), 0 < Gamma2 ρ y := by
  intro ρ hρ y hy
  simp only [testGxx, Bool.and_eq_true] at h
  obtain ⟨⟨hok, hU⟩, hV⟩ := h
  have hpsH : (cst cr.ps.hi cr.ps.hi).mem ((cr.ps.hi : ℝ) / S) := Iv.mem_cst le_rfl le_rfl
  have hps : pstar ρ ≤ (cr.ps.hi : ℝ) / S := ((hcr ρ hρ).hps hok).2
  have hUm := Iv.mem_sub ha.hu (Iv.mem_mul hpsH hb.hf)
  simp only [nonnegB, Bool.and_eq_true, ile_iff] at hU
  have hu0 : 0 ≤ ((sub a.u (mul (cst cr.ps.hi cr.ps.hi) b.f)).lo : ℝ) / S :=
    div_nonneg (by exact_mod_cast hU.2) S_pos.le
  have hu := (hUm hU.1).1
  have hVm := Iv.mem_sub (Iv.mem_mul (Iv.mem_mul ha.hppp (Iv.mem_inv hb.hfp))
    (Iv.mem_cst le_rfl le_rfl : (cst (sub a.u (mul (cst cr.ps.hi cr.ps.hi) b.f)).lo
      (sub a.u (mul (cst cr.ps.hi cr.ps.hi) b.f)).lo).mem
      (((sub a.u (mul (cst cr.ps.hi cr.ps.hi) b.f)).lo : ℝ) / S)))
    (Iv.mem_dbl (Iv.mem_mul hpsH hb.hpp))
  have hpos := Iv.pos_of_posB hV hVm
  have key := Gamma2_lower_bound_on_Icc (xr_nonneg _) (xr_lt_one hb.hlt) hy (hps0 ρ hρ) hps hu0 hu
  have e : ddphi (xr a.n) / dF (xr b.n) * (((sub a.u (mul (cst cr.ps.hi cr.ps.hi) b.f)).lo : ℝ) / S) -
      2 * ((cr.ps.hi : ℝ) / S) * dphi (xr b.n) =
      ddphi (xr a.n) * (dF (xr b.n))⁻¹ * (((sub a.u (mul (cst cr.ps.hi cr.ps.hi) b.f)).lo : ℝ) / S) -
      2 * ((cr.ps.hi : ℝ) / S * dphi (xr b.n)) := by ring
  linarith

/-! ## Scalar items -/

theorem c2_mem : c2.mem 2 := Iv.mem_congr (Iv.mem_pt 36893488147419103232) (by norm_num [S])
theorem c3_mem : c3.mem 3 := Iv.mem_congr (Iv.mem_pt 55340232221128654848) (by norm_num [S])
theorem c4_mem : c4.mem 4 := Iv.mem_congr (Iv.mem_pt 73786976294838206464) (by norm_num [S])

theorem scalarOK_sound {cr : RD} {fs : Iv} {y1a y1b : PD} {ra rb : ℝ}
    (hcr : ∀ ρ ∈ Icc ra rb, cr.Sound ρ) (hfs : fs.mem Fsup) (hya : y1a.Sound) (hyb : y1b.Sound)
    (hy1a : xr y1a.n ≤ 199 / 200) (hy1b : 199 / 200 ≤ xr y1b.n) (h : scalarOK cr fs y1a y1b = true) :
    ∀ ρ ∈ Icc ra rb, 0 < pstar ρ ∧ pstar ρ < 1 ∧ 0 < PhiM ρ ∧ 0 < qlo ρ ∧ t1 ρ + t2 ρ < 2 ∧
      0 < (199 / 200 : ℝ) * phi (199 / 200) - (1 + pstar ρ) * Fsup ^ 2 - PhiM ρ + pstar ρ * M ρ := by
  intro ρ hρ
  have hr := hcr ρ hρ
  simp only [scalarOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have hq : (sub cr.M cr.PM).mem (qlo ρ) := Iv.mem_sub hr.hM hr.hPM
  refine ⟨Iv.pos_of_posB h1 hr.hps, ?_, Iv.pos_of_posB h3 hr.hPM, Iv.pos_of_posB h4 hq, ?_, ?_⟩
  · have := Iv.pos_of_posB h2 (Iv.mem_sub Iv.mem_one hr.hps); linarith
  · have hmu : (wmul 11 25 (Iv.sqrt (mul cr.PM (inv (divNat (sub cr.M cr.PM) 5))))).mem (mubar ρ) :=
      Iv.mem_congr (wmul_mem (Iv.mem_sqrt (Iv.mem_mul hr.hPM (Iv.mem_inv (Iv.mem_divNat hq
        (by norm_num : 0 < 5))))) 11 25 (by norm_num))
        (by unfold mubar k0 C0; push_cast; congr 1; congr 1; ring)
    have hcb0 := Iv.mem_add (Iv.mem_dbl (Iv.mem_sqrt c3_mem)) (Iv.mem_dbl hmu)
    have hcb : _ := Iv.mem_divNat (Iv.mem_add hcb0 (Iv.mem_sqrt (Iv.mem_add (Iv.mem_sq hcb0) c4_mem)))
      (by norm_num : 0 < 2)
    have ht1 := Iv.mem_mul hr.hps (Iv.mem_inv (Iv.mem_divNat (Iv.mem_mul (Iv.mem_add Iv.mem_one hr.hps) hq)
      (by norm_num : 0 < 5)))
    have ht2 := Iv.mem_mul (Iv.mem_mul hr.hps (Iv.mem_sq hcb)) (Iv.mem_inv (Iv.mem_sub Iv.mem_one hr.hps))
    have := Iv.pos_of_posB h5 (Iv.mem_sub c2_mem (Iv.mem_add ht1 ht2))
    have e1 : t1 ρ = pstar ρ * ((1 + pstar ρ) * qlo ρ / ((5 : ℕ) : ℝ))⁻¹ := by
      unfold t1 C0; push_cast; field_simp
    have e2 : t2 ρ = pstar ρ * ((cbar0 ρ + Real.sqrt (cbar0 ρ ^ 2 + 4)) / ((2 : ℕ) : ℝ)) ^ 2 *
        (1 - pstar ρ)⁻¹ := by
      unfold t2 cbar; push_cast; ring
    have e3 : cbar0 ρ = 2 * Real.sqrt 3 + 2 * mubar ρ := rfl
    rw [e1, e2, e3]; linarith
  · have hK : (hullUp y1a.k y1b.k).mem ((199 / 200 : ℝ) * phi (199 / 200)) :=
      Iv.mem_hullUp hya.hk hyb.hk
        (mul_phi_monoOn (xr_mem_Ico hya.hlt) ⟨by norm_num, by norm_num⟩ hy1a)
        (mul_phi_monoOn ⟨by norm_num, by norm_num⟩ (xr_mem_Ico hyb.hlt) hy1b)
    exact Iv.pos_of_posB h6 (Iv.mem_add (Iv.mem_sub (Iv.mem_sub hK (Iv.mem_mul (Iv.mem_add Iv.mem_one hr.hps)
      (Iv.mem_sq hfs))) hr.hPM) (Iv.mem_mul hr.hps hr.hM))

/-! ## Rational endpoints -/

theorem xr_flS_le (p q : ℕ) (hq : 0 < q) : xr (flS p q) ≤ (p : ℝ) / q := by
  have h : p * S / q * q ≤ p * S := Nat.div_mul_le_self _ _
  show (((p * S / q : ℕ) : ℝ)) / S ≤ (p : ℝ) / q
  rw [div_le_div_iff₀ S_pos (by exact_mod_cast hq)]
  exact_mod_cast h

theorem le_xr_ceS (p q : ℕ) (hq : 0 < q) : (p : ℝ) / q ≤ xr (ceS p q) := by
  have h1 := Nat.lt_div_mul_add (a := p * S + (q - 1)) hq
  have h2 : p * S ≤ (p * S + (q - 1)) / q * q := by
    generalize (p * S + (q - 1)) / q * q = X at h1; omega
  show (p : ℝ) / q ≤ (((p * S + (q - 1)) / q : ℕ) : ℝ) / S
  rw [div_le_div_iff₀ (by exact_mod_cast hq) S_pos]
  exact_mod_cast h2

theorem flS_eq (p q : ℕ) : flS p q = p * S / q := rfl

theorem ceS_eq (p q : ℕ) : ceS p q = (p * S + (q - 1)) / q := rfl

theorem contBreak_real (m : ℕ) : ((contBreak m : ℚ) : ℝ) = ((6400 + 29 * m : ℕ) : ℝ) / ((25600 : ℕ) : ℝ) := by
  unfold contBreak; push_cast; ring

/-! ## The cell theorem -/

theorem checkCell_sound {t : JT} (ht : TabOK t) {m1 m2 : ℕ} (h12 : m1 < m2) (h2 : m2 ≤ 256)
    (h : checkCell t m1 m2 = true) :
    ∀ ρ ∈ Icc ((contBreak m1 : ℚ) : ℝ) ((contBreak m2 : ℚ) : ℝ),
      CertAt ((contBreak m1 : ℚ) : ℝ) ((contBreak m2 : ℚ) : ℝ) ρ := by
  intro ρ hρ
  -- the integer grid points
  have hS : (S : ℕ) = 18446744073709551616 := rfl
  have q0 : (0 : ℕ) < 25600 := by norm_num
  set rlo := flS (6400 + 29 * m1) 25600 with hrlo
  set rhi := ceS (6400 + 29 * m2) 25600 with hrhi
  set rm := (rlo + rhi) / 2 with hrm
  set bL := flS (5888 + 29 * m1) 25600 with hbL
  set bH := ceS (5888 + 29 * m1) 25600 with hbH
  set cL := flS (6912 + 29 * m2) 25600 with hcL
  set cH := ceS (6912 + 29 * m2) 25600 with hcH
  set xL := flS 23 25 with hxL
  set xH := ceS 23 25 with hxH
  set yL := flS 199 200 with hyL
  set yH := ceS 199 200 with hyH
  -- integer facts
  have hrlo_pos : 0 < rlo := by rw [hrlo, flS_eq, hS]; omega
  have hrlo_rhi : rlo ≤ rhi := by rw [hrlo, hrhi, flS_eq, ceS_eq, hS]; omega
  have hrhi_lt : rhi < S := by rw [hrhi, ceS_eq, hS]; omega
  have hbL_bH : bL ≤ bH := by rw [hbL, hbH, flS_eq, ceS_eq, hS]; omega
  have hbH_lt : bH < S := by rw [hbH, ceS_eq, hS]; omega
  have hbL_yH : bL ≤ yH := by rw [hbL, hyH, flS_eq, ceS_eq, hS]; omega
  have hyH_lt : yH < S := by rw [hyH, ceS_eq, hS]; omega
  have hyL_lt : yL < S := by rw [hyL, flS_eq, hS]; omega
  have hbL_cH : bL ≤ cH := by rw [hbL, hcH, flS_eq, ceS_eq, hS]; omega
  have hcH_lt : cH < S := by rw [hcH, ceS_eq, hS]; omega
  have hcL_xH : cL ≤ xH := by rw [hcL, hxH, flS_eq, ceS_eq, hS]; omega
  have hxH_lt : xH < S := by rw [hxH, ceS_eq, hS]; omega
  have hxL_lt : xL < S := by rw [hxL, flS_eq, hS]; omega
  have hcL_lt : cL < S := by rw [hcL, flS_eq, hS]; omega
  have hbL_lt : bL < S := lt_of_le_of_lt hbL_bH hbH_lt
  have hrlo_lt : rlo < S := lt_of_le_of_lt hrlo_rhi hrhi_lt
  have hrm_lt : rm < S := by omega
  have hrm_pos : 0 < rm := by omega
  -- real facts
  have ra_le : xr rlo ≤ ((contBreak m1 : ℚ) : ℝ) := by rw [contBreak_real]; exact xr_flS_le _ _ q0
  have le_rb : ((contBreak m2 : ℚ) : ℝ) ≤ xr rhi := by rw [contBreak_real]; exact le_xr_ceS _ _ q0
  have hρc : ρ ∈ Icc (xr rlo) (xr rhi) := ⟨ra_le.trans hρ.1, hρ.2.trans le_rb⟩
  have hcell : Icc (xr rlo) (xr rhi) ⊆ Ioo (0 : ℝ) 1 := fun z hz =>
    ⟨lt_of_lt_of_le (xr_pos hrlo_pos) hz.1, lt_of_le_of_lt hz.2 (xr_lt_one hrhi_lt)⟩
  have hρm : xr rm ∈ Icc (xr rlo) (xr rhi) := ⟨xr_le_xr (by omega), xr_le_xr (by omega)⟩
  have hb_eq : ((contBreak m1 : ℚ) : ℝ) - (etaCont : ℝ) = ((5888 + 29 * m1 : ℕ) : ℝ) / ((25600 : ℕ) : ℝ) := by
    unfold contBreak etaCont; push_cast; ring
  have hc_eq : ((contBreak m2 : ℚ) : ℝ) + (etaCont : ℝ) = ((6912 + 29 * m2 : ℕ) : ℝ) / ((25600 : ℕ) : ℝ) := by
    unfold contBreak etaCont; push_cast; ring
  have hbL_le : xr bL ≤ ((contBreak m1 : ℚ) : ℝ) - (etaCont : ℝ) := by rw [hb_eq]; exact xr_flS_le _ _ q0
  have hbH_ge : ((contBreak m1 : ℚ) : ℝ) - (etaCont : ℝ) ≤ xr bH := by rw [hb_eq]; exact le_xr_ceS _ _ q0
  have hcL_le : xr cL ≤ ((contBreak m2 : ℚ) : ℝ) + (etaCont : ℝ) := by rw [hc_eq]; exact xr_flS_le _ _ q0
  have hcH_ge : ((contBreak m2 : ℚ) : ℝ) + (etaCont : ℝ) ≤ xr cH := by rw [hc_eq]; exact le_xr_ceS _ _ q0
  have hxs : (xstar : ℝ) = ((23 : ℕ) : ℝ) / ((25 : ℕ) : ℝ) := by unfold xstar; push_cast; ring
  have hy1 : (y1Cont : ℝ) = ((199 : ℕ) : ℝ) / ((200 : ℕ) : ℝ) := by unfold y1Cont; push_cast; ring
  have hxL_le : xr xL ≤ (xstar : ℝ) := by rw [hxs]; exact xr_flS_le _ _ (by norm_num)
  have hxH_ge : (xstar : ℝ) ≤ xr xH := by rw [hxs]; exact le_xr_ceS _ _ (by norm_num)
  have hyL_le : xr yL ≤ 199 / 200 := by
    have := xr_flS_le 199 200 (by norm_num); norm_num at this ⊢; exact this
  have hyH_ge : (199 / 200 : ℝ) ≤ xr yH := by
    have := le_xr_ceS 199 200 (by norm_num); norm_num at this ⊢; exact this
  -- the certificate data
  have hpa := pdOf_sound ht hrlo_lt
  have hpb := pdOf_sound ht hrhi_lt
  have hpm := pdOf_sound ht hrm_lt
  have hcm : (centerRD (pdOf t rm)).Sound (xr rm) := centerRD_sound hpm hrm_pos
  have hdR : ∀ z ∈ Icc (xr rlo) (xr rhi),
      (cst (Int.subNatNat rlo rm) (Int.subNatNat rhi rm)).mem (z - xr rm) := fun z hz => mem_shift_mid hz
  have hcr := refine_sound hcell (fun z hz => cellRD_sound hpa hpb hrlo_pos hz) hρm hcm hdR
  have hfs := mem_FsupI ht
  have hp0 := pdOf_sound ht (n := 0) (by rw [hS]; norm_num)
  have hpbL := pdOf_sound ht hbL_lt
  have hpbH := pdOf_sound ht hbH_lt
  have hpcL := pdOf_sound ht hcL_lt
  have hpcH := pdOf_sound ht hcH_lt
  have hpxL := pdOf_sound ht hxL_lt
  have hpxH := pdOf_sound ht hxH_lt
  have hpyL := pdOf_sound ht hyL_lt
  have hpyH := pdOf_sound ht hyH_lt
  -- unpack the checker
  simp only [checkCell, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsc, hGxx⟩, hTPl⟩, hV1⟩, hQxx⟩, hQl⟩, hQm⟩, hQt⟩, hKAd⟩, hKAl⟩, hKAr⟩ := h
  have hscal := scalarOK_sound hcr hfs hpyL hpyH hyL_le hyH_ge hsc
  have hps0 : ∀ z ∈ Icc (xr rlo) (xr rhi), 0 ≤ pstar z := fun z hz => (hscal z hz).1.le
  obtain ⟨hps, hps1, hPM, hqlo, habs, htail⟩ := hscal ρ hρc
  have hxr0 : xr 0 = 0 := by simp [xr]
  have hw7 : (wMain : ℝ) = ((7 : ℕ) : ℝ) / ((5 : ℕ) : ℝ) := by unfold wMain; push_cast; ring
  have hw21 : (wTail : ℝ) = ((21 : ℕ) : ℝ) / ((500 : ℕ) : ℝ) := by unfold wTail; push_cast; ring
  -- the bisection results
  have rGxx := bis_sound ht (P := fun y => ∀ z ∈ Icc (xr rlo) (xr rhi), 0 < Gamma2 z y)
    (fun a m b ha hm hb ham hmb htst y hy z hz => testGxx_sound hcr hps0 ha hb htst z hz y hy)
    depth _ _ hpbL hpyH hbL_yH hGxx
  have rTPl := bis_sound ht (P := fun y => ∀ z ∈ Icc (xr rlo) (xr rhi), 0 < Gamma z y ∨ lM z y < 0)
    (fun a m b ha hm hb ham hmb htst y hy z hz =>
      testTPl_sound hcell hρm hcm hcr hdR ha hm hb ham hmb htst z hz y hy)
    depth _ _ hp0 hpbH (Nat.zero_le _) hTPl
  have rV1 := bisT_sound ht (P := fun x => ∀ z ∈ Icc (xr rlo) (xr rhi), 0 < P0 z x - PhiM z / (pi0 : ℝ))
    (fun a ha htst x hx z hz => testPT_sound hcell hρm hcm hcr hdR hfs ha htst z hz x hx)
    (fun a m b ha hm hb ham hmb htst x hx z hz =>
      testP_sound hcell hρm hcm hcr hdR ha hm hb ham hmb htst z hz x hx)
    depth _ hpxL hV1
  have rQxx := bis_sound ht
    (P := fun x => ∀ z ∈ Icc (xr rlo) (xr rhi), 0 < Qw2 (((7 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) z x)
    (fun a m b ha hm hb ham hmb htst x hx z hz => testQxx_sound hcr ha hb htst z hz x hx)
    depth _ _ hpbL hpcH hbL_cH hQxx
  have rQl := bis_sound ht
    (P := fun x => ∀ z ∈ Icc (xr rlo) (xr rhi), 0 < Qw (((7 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) z x)
    (fun a m b ha hm hb ham hmb htst x hx z hz =>
      testQ_sound hcell hρm hcm hcr hdR 7 5 (by norm_num) ha hm hb ham hmb htst z hz x hx)
    depth _ _ hp0 hpbH (Nat.zero_le _) hQl
  have rQm := bis_sound ht
    (P := fun x => ∀ z ∈ Icc (xr rlo) (xr rhi), 0 < Qw (((7 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) z x)
    (fun a m b ha hm hb ham hmb htst x hx z hz =>
      testQ_sound hcell hρm hcm hcr hdR 7 5 (by norm_num) ha hm hb ham hmb htst z hz x hx)
    depth _ _ hpcL hpxH hcL_xH hQm
  have rQt := bisT_sound ht
    (P := fun x => ∀ z ∈ Icc (xr rlo) (xr rhi), 0 < Qw (((21 : ℕ) : ℝ) / ((500 : ℕ) : ℝ)) z x)
    (fun a ha htst x hx z hz => testQT_sound hcell hρm hcm hcr hdR 21 500 (by norm_num) hfs ha htst z hz x hx)
    (fun a m b ha hm hb ham hmb htst x hx z hz =>
      testQ_sound hcell hρm hcm hcr hdR 21 500 (by norm_num) ha hm hb ham hmb htst z hz x hx)
    depth _ hpxL hQt
  have rKAd := bis_sound ht
    (P := fun x => ∀ z ∈ Icc (xr rlo) (xr rhi), 0 < XiMinus1 z x ∧ 0 < XiPlus1 z x)
    (fun a m b ha hm hb ham hmb htst x hx z hz => testKAd_sound hcr ha hb htst z hz x hx)
    depth _ _ hpbL hpcH hbL_cH hKAd
  have rKAl := bis_sound ht
    (P := fun x => ∀ z ∈ Icc (xr rlo) (xr rhi), SignOK false (XiMinus z x) ∧ SignOK false (XiPlus z x))
    (fun a m b ha hm hb ham hmb htst x hx z hz =>
      testKA_sound hcell hρm hcm hcr hdR false ha hm hb ham hmb htst z hz x hx)
    depth _ _ hp0 hpbH (Nat.zero_le _) hKAl
  have rKAr := bisT_sound ht (P := fun x => ∀ z ∈ Icc (xr rlo) (xr rhi), 0 < XiMinus z x ∧ 0 < XiPlus z x)
    (fun a ha htst x hx z hz => testKAT_sound hcell hρm hcm hcr hdR hfs ha htst z hz x hx)
    (fun a m b ha hm hb ham hmb htst x hx z hz =>
      let hh := testKA_sound hcell hρm hcm hcr hdR true ha hm hb ham hmb htst z hz x hx
      ⟨hh.1.1 rfl, hh.2.1 rfl⟩)
    depth _ hpcL hKAr
  -- assemble
  have e0 : xr (pdOf t 0).n = 0 := hxr0
  refine ⟨hps, hps1, hPM, hqlo, habs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    exact rGxx y ⟨hbL_le.trans hy.1, hy.2.trans (by rw [hy1]; norm_num; exact hyH_ge)⟩ ρ hρc
  · intro y hy
    exact rTPl y ⟨by rw [e0]; exact hy.1, hy.2.trans hbH_ge⟩ ρ hρc
  · rw [show (y1Cont : ℝ) = 199 / 200 by unfold y1Cont; push_cast; ring]; exact htail
  · intro x hx
    have := rV1 x ⟨hxL_le.trans hx.1, hx.2⟩ ρ hρc
    linarith
  · intro x hx
    rw [hw7]; exact rQxx x ⟨hbL_le.trans hx.1, hx.2.trans hcH_ge⟩ ρ hρc
  · intro x hx
    rw [hw7]; exact rQl x ⟨by rw [e0]; exact hx.1, hx.2.trans hbH_ge⟩ ρ hρc
  · intro x hx
    rw [hw7]; exact rQm x ⟨hcL_le.trans hx.1, hx.2.trans hxH_ge⟩ ρ hρc
  · intro x hx
    rw [hw21]; exact rQt x ⟨hxL_le.trans hx.1, hx.2⟩ ρ hρc
  · intro x hx
    exact (rKAd x ⟨hbL_le.trans hx.1, hx.2.trans hcH_ge⟩ ρ hρc).1
  · intro x hx
    exact (rKAd x ⟨hbL_le.trans hx.1, hx.2.trans hcH_ge⟩ ρ hρc).2
  · intro x hx
    exact (rKAl x ⟨by rw [e0]; exact hx.1, hx.2.trans hbH_ge⟩ ρ hρc).1.2 rfl
  · intro x hx
    exact (rKAl x ⟨by rw [e0]; exact hx.1, hx.2.trans hbH_ge⟩ ρ hρc).2.2 rfl
  · intro x hx
    exact (rKAr x ⟨hcL_le.trans hx.1, hx.2⟩ ρ hρc).1
  · intro x hx
    exact (rKAr x ⟨hcL_le.trans hx.1, hx.2⟩ ρ hρc).2

end QStab.Cont.Cert

end

namespace QStab.Cont.Cert
open Iv

theorem jcheck_0 : QStab.Cont.Cert.tabOK QStab.Cont.Cert.jtab 574 0 (QStab.Cont.Cert.eI (pt (QStab.Cont.Cert.gridN 0))) = true := QStab.Cont.Cert.regime2_checked_table.1
theorem jcheck_1 : QStab.Cont.Cert.tabOK QStab.Cont.Cert.jtab 574 574 (QStab.Cont.Cert.eI (pt (QStab.Cont.Cert.gridN 574))) = true := QStab.Cont.Cert.regime2_checked_table.2.1
theorem jcheck_2 : QStab.Cont.Cert.tabOK QStab.Cont.Cert.jtab 574 1148 (QStab.Cont.Cert.eI (pt (QStab.Cont.Cert.gridN 1148))) = true := QStab.Cont.Cert.regime2_checked_table.2.2.1
theorem jcheck_3 : QStab.Cont.Cert.tabOK QStab.Cont.Cert.jtab 574 1722 (QStab.Cont.Cert.eI (pt (QStab.Cont.Cert.gridN 1722))) = true := QStab.Cont.Cert.regime2_checked_table.2.2.2.1
theorem jcheck_4 : QStab.Cont.Cert.tabOK QStab.Cont.Cert.jtab 574 2296 (QStab.Cont.Cert.eI (pt (QStab.Cont.Cert.gridN 2296))) = true := QStab.Cont.Cert.regime2_checked_table.2.2.2.2.1
theorem jcheck_5 : QStab.Cont.Cert.tabOK QStab.Cont.Cert.jtab 574 2870 (QStab.Cont.Cert.eI (pt (QStab.Cont.Cert.gridN 2870))) = true := QStab.Cont.Cert.regime2_checked_table.2.2.2.2.2
theorem cell_0_1 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 0 1 = true := QStab.Cont.Cert.regime2_checked_cells_00.1
theorem cell_1_2 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 1 2 = true := QStab.Cont.Cert.regime2_checked_cells_00.2.1
theorem cell_2_3 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 2 3 = true := QStab.Cont.Cert.regime2_checked_cells_00.2.2.1
theorem cell_3_4 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 3 4 = true := QStab.Cont.Cert.regime2_checked_cells_00.2.2.2.1
theorem cell_4_5 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 4 5 = true := QStab.Cont.Cert.regime2_checked_cells_00.2.2.2.2.1
theorem cell_5_6 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 5 6 = true := QStab.Cont.Cert.regime2_checked_cells_00.2.2.2.2.2.1
theorem cell_6_7 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 6 7 = true := QStab.Cont.Cert.regime2_checked_cells_00.2.2.2.2.2.2.1
theorem cell_7_8 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 7 8 = true := QStab.Cont.Cert.regime2_checked_cells_00.2.2.2.2.2.2.2
theorem cell_8_9 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 8 9 = true := QStab.Cont.Cert.regime2_checked_cells_08.1
theorem cell_9_10 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 9 10 = true := QStab.Cont.Cert.regime2_checked_cells_08.2.1
theorem cell_10_12 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 10 12 = true := QStab.Cont.Cert.regime2_checked_cells_08.2.2.1
theorem cell_12_14 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 12 14 = true := QStab.Cont.Cert.regime2_checked_cells_08.2.2.2.1
theorem cell_14_16 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 14 16 = true := QStab.Cont.Cert.regime2_checked_cells_08.2.2.2.2.1
theorem cell_16_18 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 16 18 = true := QStab.Cont.Cert.regime2_checked_cells_08.2.2.2.2.2.1
theorem cell_18_20 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 18 20 = true := QStab.Cont.Cert.regime2_checked_cells_08.2.2.2.2.2.2.1
theorem cell_20_22 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 20 22 = true := QStab.Cont.Cert.regime2_checked_cells_08.2.2.2.2.2.2.2
theorem cell_22_24 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 22 24 = true := QStab.Cont.Cert.regime2_checked_cells_16.1
theorem cell_24_26 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 24 26 = true := QStab.Cont.Cert.regime2_checked_cells_16.2.1
theorem cell_26_28 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 26 28 = true := QStab.Cont.Cert.regime2_checked_cells_16.2.2.1
theorem cell_28_30 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 28 30 = true := QStab.Cont.Cert.regime2_checked_cells_16.2.2.2.1
theorem cell_30_32 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 30 32 = true := QStab.Cont.Cert.regime2_checked_cells_16.2.2.2.2.1
theorem cell_32_34 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 32 34 = true := QStab.Cont.Cert.regime2_checked_cells_16.2.2.2.2.2.1
theorem cell_34_36 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 34 36 = true := QStab.Cont.Cert.regime2_checked_cells_16.2.2.2.2.2.2.1
theorem cell_36_38 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 36 38 = true := QStab.Cont.Cert.regime2_checked_cells_16.2.2.2.2.2.2.2
theorem cell_38_40 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 38 40 = true := QStab.Cont.Cert.regime2_checked_cells_24.1
theorem cell_40_42 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 40 42 = true := QStab.Cont.Cert.regime2_checked_cells_24.2.1
theorem cell_42_44 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 42 44 = true := QStab.Cont.Cert.regime2_checked_cells_24.2.2.1
theorem cell_44_46 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 44 46 = true := QStab.Cont.Cert.regime2_checked_cells_24.2.2.2.1
theorem cell_46_48 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 46 48 = true := QStab.Cont.Cert.regime2_checked_cells_24.2.2.2.2.1
theorem cell_48_50 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 48 50 = true := QStab.Cont.Cert.regime2_checked_cells_24.2.2.2.2.2.1
theorem cell_50_52 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 50 52 = true := QStab.Cont.Cert.regime2_checked_cells_24.2.2.2.2.2.2.1
theorem cell_52_54 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 52 54 = true := QStab.Cont.Cert.regime2_checked_cells_24.2.2.2.2.2.2.2
theorem cell_54_56 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 54 56 = true := QStab.Cont.Cert.regime2_checked_cells_32.1
theorem cell_56_58 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 56 58 = true := QStab.Cont.Cert.regime2_checked_cells_32.2.1
theorem cell_58_60 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 58 60 = true := QStab.Cont.Cert.regime2_checked_cells_32.2.2.1
theorem cell_60_62 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 60 62 = true := QStab.Cont.Cert.regime2_checked_cells_32.2.2.2.1
theorem cell_62_64 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 62 64 = true := QStab.Cont.Cert.regime2_checked_cells_32.2.2.2.2.1
theorem cell_64_66 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 64 66 = true := QStab.Cont.Cert.regime2_checked_cells_32.2.2.2.2.2.1
theorem cell_66_68 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 66 68 = true := QStab.Cont.Cert.regime2_checked_cells_32.2.2.2.2.2.2.1
theorem cell_68_70 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 68 70 = true := QStab.Cont.Cert.regime2_checked_cells_32.2.2.2.2.2.2.2
theorem cell_70_72 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 70 72 = true := QStab.Cont.Cert.regime2_checked_cells_40.1
theorem cell_72_74 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 72 74 = true := QStab.Cont.Cert.regime2_checked_cells_40.2.1
theorem cell_74_76 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 74 76 = true := QStab.Cont.Cert.regime2_checked_cells_40.2.2.1
theorem cell_76_78 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 76 78 = true := QStab.Cont.Cert.regime2_checked_cells_40.2.2.2.1
theorem cell_78_80 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 78 80 = true := QStab.Cont.Cert.regime2_checked_cells_40.2.2.2.2.1
theorem cell_80_82 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 80 82 = true := QStab.Cont.Cert.regime2_checked_cells_40.2.2.2.2.2.1
theorem cell_82_84 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 82 84 = true := QStab.Cont.Cert.regime2_checked_cells_40.2.2.2.2.2.2.1
theorem cell_84_86 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 84 86 = true := QStab.Cont.Cert.regime2_checked_cells_40.2.2.2.2.2.2.2
theorem cell_86_88 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 86 88 = true := QStab.Cont.Cert.regime2_checked_cells_48.1
theorem cell_88_90 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 88 90 = true := QStab.Cont.Cert.regime2_checked_cells_48.2.1
theorem cell_90_92 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 90 92 = true := QStab.Cont.Cert.regime2_checked_cells_48.2.2.1
theorem cell_92_94 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 92 94 = true := QStab.Cont.Cert.regime2_checked_cells_48.2.2.2.1
theorem cell_94_96 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 94 96 = true := QStab.Cont.Cert.regime2_checked_cells_48.2.2.2.2.1
theorem cell_96_98 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 96 98 = true := QStab.Cont.Cert.regime2_checked_cells_48.2.2.2.2.2.1
theorem cell_98_100 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 98 100 = true := QStab.Cont.Cert.regime2_checked_cells_48.2.2.2.2.2.2.1
theorem cell_100_102 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 100 102 = true := QStab.Cont.Cert.regime2_checked_cells_48.2.2.2.2.2.2.2
theorem cell_102_104 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 102 104 = true := QStab.Cont.Cert.regime2_checked_cells_56.1
theorem cell_104_106 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 104 106 = true := QStab.Cont.Cert.regime2_checked_cells_56.2.1
theorem cell_106_108 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 106 108 = true := QStab.Cont.Cert.regime2_checked_cells_56.2.2.1
theorem cell_108_110 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 108 110 = true := QStab.Cont.Cert.regime2_checked_cells_56.2.2.2.1
theorem cell_110_112 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 110 112 = true := QStab.Cont.Cert.regime2_checked_cells_56.2.2.2.2.1
theorem cell_112_114 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 112 114 = true := QStab.Cont.Cert.regime2_checked_cells_56.2.2.2.2.2.1
theorem cell_114_116 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 114 116 = true := QStab.Cont.Cert.regime2_checked_cells_56.2.2.2.2.2.2.1
theorem cell_116_120 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 116 120 = true := QStab.Cont.Cert.regime2_checked_cells_56.2.2.2.2.2.2.2
theorem cell_120_124 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 120 124 = true := QStab.Cont.Cert.regime2_checked_cells_64.1
theorem cell_124_128 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 124 128 = true := QStab.Cont.Cert.regime2_checked_cells_64.2.1
theorem cell_128_132 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 128 132 = true := QStab.Cont.Cert.regime2_checked_cells_64.2.2.1
theorem cell_132_136 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 132 136 = true := QStab.Cont.Cert.regime2_checked_cells_64.2.2.2.1
theorem cell_136_140 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 136 140 = true := QStab.Cont.Cert.regime2_checked_cells_64.2.2.2.2.1
theorem cell_140_144 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 140 144 = true := QStab.Cont.Cert.regime2_checked_cells_64.2.2.2.2.2.1
theorem cell_144_148 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 144 148 = true := QStab.Cont.Cert.regime2_checked_cells_64.2.2.2.2.2.2.1
theorem cell_148_152 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 148 152 = true := QStab.Cont.Cert.regime2_checked_cells_64.2.2.2.2.2.2.2
theorem cell_152_156 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 152 156 = true := QStab.Cont.Cert.regime2_checked_cells_72.1
theorem cell_156_160 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 156 160 = true := QStab.Cont.Cert.regime2_checked_cells_72.2.1
theorem cell_160_164 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 160 164 = true := QStab.Cont.Cert.regime2_checked_cells_72.2.2.1
theorem cell_164_168 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 164 168 = true := QStab.Cont.Cert.regime2_checked_cells_72.2.2.2.1
theorem cell_168_172 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 168 172 = true := QStab.Cont.Cert.regime2_checked_cells_72.2.2.2.2.1
theorem cell_172_176 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 172 176 = true := QStab.Cont.Cert.regime2_checked_cells_72.2.2.2.2.2.1
theorem cell_176_180 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 176 180 = true := QStab.Cont.Cert.regime2_checked_cells_72.2.2.2.2.2.2.1
theorem cell_180_184 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 180 184 = true := QStab.Cont.Cert.regime2_checked_cells_72.2.2.2.2.2.2.2
theorem cell_184_188 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 184 188 = true := QStab.Cont.Cert.regime2_checked_cells_80.1
theorem cell_188_192 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 188 192 = true := QStab.Cont.Cert.regime2_checked_cells_80.2.1
theorem cell_192_196 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 192 196 = true := QStab.Cont.Cert.regime2_checked_cells_80.2.2.1
theorem cell_196_200 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 196 200 = true := QStab.Cont.Cert.regime2_checked_cells_80.2.2.2.1
theorem cell_200_204 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 200 204 = true := QStab.Cont.Cert.regime2_checked_cells_80.2.2.2.2.1
theorem cell_204_208 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 204 208 = true := QStab.Cont.Cert.regime2_checked_cells_80.2.2.2.2.2.1
theorem cell_208_212 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 208 212 = true := QStab.Cont.Cert.regime2_checked_cells_80.2.2.2.2.2.2.1
theorem cell_212_216 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 212 216 = true := QStab.Cont.Cert.regime2_checked_cells_80.2.2.2.2.2.2.2
theorem cell_216_220 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 216 220 = true := QStab.Cont.Cert.regime2_checked_cells_88.1
theorem cell_220_224 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 220 224 = true := QStab.Cont.Cert.regime2_checked_cells_88.2.1
theorem cell_224_228 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 224 228 = true := QStab.Cont.Cert.regime2_checked_cells_88.2.2.1
theorem cell_228_232 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 228 232 = true := QStab.Cont.Cert.regime2_checked_cells_88.2.2.2.1
theorem cell_232_236 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 232 236 = true := QStab.Cont.Cert.regime2_checked_cells_88.2.2.2.2.1
theorem cell_236_240 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 236 240 = true := QStab.Cont.Cert.regime2_checked_cells_88.2.2.2.2.2.1
theorem cell_240_244 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 240 244 = true := QStab.Cont.Cert.regime2_checked_cells_88.2.2.2.2.2.2.1
theorem cell_244_248 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 244 248 = true := QStab.Cont.Cert.regime2_checked_cells_88.2.2.2.2.2.2.2
theorem cell_248_252 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 248 252 = true := QStab.Cont.Cert.regime2_checked_cells_96.1
theorem cell_252_256 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 252 256 = true := QStab.Cont.Cert.regime2_checked_cells_96.2

end QStab.Cont.Cert

-- Source module: QStab.Stage2.Cont.Cert.JOk
section

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# C-B5 certificate: validity of the `J`-table

`jtab_ok : TabOK jtab`: every step `k < K = 3444` of the `J`-table `jtab` (`JData.lean`) passes `stepOK`, from the
six kernel-checked chunks of `JCheck.lean` via `stepOK_of_tabOK` (`FSound.lean`). Consequently
`mem_FI jtab_ok` and `mem_FsupI jtab_ok` enclose `F(x)` and `F(1)` (`(M)` Lemma 10.3, `(C)` l. 518–529).

This file contains no `sorry`.
-/

namespace QStab.Cont.Cert

/-- The `J`-table `jtab` is valid. -/
theorem jtab_ok : TabOK jtab := by
  intro k hk
  have hk' : k < 3444 := hk
  rcases (show k < 574 ∨ (574 ≤ k ∧ k < 1148) ∨ (1148 ≤ k ∧ k < 1722) ∨ (1722 ≤ k ∧ k < 2296) ∨
      (2296 ≤ k ∧ k < 2870) ∨ (2870 ≤ k ∧ k < 3444) by omega) with h | h | h | h | h | h
  · exact stepOK_of_tabOK jcheck_0 k (Nat.zero_le k) (by omega)
  · exact stepOK_of_tabOK jcheck_1 k h.1 (by omega)
  · exact stepOK_of_tabOK jcheck_2 k h.1 (by omega)
  · exact stepOK_of_tabOK jcheck_3 k h.1 (by omega)
  · exact stepOK_of_tabOK jcheck_4 k h.1 (by omega)
  · exact stepOK_of_tabOK jcheck_5 k h.1 (by omega)

end QStab.Cont.Cert

end

-- Source module: QStab.Stage2.Cont.Cert.Assembly
section

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# C-B5 certificate: assembly

`continuation_cert_aux`: `CertAt ρ_a ρ_b ρ` for every cell `(ρ_a, ρ_b) ∈ contCells` and every
`ρ ∈ [ρ_a, ρ_b]`, from the 98 kernel checks `cell_m₁_m₂` (`Cells00`–`Cells13`), the J-table check
`jtab_ok` (`JOk.lean`) and the soundness theorem `checkCell_sound` (`CheckerSound.lean`).
It is the statement of the contract `continuation_cert` (`CertIface.lean`).
-/

namespace QStab.Cont.Cert

open Set

/-- The consecutive breakpoint pairs, as an explicit list. -/
theorem contPairs_eq : contBreaks.zip contBreaks.tail =
    [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (9, 10), (10, 12),
     (12, 14), (14, 16), (16, 18), (18, 20), (20, 22), (22, 24), (24, 26), (26, 28), (28, 30),
     (30, 32), (32, 34), (34, 36), (36, 38), (38, 40), (40, 42), (42, 44), (44, 46), (46, 48),
     (48, 50), (50, 52), (52, 54), (54, 56), (56, 58), (58, 60), (60, 62), (62, 64), (64, 66),
     (66, 68), (68, 70), (70, 72), (72, 74), (74, 76), (76, 78), (78, 80), (80, 82), (82, 84),
     (84, 86), (86, 88), (88, 90), (90, 92), (92, 94), (94, 96), (96, 98), (98, 100), (100, 102),
     (102, 104), (104, 106), (106, 108), (108, 110), (110, 112), (112, 114), (114, 116),
     (116, 120), (120, 124), (124, 128), (128, 132), (132, 136), (136, 140), (140, 144),
     (144, 148), (148, 152), (152, 156), (156, 160), (160, 164), (164, 168), (168, 172),
     (172, 176), (176, 180), (180, 184), (184, 188), (188, 192), (192, 196), (196, 200),
     (200, 204), (204, 208), (208, 212), (212, 216), (216, 220), (220, 224), (224, 228),
     (228, 232), (232, 236), (236, 240), (240, 244), (244, 248), (248, 252), (252, 256)] := by
  rfl

/-- All 98 cells pass the checker. -/
theorem cells_ok : ∀ p ∈ contBreaks.zip contBreaks.tail, checkCell jtab p.1 p.2 = true := by
  rw [contPairs_eq]
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cell_0_1, cell_1_2, cell_2_3, cell_3_4, cell_4_5, cell_5_6, cell_6_7, cell_7_8, cell_8_9,
    cell_9_10, cell_10_12, cell_12_14, cell_14_16, cell_16_18, cell_18_20, cell_20_22, cell_22_24,
    cell_24_26, cell_26_28, cell_28_30, cell_30_32, cell_32_34, cell_34_36, cell_36_38, cell_38_40,
    cell_40_42, cell_42_44, cell_44_46, cell_46_48, cell_48_50, cell_50_52, cell_52_54, cell_54_56,
    cell_56_58, cell_58_60, cell_60_62, cell_62_64, cell_64_66, cell_66_68, cell_68_70, cell_70_72,
    cell_72_74, cell_74_76, cell_76_78, cell_78_80, cell_80_82, cell_82_84, cell_84_86, cell_86_88,
    cell_88_90, cell_90_92, cell_92_94, cell_94_96, cell_96_98, cell_98_100, cell_100_102,
    cell_102_104, cell_104_106, cell_106_108, cell_108_110, cell_110_112, cell_112_114,
    cell_114_116, cell_116_120, cell_120_124, cell_124_128, cell_128_132, cell_132_136,
    cell_136_140, cell_140_144, cell_144_148, cell_148_152, cell_152_156, cell_156_160,
    cell_160_164, cell_164_168, cell_168_172, cell_172_176, cell_176_180, cell_180_184,
    cell_184_188, cell_188_192, cell_192_196, cell_196_200, cell_200_204, cell_204_208,
    cell_208_212, cell_212_216, cell_216_220, cell_220_224, cell_224_228, cell_228_232,
    cell_232_236, cell_236_240, cell_240_244, cell_244_248, cell_248_252, cell_252_256]

/-- `(C)` Lemma `continuationcert` certificate: `CertAt` on every cell (statement of `continuation_cert`). -/
theorem continuation_cert_aux :
    ∀ c ∈ contCells, ∀ ρ ∈ Icc (c.1 : ℝ) (c.2 : ℝ), CertAt (c.1 : ℝ) (c.2 : ℝ) ρ := by
  intro c hc ρ hρ
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
  obtain ⟨h12, h2⟩ := contBreaks_bounds p hp
  exact checkCell_sound jtab_ok h12 h2 (cells_ok p hp) ρ hρ

end QStab.Cont.Cert

end

-- Source module: QStab.Stage2.Cont.CertIface
section

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# Section 10.7 and (C) Lemma `continuationcert`: the certificate interface

The correlation-cell certificate interface for `(C)` Lemma `continuationcert`
(`refs/check/corrections_and_improvements.tex`, l. 498–564; `refs/check/programs/continuation.py`).
The definitions and the cover live in `CertDefs.lean` (statements unchanged):
* `contBreak`, `contBreaks`, `contCells`: the 98 closed correlation cells `[ρ_a, ρ_b]` covering
  `[1/4, 27/50]`.
* `contBreaks_bounds` (proved by `decide`) and `cert_cover` (proved by list induction): every
  `ρ ∈ [1/4, 27/50]` lies in a cell `[ρ_a, ρ_b] ∈ contCells` with `1/4 ≤ ρ_a < ρ_b ≤ 27/50`.
* `CertAt ρ_a ρ_b ρ`: items (i)–(iv) of `(C)` Lemma `continuationcert` (l. 507–516).

This file proves (with zero `sorry`s):
* `continuation_cert` (C-B5): `CertAt` holds on all 98 cells, by the kernel-checked certificate of
  `QStab/Stage2/Cont/Cert/` (`Assembly.lean`: J-table check `jtab_ok`, 98 cell checks `cell_m₁_m₂`,
  soundness `checkCell_sound`).
* `tangent_of_certAt`, `V1_of_certAt`, `V2_of_certAt`, `KA_of_certAt`, `scalarHyp_of_certAt`, and
  `scalarHyp_of_mem`: the complete window-and-tail deductions of `(M)` Lemmas 10.9, 10.12, 10.13 and
  `(C)` Lemma `continuationcert` (l. 556–563), proved here without `sorry` from `Calculus.lean` and
  `Scalar.lean`.
-/

namespace QStab.Cont

open Set Real

/-! ## The kernel certificate contract (`(C)` Lemma `continuationcert`, l. 498–555) -/

/-- Kernel certificate contract for `(C)` Lemma `continuationcert` (l. 498–555; C-B5 in `PLAN.md`):
for every cell `(ρ_a, ρ_b) ∈ contCells` and every `ρ ∈ [ρ_a, ρ_b]`, `CertAt ρ_a ρ_b ρ` holds. -/
theorem continuation_cert :
    ∀ c ∈ contCells, ∀ ρ ∈ Icc (c.1 : ℝ) (c.2 : ℝ), CertAt (c.1 : ℝ) (c.2 : ℝ) ρ := by
  exact Cert.continuation_cert_aux

/-! ## Deduction of `ScalarHyp` from `CertAt` (`(M)` Lemmas 10.9, 10.12, 10.13; `(C)` l. 556–564) -/

/-- Deduction of the tangent inequality `Γ(ρ, y) ≥ 0` on `[0, 1)` from `CertAt`
(`(M)` Lemma 10.9, l. 3552–3558; `(C)` l. 556–559). -/
theorem tangent_of_certAt {ρa ρb ρ : ℝ} (hρa : 1 / 4 ≤ ρa) (hρb : ρb ≤ 27 / 50)
    (hρ : ρ ∈ Icc ρa ρb) (hc : CertAt ρa ρb ρ) :
    ∀ y ∈ Ico (0 : ℝ) 1, 0 ≤ Gamma ρ y := by
  intro y hy
  set b := ρa - (etaCont : ℝ)
  set y1 := (y1Cont : ℝ)
  have hb_lt_1 : y1 < 1 := by norm_num [y1, y1Cont]
  have hb_nonneg : 0 ≤ b := by
    have : (etaCont : ℝ) = 1 / 50 := by norm_num [etaCont]
    linarith
  have hρ_win : ρ ∈ Icc b y1 := by
    have : (etaCont : ℝ) = 1 / 50 := by norm_num [etaCont]
    have : y1 = 199 / 200 := by norm_num [y1, y1Cont]
    exact ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
  rcases le_total y b with hyb | hby
  · -- Left region `[0, b]`: either `Γ > 0` or `l_M < 0`
    rcases hc.TP_left y ⟨hy.1, hyb⟩ with hG | hl
    · exact hG.le
    · have hPhi := PhiF_nonneg hy
      unfold Gamma lM Theta PhiF at *
      linarith
  · rcases le_total y y1 with hy1 | hy1
    · -- Window `[b, y_1]`: `Γ(ρ) = Γ'(ρ) = 0` and `Γ'' > 0`
      have hρ_oo : ρ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
      have hd1 : ∀ z ∈ Icc b y1, HasDerivAt (Gamma ρ) (Gamma1 ρ z) z :=
        fun z hz => hasDerivAt_Gamma ρ (abs_lt.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩)
      have hd2 : ∀ z ∈ Icc b y1, HasDerivAt (Gamma1 ρ) (Gamma2 ρ z) z :=
        fun z hz => hasDerivAt_Gamma1 ρ (abs_lt.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩)
      exact nonneg_of_deriv2_pos hρ_win (Gamma_self ρ) (Gamma1_self hρ_oo) hd1 hd2 hc.TP_curv y
        ⟨hby, hy1⟩
    · -- Tail `[y_1, 1)`: `y φ(y) ≥ y_1 φ(y_1)` and `F(y)^2 ≤ F(1)^2`
      have hy1_mem : y1 ∈ Ico (0 : ℝ) 1 := ⟨by norm_num [y1, y1Cont], hb_lt_1⟩
      have hmul : y1 * phi y1 ≤ y * phi y := mul_phi_monoOn hy1_mem hy hy1
      have hFle : F y ≤ Fsup := F_le_Fsup hy
      have hFnn : 0 ≤ F y := F_nonneg hy
      have hFsq : F y ^ 2 ≤ Fsup ^ 2 := sq_le_sq.mpr (by
        rw [abs_of_nonneg hFnn, abs_of_nonneg (hFnn.trans hFle)]
        exact hFle)
      have hps : 0 < 1 + pstar ρ := by linarith [hc.pstar_pos]
      have htail := hc.TP_tail
      unfold Gamma
      nlinarith

/-- Deduction of `(V1)` on `[x_*, 1)` from `CertAt` (`(M)` Lemma 10.12, l. 3652; `(C)` l. 511). -/
theorem V1_of_certAt {ρa ρb ρ : ℝ} (hc : CertAt ρa ρb ρ) :
    ∀ x ∈ Ico (xstar : ℝ) 1, PhiM ρ / (pi0 : ℝ) ≤ P0 ρ x :=
  fun x hx => (hc.V1_tail x hx).le

/-- Deduction of `(V2)` (`Q(ρ, x) > 0` for `x ∈ [0, 1) \ {ρ}`) from `CertAt`
(`(M)` Lemma 10.12, l. 3654–3660; `(C)` l. 559–560). -/
theorem V2_of_certAt {ρa ρb ρ : ℝ} (hρa : 1 / 4 ≤ ρa) (hρb : ρb ≤ 27 / 50)
    (hρ : ρ ∈ Icc ρa ρb) (hc : CertAt ρa ρb ρ) :
    ∀ x ∈ Ico (0 : ℝ) 1, x ≠ ρ → 0 < Q ρ x := by
  intro x hx hne
  set b := ρa - (etaCont : ℝ)
  set c := ρb + (etaCont : ℝ)
  have heta : (etaCont : ℝ) = 1 / 50 := by norm_num [etaCont]
  have hxs : (xstar : ℝ) = 23 / 25 := by norm_num [xstar]
  rcases lt_or_ge x (xstar : ℝ) with hlt | hge
  · -- Main region `[0, x_*)`, where `ϖ(x) = wMain = 7/5`
    have hw : varpi x = (wMain : ℝ) := by
      unfold varpi
      rw [if_pos (by rw [abs_of_nonneg hx.1]; exact hlt)]
    unfold Q
    rw [hw]
    rcases le_total x b with hxb | hbx
    · exact hc.Q_left x ⟨hx.1, hxb⟩
    · rcases le_total x c with hxc | hcx
      · -- Window `[b, c]`: `Q_w(ρ) = Q_w'(ρ) = 0` and `Q_w'' > 0`
        have hρ_win : ρ ∈ Icc b c := ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
        have hρ_oo : ρ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
        have hd1 : ∀ z ∈ Icc b c, HasDerivAt (Qw (wMain : ℝ) ρ) (Qw1 (wMain : ℝ) ρ z) z :=
          fun z hz => hasDerivAt_Qw (wMain : ℝ) ρ (abs_lt.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩)
        have hd2 : ∀ z ∈ Icc b c, HasDerivAt (Qw1 (wMain : ℝ) ρ) (Qw2 (wMain : ℝ) ρ z) z :=
          fun z hz => hasDerivAt_Qw1 (wMain : ℝ) ρ (abs_lt.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩)
        exact pos_of_deriv2_pos hρ_win (Qw_self (wMain : ℝ) hρ_oo.1.ne') (Qw1_self (wMain : ℝ) hρ_oo)
          hd1 hd2 hc.Q_curv x ⟨hbx, hxc⟩ hne
      · exact hc.Q_mid x ⟨hcx, hlt.le⟩
  · -- Tail region `[x_*, 1)`, where `ϖ(x) = wTail = 21/500`
    have hw : varpi x = (wTail : ℝ) := by
      unfold varpi
      rw [if_neg (by rw [abs_of_nonneg hx.1]; linarith)]
    unfold Q
    rw [hw]
    exact hc.Q_tail x ⟨hge, hx.2⟩

/-- Deduction of `|R(ρ, x)| ≤ k_0 |Θ(ρ, x)|` on `[0, 1)` from `CertAt`
(`(M)` Lemma 10.13, l. 3692–3700; `(C)` l. 561). -/
theorem KA_of_certAt {ρa ρb ρ : ℝ} (hρa : 1 / 4 ≤ ρa) (hρb : ρb ≤ 27 / 50)
    (hρ : ρ ∈ Icc ρa ρb) (hc : CertAt ρa ρb ρ) :
    ∀ x ∈ Ico (0 : ℝ) 1, |R ρ x| ≤ (k0 : ℝ) * |Theta ρ x| := by
  intro x hx
  set b := ρa - (etaCont : ℝ)
  set c := ρb + (etaCont : ℝ)
  have heta : (etaCont : ℝ) = 1 / 50 := by norm_num [etaCont]
  have hk0 : (0 : ℝ) ≤ (k0 : ℝ) := by norm_num [k0]
  have hρ_win : ρ ∈ Icc b c := ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
  have hρ_oo : ρ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
  have hdM : ∀ z ∈ Icc b c, HasDerivAt (XiMinus ρ) (XiMinus1 ρ z) z :=
    fun z hz => hasDerivAt_XiMinus ρ (abs_lt.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩)
  have hdP : ∀ z ∈ Icc b c, HasDerivAt (XiPlus ρ) (XiPlus1 ρ z) z :=
    fun z hz => hasDerivAt_XiPlus ρ (abs_lt.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩)
  obtain ⟨hM_lt, hM_gt⟩ := sign_of_deriv_pos hρ_win (XiMinus_self hρ_oo.1.ne') hdM hc.KA_deriv_minus
  obtain ⟨hP_lt, hP_gt⟩ := sign_of_deriv_pos hρ_win (XiPlus_self hρ_oo.1.ne') hdP hc.KA_deriv_plus
  rcases lt_trichotomy x ρ with hlt | rfl | hgt
  · -- `x ∈ [0, ρ)`: both `Ξ_+ < 0` and `Ξ_- < 0`
    have hM : XiMinus ρ x < 0 := by
      rcases le_or_gt x b with hxb | hbx
      · exact hc.KA_left_minus x ⟨hx.1, hxb⟩
      · exact hM_lt x ⟨hbx.le, hlt⟩
    have hP : XiPlus ρ x < 0 := by
      rcases le_or_gt x b with hxb | hbx
      · exact hc.KA_left_plus x ⟨hx.1, hxb⟩
      · exact hP_lt x ⟨hbx.le, hlt⟩
    unfold XiMinus at hM
    unfold XiPlus at hP
    have hR : |R ρ x| ≤ -(k0 : ℝ) * Theta ρ x := abs_le.mpr ⟨by linarith, by linarith⟩
    have hTh : -(k0 : ℝ) * Theta ρ x ≤ (k0 : ℝ) * |Theta ρ x| := by
      have := neg_le_abs (Theta ρ x)
      nlinarith
    exact hR.trans hTh
  · -- `x = ρ`: both sides vanish
    rw [R_self hρ_oo.1.ne', Theta_self, abs_zero, mul_zero]
  · -- `x ∈ (ρ, 1)`: both `Ξ_+ > 0` and `Ξ_- > 0`
    have hM : 0 < XiMinus ρ x := by
      rcases le_or_gt x c with hxc | hcx
      · exact hM_gt x ⟨hgt, hxc⟩
      · exact hc.KA_right_minus x ⟨hcx.le, hx.2⟩
    have hP : 0 < XiPlus ρ x := by
      rcases le_or_gt x c with hxc | hcx
      · exact hP_gt x ⟨hgt, hxc⟩
      · exact hc.KA_right_plus x ⟨hcx.le, hx.2⟩
    unfold XiMinus at hM
    unfold XiPlus at hP
    have hR : |R ρ x| ≤ (k0 : ℝ) * Theta ρ x := abs_le.mpr ⟨by linarith, by linarith⟩
    have hTh : (k0 : ℝ) * Theta ρ x ≤ (k0 : ℝ) * |Theta ρ x| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hk0
    exact hR.trans hTh

/-- Combining the window and tail deductions: `CertAt ρ_a ρ_b ρ` implies `ScalarHyp ρ`. -/
theorem scalarHyp_of_certAt {ρa ρb ρ : ℝ} (hρa : 1 / 4 ≤ ρa) (hρb : ρb ≤ 27 / 50)
    (hρ : ρ ∈ Icc ρa ρb) (hc : CertAt ρa ρb ρ) : ScalarHyp ρ where
  pstar_nonneg := hc.pstar_pos.le
  pstar_lt_one := hc.pstar_lt_one
  PhiM_pos := hc.PhiM_pos
  qlo_pos := hc.qlo_pos
  absorb := hc.absorb
  tangent := tangent_of_certAt hρa hρb hρ hc
  V1 := V1_of_certAt hc
  V2 := V2_of_certAt hρa hρb hρ hc
  KA := KA_of_certAt hρa hρb hρ hc

/-- `(C)` Lemma `continuationcert` (l. 498–501): for every `ρ ∈ [1/4, 27/50]`, all scalar hypotheses
`ScalarHyp ρ` hold. -/
theorem scalarHyp_of_mem {ρ : ℝ} (hρ : ρ ∈ Icc (1 / 4 : ℝ) (27 / 50)) : ScalarHyp ρ := by
  obtain ⟨c, hc_mem, hc1, _, hc3, hρ_cell⟩ := cert_cover hρ
  exact scalarHyp_of_certAt hc1 hc3 hρ_cell (continuation_cert c hc_mem ρ hρ_cell)

end QStab.Cont

end

-- Source module: QStab.Stage2.Cont.Edge
section

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# Section 10.3: the calibrated edge comparison (Lemma 10.8)

Contracts and proofs for `(M)` Section 10.3 (`refs/M/qstability_below_one_v6.txt`, l. 3456–3513):
* `phi_sub_mul_wFun_le`: the 1-D concavity inequality `(φ(z_+) - φ(z_-)) w(z_-) w(z_+) ≤ z_+ - z_-`
  for `-1 < z_- ≤ z_+ < 1`, obtained by integrating `φ' = 1/w^2 ≤ 1/L^2` against the secant line `L`
  of the concave function `w = 1/F'` (Lemma 10.4).
* `edge_comparison`: the inverse-free statement of `(M)` Lemma 10.8 (l. 3457–3460): if
  `z_-, z_+ ∈ (-1, 1)` and `x_0 ∈ [0, 1)` satisfies `F(x_0) = |F(z_+) - F(z_-)| / 2`, then
  `x_0 φ(x_0) ≤ (z_+ - z_-)(φ(z_+) - φ(z_-)) / 4`.
* `edge_tangent_ineq`: combining Lemma 10.8 (`edge_comparison`) with Lemma 10.9 (`tangent`:
  `Γ(ρ, y) ≥ 0` on `[0, 1)`) and Lemma 10.5 (`Φ ≥ 0`) yields
  `((F(z_+) - F(z_-))/2)^2 + Φ̂(ρ, ((F(z_+) - F(z_-))/2)^2) ≤ (z_+ - z_-)(φ(z_+) - φ(z_-)) / 4`
  (proved here without `sorry` from `edge_comparison` and `exists_F_eq_half_gap`).
* `secD_F_sq_add_PhiHat_le`: the pointwise cube edge inequality (`(M)` (10.5) + (10.6), l. 3464,
  3616): `(∂_i F(u))^2 + Φ̂(ρ, (∂_i F(u))^2) ≤ ∂_i u ∂_i φ(u)` (proved here without `sorry`).
-/

namespace QStab.Cont

open Set Filter Real Topology

/-! ## Private helpers for `wFun` and 1-D monotonicity -/

private theorem monotoneOn_Icc_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hpos : ∀ x ∈ Icc a b, 0 ≤ f' x) : MonotoneOn f (Icc a b) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => hpos x (interior_subset hx))

private theorem wFun_pos {x : ℝ} (hx : |x| < 1) : 0 < wFun x :=
  div_pos one_pos (dF_pos hx)

private theorem wFun_even (x : ℝ) : wFun (-x) = wFun x := by
  unfold wFun
  rw [dF_even]

private theorem dphi_eq_inv_wFun_sq {x : ℝ} (hx : |x| < 1) : dphi x = 1 / wFun x ^ 2 := by
  unfold wFun dF
  rw [div_pow, one_pow, one_div_one_div, Real.sq_sqrt (dphi_pos hx).le]

private theorem dphi_mul_wFun {x : ℝ} (hx : |x| < 1) : dphi x * wFun x = 1 / wFun x := by
  have hw : wFun x ≠ 0 := (wFun_pos hx).ne'
  rw [dphi_eq_inv_wFun_sq hx]
  field_simp

/-- Since `wFun` is even and concave on `(-1, 1)`, `wFun y ≤ wFun x` whenever `|x| ≤ y < 1`. -/
private theorem wFun_le_of_abs_le {x y : ℝ} (hy : y < 1) (hxy : |x| ≤ y) :
    wFun y ≤ wFun x := by
  have hy0 : 0 ≤ y := (abs_nonneg x).trans hxy
  rcases hy0.eq_or_lt with rfl | hy_pos
  · have hx0 : x = 0 := abs_nonpos_iff.mp hxy
    subst hx0
    exact le_rfl
  · obtain ⟨hx1, hx2⟩ := abs_le.mp hxy
    set a := (y - x) / (2 * y)
    set b := (y + x) / (2 * y)
    have ha : 0 ≤ a := div_nonneg (by linarith) (by positivity)
    have hb : 0 ≤ b := div_nonneg (by linarith) (by positivity)
    have hy_ne : y ≠ 0 := hy_pos.ne'
    have hab : a + b = 1 := by simp only [a, b]; field_simp; ring
    have hcomb : a * (-y) + b * y = x := by simp only [a, b]; field_simp; ring
    have hny_mem : -y ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hy_mem : y ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hy⟩
    have hconc := wFun_concaveOn.2 hny_mem hy_mem ha hb hab
    simp only [smul_eq_mul] at hconc
    rw [hcomb, wFun_even] at hconc
    have hsum : a * wFun y + b * wFun y = wFun y := by
      calc a * wFun y + b * wFun y = (a + b) * wFun y := by ring
        _ = wFun y := by rw [hab, one_mul]
    linarith only [hconc, hsum]

/-- Key 1-D consequence of the concavity of `w = 1/F'` (Lemma 10.4): for `-1 < z_- ≤ z_+ < 1`,
`(φ(z_+) - φ(z_-)) w(z_-) w(z_+) ≤ z_+ - z_-`. -/
theorem phi_sub_mul_wFun_le {zm zp : ℝ} (hzm : -1 < zm) (hle : zm ≤ zp) (hzp : zp < 1) :
    (phi zp - phi zm) * wFun zm * wFun zp ≤ zp - zm := by
  rcases hle.eq_or_lt with rfl | hlt
  · linarith
  have hzm_abs : |zm| < 1 := abs_lt.mpr ⟨hzm, hlt.trans hzp⟩
  have hzp_abs : |zp| < 1 := abs_lt.mpr ⟨hzm.trans hlt, hzp⟩
  have hwzm : 0 < wFun zm := wFun_pos hzm_abs
  have hwzp : 0 < wFun zp := wFun_pos hzp_abs
  have hdiff_pos : 0 < zp - zm := sub_pos.mpr hlt
  have hdiff_ne : zp - zm ≠ 0 := hdiff_pos.ne'
  set c := (wFun zp - wFun zm) / (zp - zm)
  set L : ℝ → ℝ := fun x => wFun zm + c * (x - zm)
  set G : ℝ → ℝ := fun x => (x - zm) / (wFun zm * L x) - (phi x - phi zm)
  have hL_props : ∀ x ∈ Icc zm zp, 0 < L x ∧ L x ≤ wFun x := by
    intro x hx
    set a := (zp - x) / (zp - zm)
    set b := (x - zm) / (zp - zm)
    have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hx.2) hdiff_pos.le
    have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hx.1) hdiff_pos.le
    have hab : a + b = 1 := by simp only [a, b]; field_simp; ring
    have hcomb : a * zm + b * zp = x := by simp only [a, b]; field_simp; ring
    have hL_eq : a * wFun zm + b * wFun zp = L x := by
      simp only [a, b, L, c]
      field_simp
      ring
    have hconc := wFun_concaveOn.2 ⟨hzm, hlt.trans hzp⟩ ⟨hzm.trans hlt, hzp⟩ ha hb hab
    simp only [smul_eq_mul] at hconc
    rw [hcomb, hL_eq] at hconc
    have hL_pos : 0 < L x := by
      rw [← hL_eq]
      rcases le_total a (1 / 2) with ha2 | ha2
      · have hb2 : 1 / 2 ≤ b := by linarith
        nlinarith
      · nlinarith
    exact ⟨hL_pos, hconc⟩
  have hdG : ∀ x ∈ Icc zm zp, HasDerivAt G (1 / L x ^ 2 - dphi x) x := by
    intro x hx
    have hx_abs : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hL_pos : 0 < L x := (hL_props x hx).1
    have hd1 : HasDerivAt (fun y => y - zm) 1 x := (hasDerivAt_id x).sub_const zm
    have hdL : HasDerivAt L (c * 1) x := (hd1.const_mul c).const_add (wFun zm)
    have hdwL : HasDerivAt (fun y => wFun zm * L y) (wFun zm * (c * 1)) x :=
      hdL.const_mul (wFun zm)
    have hd_quot := hd1.div hdwL (mul_ne_zero hwzm.ne' hL_pos.ne')
    have hquot_eq : (1 * (wFun zm * L x) - (x - zm) * (wFun zm * (c * 1))) /
        (wFun zm * L x) ^ 2 = 1 / L x ^ 2 := by
      have hwzm_ne : wFun zm ≠ 0 := hwzm.ne'
      have hLx_ne : L x ≠ 0 := hL_pos.ne'
      have hnum : 1 * (wFun zm * L x) - (x - zm) * (wFun zm * (c * 1)) = wFun zm ^ 2 := by
        simp only [L]
        ring
      rw [hnum]
      field_simp
    rw [hquot_eq] at hd_quot
    exact hd_quot.sub ((hasDerivAt_phi hx_abs).sub_const (phi zm))
  have hG_deriv_nn : ∀ x ∈ Icc zm zp, 0 ≤ 1 / L x ^ 2 - dphi x := by
    intro x hx
    have hx_abs : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    obtain ⟨hL_pos, hL_le⟩ := hL_props x hx
    rw [dphi_eq_inv_wFun_sq hx_abs, sub_nonneg]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hL_pos.le hL_le 2)
  have hmono := monotoneOn_Icc_of_hasDerivAt_nonneg hdG hG_deriv_nn
  have hle_G : G zm ≤ G zp := hmono (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt.le
  have hG_zm : G zm = 0 := by simp [G]
  have hL_zp : L zp = wFun zp := by
    simp only [L, c]
    rw [div_mul_cancel₀ _ hdiff_ne]
    ring
  have hG_zp : G zp = (zp - zm) / (wFun zm * wFun zp) - (phi zp - phi zm) := by
    simp only [G, hL_zp]
  rw [hG_zm, hG_zp, sub_nonneg, le_div_iff₀ (mul_pos hwzm hwzp)] at hle_G
  linarith only [hle_G]

/-! ## Local inverse `Finv` of `F` on `(-1, 1)` and proof of `edge_comparison` -/

private noncomputable def Finv (v : ℝ) : ℝ :=
  haveI := Classical.propDecidable
  if h : ∃ x ∈ Ioo (-1 : ℝ) 1, F x = v then Classical.choose h else 0

private theorem Finv_spec {v : ℝ} (h : ∃ x ∈ Ioo (-1 : ℝ) 1, F x = v) :
    Finv v ∈ Ioo (-1 : ℝ) 1 ∧ F (Finv v) = v := by
  unfold Finv
  rw [dif_pos h]
  exact Classical.choose_spec h

private theorem Finv_F {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : Finv (F x) = x := by
  obtain ⟨hy, hFy⟩ := Finv_spec ⟨x, hx, rfl⟩
  exact F_strictMonoOn.injOn hy hx hFy

private theorem continuousOn_F_Icc {a b : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1)
    (hb : b ∈ Ioo (-1 : ℝ) 1) : ContinuousOn F (Icc a b) := by
  intro z hz
  have hz_abs : |z| < 1 := abs_lt.mpr ⟨by linarith [ha.1, hz.1], by linarith [hb.2, hz.2]⟩
  exact (hasDerivAt_F hz_abs).continuousAt.continuousWithinAt

private theorem exists_F_eq_of_mem_Icc {a b v : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1)
    (hb : b ∈ Ioo (-1 : ℝ) 1) (hab : a ≤ b) (hv : v ∈ Icc (F a) (F b)) :
    ∃ x ∈ Ioo (-1 : ℝ) 1, F x = v := by
  obtain ⟨x, hx, hFx⟩ := intermediate_value_Icc hab (continuousOn_F_Icc ha hb) hv
  exact ⟨x, ⟨by linarith [ha.1, hx.1], by linarith [hb.2, hx.2]⟩, hFx⟩

private theorem eventually_F_Finv {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (-1 : ℝ) 1) :
    ∀ᶠ v in 𝓝 (F x₀), F (Finv v) = v := by
  set a := (-1 + x₀) / 2 with ha_def
  set b := (x₀ + 1) / 2 with hb_def
  have ha : a ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx₀.1, ha_def], by linarith [hx₀.2, ha_def]⟩
  have hb : b ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx₀.1, hb_def], by linarith [hx₀.2, hb_def]⟩
  have hax : a < x₀ := by linarith [hx₀.1, ha_def]
  have hxb : x₀ < b := by linarith [hx₀.2, hb_def]
  have hFa : F a < F x₀ := F_strictMonoOn ha hx₀ hax
  have hFb : F x₀ < F b := F_strictMonoOn hx₀ hb hxb
  filter_upwards [Ioo_mem_nhds hFa hFb] with v hv
  exact (Finv_spec (exists_F_eq_of_mem_Icc ha hb (hax.trans hxb).le ⟨hv.1.le, hv.2.le⟩)).2

private theorem continuousAt_Finv {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (-1 : ℝ) 1) :
    ContinuousAt Finv (F x₀) := by
  change Tendsto Finv (𝓝 (F x₀)) (𝓝 (Finv (F x₀)))
  rw [Finv_F hx₀]
  refine tendsto_order.2 ⟨fun l hl => ?_, fun u hu => ?_⟩
  · set a := max l ((-1 + x₀) / 2) with ha_def
    set b := (x₀ + 1) / 2 with hb_def
    have ha : a ∈ Ioo (-1 : ℝ) 1 := by
      refine ⟨lt_of_lt_of_le (by linarith [hx₀.1]) (le_max_right _ _), ?_⟩
      exact max_lt (hl.trans hx₀.2) (by linarith [hx₀.2])
    have hb : b ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx₀.1, hb_def], by linarith [hx₀.2, hb_def]⟩
    have hax : a < x₀ := max_lt hl (by linarith [hx₀.1])
    have hxb : x₀ < b := by linarith [hx₀.2, hb_def]
    filter_upwards [Ioo_mem_nhds (F_strictMonoOn ha hx₀ hax) (F_strictMonoOn hx₀ hb hxb)] with v hv
    obtain ⟨hmem, hFv⟩ := Finv_spec (exists_F_eq_of_mem_Icc ha hb (hax.trans hxb).le ⟨hv.1.le, hv.2.le⟩)
    have ha_lt : a < Finv v := by
      rw [← F_strictMonoOn.lt_iff_lt ha hmem, hFv]
      exact hv.1
    exact (le_max_left _ _).trans_lt ha_lt
  · set a := (-1 + x₀) / 2 with ha_def
    set b := min u ((x₀ + 1) / 2) with hb_def
    have ha : a ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx₀.1, ha_def], by linarith [hx₀.2, ha_def]⟩
    have hb : b ∈ Ioo (-1 : ℝ) 1 := by
      refine ⟨lt_min (hx₀.1.trans hu) (by linarith [hx₀.1]), ?_⟩
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith [hx₀.2])
    have hax : a < x₀ := by linarith [hx₀.1, ha_def]
    have hxb : x₀ < b := lt_min hu (by linarith [hx₀.2])
    filter_upwards [Ioo_mem_nhds (F_strictMonoOn ha hx₀ hax) (F_strictMonoOn hx₀ hb hxb)] with v hv
    obtain ⟨hmem, hFv⟩ := Finv_spec (exists_F_eq_of_mem_Icc ha hb (hax.trans hxb).le ⟨hv.1.le, hv.2.le⟩)
    have hb_gt : Finv v < b := by
      rw [← F_strictMonoOn.lt_iff_lt hmem hb, hFv]
      exact hv.2
    exact hb_gt.trans_le (min_le_left _ _)

private theorem hasDerivAt_Finv {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt Finv (wFun x₀) (F x₀) := by
  have hx₀_abs : |x₀| < 1 := abs_lt.mpr hx₀
  have hdF : HasDerivAt F (dF x₀) (Finv (F x₀)) := by
    rw [Finv_F hx₀]
    exact hasDerivAt_F hx₀_abs
  have h := hdF.of_local_left_inverse (continuousAt_Finv hx₀) (dF_pos hx₀_abs).ne'
    (eventually_F_Finv hx₀)
  rwa [← one_div] at h

private theorem hasDerivAt_phi_Finv {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun v => phi (Finv v)) (1 / wFun x₀) (F x₀) := by
  have hx₀_abs : |x₀| < 1 := abs_lt.mpr hx₀
  have hphi : HasDerivAt phi (dphi x₀) (Finv (F x₀)) := by
    rw [Finv_F hx₀]
    exact hasDerivAt_phi hx₀_abs
  have h := hphi.comp (F x₀) (hasDerivAt_Finv hx₀)
  rwa [dphi_mul_wFun hx₀_abs] at h

private theorem edge_comparison_of_le_of_sum_nonneg {zm zp x0 : ℝ}
    (hzm : -1 < zm) (hle : zm ≤ zp) (hzp : zp < 1) (hsum : 0 ≤ zm + zp)
    (hx0 : x0 ∈ Ico (0 : ℝ) 1) (hF : F x0 = (F zp - F zm) / 2) :
    x0 * phi x0 ≤ (zp - zm) * (phi zp - phi zm) / 4 := by
  have hzm_oo : zm ∈ Ioo (-1 : ℝ) 1 := ⟨hzm, hle.trans_lt hzp⟩
  have hzp_oo : zp ∈ Ioo (-1 : ℝ) 1 := ⟨hzm.trans_le hle, hzp⟩
  have hnzp_oo : -zp ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hx0_oo : x0 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx0.1], hx0.2⟩
  have hnx0_oo : -x0 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx0.2], by linarith [hx0.1]⟩
  have hzp_abs : |zp| < 1 := abs_lt.mpr hzp_oo
  have hx0_abs : |x0| < 1 := abs_lt.mpr hx0_oo
  have hF_le : F zm ≤ F zp := (F_strictMonoOn.le_iff_le hzm_oo hzp_oo).mpr hle
  have hF_nzp_le_zm : F (-zp) ≤ F zm :=
    (F_strictMonoOn.le_iff_le hnzp_oo hzm_oo).mpr (by linarith)
  have hF_nzp : F (-zp) = -F zp := F_odd hzp_abs
  have hF_nx0 : F (-x0) = -F x0 := F_odd hx0_abs
  set a := F x0 with ha_def
  set m0 := (F zp + F zm) / 2 with hm0_def
  have ha_nn : 0 ≤ a := F_nonneg hx0
  have hm0_nn : 0 ≤ m0 := by linarith only [hF_nzp_le_zm, hF_nzp, hm0_def]
  have ha_le_Fzp : a ≤ F zp := by linarith only [hF, hF_nzp_le_zm, hF_nzp]
  -- For m ∈ [0, m0], both m + a and m - a lie in [F(-zp), F(zp)]
  have hm_props : ∀ m ∈ Icc 0 m0,
      ∃ z_m ∈ Ioo (-1 : ℝ) 1, ∃ z_p ∈ Ioo (-1 : ℝ) 1,
        Finv (m - a) = z_m ∧ Finv (m + a) = z_p ∧
        F z_m = m - a ∧ F z_p = m + a ∧ z_m ≤ z_p ∧ |z_m| ≤ z_p := by
    intro m hm
    have hma_mem : m - a ∈ Icc (F (-zp)) (F zp) := by
      refine ⟨?_, ?_⟩
      · linarith only [hm.1, ha_le_Fzp, hF_nzp]
      · linarith only [hm.2, hF, hF_le, hm0_def]
    have hpa_mem : m + a ∈ Icc (F (-zp)) (F zp) := by
      refine ⟨?_, ?_⟩
      · linarith only [hm.1, ha_nn, ha_le_Fzp, hF_nzp]
      · linarith only [hm.2, hF, hm0_def]
    obtain ⟨z_m, hzm_m, hFzm_m⟩ :=
      exists_F_eq_of_mem_Icc hnzp_oo hzp_oo (by linarith) hma_mem
    obtain ⟨z_p, hzp_m, hFzp_m⟩ :=
      exists_F_eq_of_mem_Icc hnzp_oo hzp_oo (by linarith) hpa_mem
    have hFinv_m : Finv (m - a) = z_m := by rw [← hFzm_m, Finv_F hzm_m]
    have hFinv_p : Finv (m + a) = z_p := by rw [← hFzp_m, Finv_F hzp_m]
    have hle_mp : z_m ≤ z_p := by
      rw [← F_strictMonoOn.le_iff_le hzm_m hzp_m, hFzm_m, hFzp_m]
      linarith only [ha_nn]
    have hnzp_m : -z_p ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hzp_m.2], by linarith [hzp_m.1]⟩
    have hle_neg : -z_p ≤ z_m := by
      rw [← F_strictMonoOn.le_iff_le hnzp_m hzm_m, F_odd (abs_lt.mpr hzp_m), hFzp_m, hFzm_m]
      linarith only [hm.1]
    exact ⟨z_m, hzm_m, z_p, hzp_m, hFinv_m, hFinv_p, hFzm_m, hFzp_m, hle_mp,
      abs_le.mpr ⟨hle_neg, hle_mp⟩⟩
  set Ψ : ℝ → ℝ := fun m =>
    (Finv (m + a) - Finv (m - a)) * (phi (Finv (m + a)) - phi (Finv (m - a)))
  set Ψ' : ℝ → ℝ := fun m =>
    (wFun (Finv (m + a)) - wFun (Finv (m - a))) * (phi (Finv (m + a)) - phi (Finv (m - a))) +
      (Finv (m + a) - Finv (m - a)) * (1 / wFun (Finv (m + a)) - 1 / wFun (Finv (m - a)))
  have hdΨ : ∀ m ∈ Icc 0 m0, HasDerivAt Ψ (Ψ' m) m := by
    intro m hm
    obtain ⟨z_m, hzm_m, z_p, hzp_m, hFinv_m, hFinv_p, hFzm_m, hFzp_m, _, _⟩ := hm_props m hm
    have hdm : HasDerivAt (fun t => t - a) 1 m := (hasDerivAt_id m).sub_const a
    have hdp : HasDerivAt (fun t => t + a) 1 m := (hasDerivAt_id m).add_const a
    have hdFinv_m : HasDerivAt (fun t => Finv (t - a)) (wFun (Finv (m - a))) m := by
      have h1 : HasDerivAt Finv (wFun z_m) (m - a) := by
        rw [← hFzm_m]; exact hasDerivAt_Finv hzm_m
      have h2 := h1.comp m hdm
      rwa [mul_one, ← hFinv_m] at h2
    have hdFinv_p : HasDerivAt (fun t => Finv (t + a)) (wFun (Finv (m + a))) m := by
      have h1 : HasDerivAt Finv (wFun z_p) (m + a) := by
        rw [← hFzp_m]; exact hasDerivAt_Finv hzp_m
      have h2 := h1.comp m hdp
      rwa [mul_one, ← hFinv_p] at h2
    have hdphi_m : HasDerivAt (fun t => phi (Finv (t - a))) (1 / wFun (Finv (m - a))) m := by
      have h1 : HasDerivAt (fun v => phi (Finv v)) (1 / wFun z_m) (m - a) := by
        rw [← hFzm_m]; exact hasDerivAt_phi_Finv hzm_m
      have h2 := h1.comp m hdm
      rwa [mul_one, ← hFinv_m] at h2
    have hdphi_p : HasDerivAt (fun t => phi (Finv (t + a))) (1 / wFun (Finv (m + a))) m := by
      have h1 : HasDerivAt (fun v => phi (Finv v)) (1 / wFun z_p) (m + a) := by
        rw [← hFzp_m]; exact hasDerivAt_phi_Finv hzp_m
      have h2 := h1.comp m hdp
      rwa [mul_one, ← hFinv_p] at h2
    exact (hdFinv_p.sub hdFinv_m).mul (hdphi_p.sub hdphi_m)
  have hΨ'_nn : ∀ m ∈ Icc 0 m0, 0 ≤ Ψ' m := by
    intro m hm
    obtain ⟨z_m, hzm_m, z_p, hzp_m, hFinv_m, hFinv_p, _, _, hle_mp, habs_le⟩ := hm_props m hm
    simp only [Ψ', hFinv_m, hFinv_p]
    have hw_m : 0 < wFun z_m := wFun_pos (abs_lt.mpr hzm_m)
    have hw_p : 0 < wFun z_p := wFun_pos (abs_lt.mpr hzp_m)
    have hw_le : wFun z_p ≤ wFun z_m := wFun_le_of_abs_le hzp_m.2 habs_le
    have hphi_le := phi_sub_mul_wFun_le hzm_m.1 hle_mp hzp_m.2
    have hid : (wFun z_p - wFun z_m) * (phi z_p - phi z_m) +
        (z_p - z_m) * (1 / wFun z_p - 1 / wFun z_m) =
        (wFun z_m - wFun z_p) / (wFun z_m * wFun z_p) *
          ((z_p - z_m) - (phi z_p - phi z_m) * wFun z_m * wFun z_p) := by
      have h1 : wFun z_m ≠ 0 := hw_m.ne'
      have h2 : wFun z_p ≠ 0 := hw_p.ne'
      field_simp
      ring
    rw [hid]
    exact mul_nonneg (div_nonneg (sub_nonneg.mpr hw_le) (mul_pos hw_m hw_p).le)
      (sub_nonneg.mpr hphi_le)
  have hmono := monotoneOn_Icc_of_hasDerivAt_nonneg hdΨ hΨ'_nn
  have hle_Ψ : Ψ 0 ≤ Ψ m0 := hmono (left_mem_Icc.mpr hm0_nn) (right_mem_Icc.mpr hm0_nn) hm0_nn
  have hΨ0 : Ψ 0 = 4 * (x0 * phi x0) := by
    have h1 : (0 : ℝ) + a = F x0 := zero_add (F x0)
    have h2 : (0 : ℝ) - a = F (-x0) := by rw [zero_sub, hF_nx0]
    simp only [Ψ, h1, h2, Finv_F hx0_oo, Finv_F hnx0_oo, phi_odd]
    ring
  have hΨm0 : Ψ m0 = (zp - zm) * (phi zp - phi zm) := by
    have h1 : m0 + a = F zp := by simp only [m0, a, hF]; ring
    have h2 : m0 - a = F zm := by simp only [m0, a, hF]; ring
    simp only [Ψ, h1, h2, Finv_F hzp_oo, Finv_F hzm_oo]
  linarith only [hle_Ψ, hΨ0, hΨm0]

/-- `(M)` Lemma 10.8 (l. 3457–3460), inverse-free form: for `z_-, z_+ ∈ (-1, 1)` and `x_0 ∈ [0, 1)`
with `F(x_0) = |F(z_+) - F(z_-)| / 2`,
`x_0 φ(x_0) ≤ (z_+ - z_-) (φ(z_+) - φ(z_-)) / 4`. -/
theorem edge_comparison {zm zp x0 : ℝ} (hzm : |zm| < 1) (hzp : |zp| < 1)
    (hx0 : x0 ∈ Ico (0 : ℝ) 1) (hF : F x0 = |F zp - F zm| / 2) :
    x0 * phi x0 ≤ (zp - zm) * (phi zp - phi zm) / 4 := by
  -- Step 1: WLOG zm ≤ zp by swapping zm and zp
  suffices h_ord : ∀ u v : ℝ, |u| < 1 → |v| < 1 → u ≤ v →
      F x0 = (F v - F u) / 2 → x0 * phi x0 ≤ (v - u) * (phi v - phi u) / 4 by
    rcases le_total zm zp with hle | hle
    · have hF_le : F zm ≤ F zp :=
        (F_strictMonoOn.le_iff_le (abs_lt.mp hzm) (abs_lt.mp hzp)).mpr hle
      rw [abs_of_nonneg (sub_nonneg.mpr hF_le)] at hF
      exact h_ord zm zp hzm hzp hle hF
    · have hF_le : F zp ≤ F zm :=
        (F_strictMonoOn.le_iff_le (abs_lt.mp hzp) (abs_lt.mp hzm)).mpr hle
      have hF' : F x0 = (F zm - F zp) / 2 := by
        rw [hF, ← abs_neg, neg_sub, abs_of_nonneg (sub_nonneg.mpr hF_le)]
      have h := h_ord zp zm hzp hzm hle hF'
      linarith
  intro u v hu hv huv hFuv
  -- Step 2: WLOG 0 ≤ u + v by replacing (u, v) with (-v, -u)
  rcases le_or_gt 0 (u + v) with hsum | hsum
  · exact edge_comparison_of_le_of_sum_nonneg (abs_lt.mp hu).1 huv (abs_lt.mp hv).2 hsum hx0 hFuv
  · have hnv : |-v| < 1 := by rwa [abs_neg]
    have hnu : |-u| < 1 := by rwa [abs_neg]
    have hF_neg : F x0 = (F (-u) - F (-v)) / 2 := by
      rw [F_odd hu, F_odd hv, hFuv]
      ring
    have h := edge_comparison_of_le_of_sum_nonneg (abs_lt.mp hnv).1 (neg_le_neg huv)
      (abs_lt.mp hnu).2 (by linarith) hx0 hF_neg
    rw [phi_odd, phi_odd] at h
    linarith

/-- Combining Lemma 10.8 (`edge_comparison`) with Lemma 10.9 (`tangent : ∀ y ∈ [0, 1), 0 ≤ Γ(ρ, y)`):
for all `z_-, z_+ ∈ (-1, 1)`,
`((F(z_+) - F(z_-)) / 2)^2 + Φ̂(ρ, ((F(z_+) - F(z_-)) / 2)^2) ≤ (z_+ - z_-) (φ(z_+) - φ(z_-)) / 4`. -/
theorem edge_tangent_ineq {ρ zm zp : ℝ} (hzm : |zm| < 1) (hzp : |zp| < 1)
    (htan : ∀ y ∈ Ico (0 : ℝ) 1, 0 ≤ Gamma ρ y) :
    ((F zp - F zm) / 2) ^ 2 + PhiHat ρ (((F zp - F zm) / 2) ^ 2) ≤
      (zp - zm) * (phi zp - phi zm) / 4 := by
  obtain ⟨x0, hx0, hFx0⟩ := exists_F_eq_half_gap hzm hzp
  have hedge := edge_comparison hzm hzp hx0 hFx0
  have hphihat := PhiHat_F_sq_le_PhiF hx0 (htan x0 hx0)
  have hsq : F x0 ^ 2 = ((F zp - F zm) / 2) ^ 2 := by
    rw [hFx0, div_pow, div_pow, sq_abs]
  unfold PhiF at hphihat
  rw [hsq] at hphihat
  linarith

section Cube

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- Pointwise cube calibrated edge inequality (`(M)` (10.5) combined with (10.6), l. 3464, 3616):
if `|u(x)| < 1` for all `x` and `Γ(ρ, y) ≥ 0` on `[0, 1)`, then for every coordinate `i` and point `x`,
`(∂_i F(u)(x))^2 + Φ̂(ρ, (∂_i F(u)(x))^2) ≤ ∂_i u(x) ∂_i φ(u)(x)`. -/
theorem secD_F_sq_add_PhiHat_le {ρ : ℝ} {u : (ι → Bool) → ℝ} (hu : ∀ x, |u x| < 1)
    (htan : ∀ y ∈ Ico (0 : ℝ) 1, 0 ≤ Gamma ρ y) (i : ι) (x : ι → Bool) :
    secD i (fun y => F (u y)) x ^ 2 + PhiHat ρ (secD i (fun y => F (u y)) x ^ 2) ≤
      secD i u x * secD i (fun y => phi (u y)) x := by
  have h := edge_tangent_ineq (hu (Function.update x i false)) (hu (Function.update x i true)) htan
  unfold secD
  have h1 : (u (Function.update x i true) - u (Function.update x i false)) / 2 *
      ((phi (u (Function.update x i true)) - phi (u (Function.update x i false))) / 2) =
      (u (Function.update x i true) - u (Function.update x i false)) *
        (phi (u (Function.update x i true)) - phi (u (Function.update x i false))) / 4 := by ring
  linarith

end Cube

end QStab.Cont

end

-- Source module: QStab.Fourier.HCAux
section

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# Auxiliary lemmas for `QStab.Fourier.Hypercontractive` (blueprint F4, F5)

Owner: worker W3. Everything lives in the namespace `QStab.HC`.

* Splitting off one coordinate: `ocons`, `E_option`, `T_option` (the cube `Option α → Bool` is
  `Bool × (α → Bool)`); transport along `α ≃ β`: `E_comp_equiv`, `T_comp_equiv`; the empty cube;
  and the induction principle `cube_induction` over finite index types (up to equivalence).
* Polynomial (root-free) forms of Cauchy–Schwarz, Hölder and Minkowski in `L²`, `L³` for `E`.
* The inductive steps `hc4_step`, `hc6_step` of Bonami's inequality: with `h = a + x_new b`,
  `T_σ h = T_σ a + σ x_new T_σ b`, the two-point inequalities
  `E_x (A + σ x B)^4 ≤ (A² + B²)²` (`σ² ≤ 1/3`) and `E_x (A + σ x B)^6 ≤ (A² + B²)³` (`σ² ≤ 1/5`),
  then Minkowski in `L²` (resp. `L³`) and the induction hypothesis; and the resulting
  inequalities `hc4_all`, `hc6_all` for every finite index type.
* Combinatorics for the Gaussian domination of Rademacher moments: the even part of
  `(z + β)^{2k}`, and `C(2k,2j) (2k-2j-1)!! ≤ C(k,j) (2k-1)!!`.
* The semigroup law `T_a T_b = T_{ab}` and the level bound `‖T_τ h‖₂² ≤ τ^{2d} ‖h‖₂²`.
-/

namespace QStab

open Finset

open scoped Nat

universe u v

namespace HC

/-! ## Splitting off one coordinate -/

section Split

variable {α : Type u}

/-- Prepend a value `c` for the new coordinate `none` of `Option α`. -/
def ocons (c : Bool) (x : α → Bool) : Option α → Bool := fun o => Option.elim o c x

@[simp] lemma ocons_none (c : Bool) (x : α → Bool) : ocons c x none = c := rfl

@[simp] lemma ocons_some (c : Bool) (x : α → Bool) (i : α) : ocons c x (some i) = x i := rfl

/-- `(Option α → Bool) ≃ Bool × (α → Bool)`. -/
def optCube : (Option α → Bool) ≃ Bool × (α → Bool) where
  toFun y := (y none, fun i => y (some i))
  invFun p := ocons p.1 p.2
  left_inv y := by funext o; cases o <;> rfl
  right_inv _ := rfl

variable [Fintype α] [DecidableEq α]

lemma sum_cube_option (F : (Option α → Bool) → ℝ) :
    ∑ y, F y = ∑ x, F (ocons true x) + ∑ x, F (ocons false x) := by
  rw [← Equiv.sum_comp (optCube (α := α)).symm F, Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

/-- Averaging over `Option α → Bool` = averaging over the new coordinate, then over `α → Bool`. -/
lemma E_option (F : (Option α → Bool) → ℝ) :
    E F = (E (fun x => F (ocons true x)) + E (fun x => F (ocons false x))) / 2 := by
  unfold E
  rw [sum_cube_option, Fintype.card_option, pow_succ]
  field_simp

/-- `T_ρ h = T_ρ a + ρ x_new T_ρ b` with `a, b` the two sections of `h` in the new coordinate. -/
lemma T_option (ρ : ℝ) (h : (Option α → Bool) → ℝ) (c : Bool) (x : α → Bool) :
    T ρ h (ocons c x) = T ρ (fun y => (h (ocons true y) + h (ocons false y)) / 2) x +
      ρ * sgn c * T ρ (fun y => (h (ocons true y) - h (ocons false y)) / 2) x := by
  unfold T
  rw [sum_cube_option]
  simp only [Fintype.prod_option, ocons_none, ocons_some]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  cases c <;> simp [kfac, sgn] <;> ring

variable {β : Type v} [Fintype β] [DecidableEq β]

lemma E_comp_equiv (e : α ≃ β) (g : (β → Bool) → ℝ) :
    E (fun x : α → Bool => g (x ∘ e.symm)) = E g := by
  unfold E
  rw [Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv (e.arrowCongr (Equiv.refl Bool)) _ _ (fun x => rfl)

lemma T_comp_equiv (e : α ≃ β) (ρ : ℝ) (h : (β → Bool) → ℝ) (x : α → Bool) :
    T ρ (fun y : α → Bool => h (y ∘ e.symm)) x = T ρ h (x ∘ e.symm) := by
  unfold T
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl Bool)) _ _ (fun y => ?_)
  congr 1
  exact (Equiv.prod_comp e.symm (fun i => kfac ρ (x i) (y i))).symm

lemma E_of_isEmpty [IsEmpty α] (g : (α → Bool) → ℝ) (x : α → Bool) : E g = g x := by
  unfold E
  rw [Fintype.card_eq_zero, pow_zero, div_one, Fintype.sum_unique]
  congr 1
  exact Subsingleton.elim _ _

lemma T_of_isEmpty [IsEmpty α] (ρ : ℝ) (h : (α → Bool) → ℝ) (x : α → Bool) : T ρ h x = h x := by
  unfold T
  rw [Fintype.sum_unique]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  congr 1
  exact Subsingleton.elim _ _

end Split

/-- Induction over finite index types (with decidable equality), up to equivalence. -/
theorem cube_induction {P : ∀ (α : Type u) [Fintype α] [DecidableEq α], Prop}
    (of_equiv : ∀ (α β : Type u) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β],
      α ≃ β → P α → P β)
    (h_empty : ∀ (α : Type u) [Fintype α] [DecidableEq α] [IsEmpty α], P α)
    (h_option : ∀ (α : Type u) [Fintype α] [DecidableEq α], P α → P (Option α))
    (α : Type u) [Fintype α] [DecidableEq α] : P α := by
  have key : ∀ (γ : Type u) [Finite γ], ∀ [Fintype γ] [DecidableEq γ], P γ := by
    intro γ _
    refine Finite.induction_empty_option
      (P := fun γ => ∀ [Fintype γ] [DecidableEq γ], P γ) ?_ ?_ ?_ γ
    · intro α β e hα _ _
      let _ : Fintype α := Fintype.ofEquiv β e.symm
      let _ : DecidableEq α := Classical.decEq α
      exact of_equiv α β e hα
    · intro _ _
      exact h_empty PEmpty
    · intro α _ hα _ _
      let _ : DecidableEq α := Classical.decEq α
      convert h_option α hα
  exact key α

/-! ## Cauchy–Schwarz, Hölder and Minkowski for `E` (polynomial forms) -/

section Ineq

variable {α : Type u} [Fintype α] [DecidableEq α]

lemma E_nonneg_of {f : (α → Bool) → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ E f := by
  have := E_mono (f := fun _ => (0 : ℝ)) (g := f) hf
  rwa [E_const] at this

lemma eq_zero_of_E_nonpos {f : (α → Bool) → ℝ} (hf : ∀ x, 0 ≤ f x) (h : E f ≤ 0)
    (x : α → Bool) : f x = 0 := by
  by_contra hx
  have hlt : (fun _ => (0 : ℝ)) x < f x := lt_of_le_of_ne (hf x) (Ne.symm hx)
  have := E_lt_of_le_of_lt (f := fun _ => (0 : ℝ)) (g := f) hf x hlt
  rw [E_const] at this
  linarith

lemma E_half_add (f g : (α → Bool) → ℝ) : (E f + E g) / 2 = E (fun x => (f x + g x) / 2) := by
  have h1 := E_smul (1 / 2) (fun x => f x + g x)
  rw [E_add] at h1
  rw [show (fun x => (f x + g x) / 2) = (fun x => 1 / 2 * (f x + g x)) from
    funext fun x => by ring, h1]
  ring

lemma E_finset_sum {κ : Type*} (s : Finset κ) (g : κ → (α → Bool) → ℝ) :
    E (fun x => ∑ j ∈ s, g j x) = ∑ j ∈ s, E (g j) := by
  unfold E
  rw [Finset.sum_comm, Finset.sum_div]

/-- Cauchy–Schwarz for `E`. -/
lemma E_mul_sq_le (u w : (α → Bool) → ℝ) :
    E (fun x => u x * w x) ^ 2 ≤ E (fun x => u x ^ 2) * E (fun x => w x ^ 2) := by
  unfold E
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u w
  rw [div_pow, div_mul_div_comm, ← pow_two]
  exact div_le_div_of_nonneg_right h (by positivity)

/-- Minkowski's inequality in `L²`: `‖u + w‖₂ ≤ ‖u‖₂ + ‖w‖₂` (squared). -/
lemma E_add_sq_le {u w : (α → Bool) → ℝ} {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hu : E (fun x => u x ^ 2) ≤ P ^ 2) (hw : E (fun x => w x ^ 2) ≤ Q ^ 2) :
    E (fun x => (u x + w x) ^ 2) ≤ (P + Q) ^ 2 := by
  have h1 : E (fun x => (u x + w x) ^ 2) =
      E (fun x => u x ^ 2) + 2 * E (fun x => u x * w x) + E (fun x => w x ^ 2) := by
    rw [show (fun x => (u x + w x) ^ 2) =
      (fun x => u x ^ 2 + 2 * (u x * w x) + w x ^ 2) from funext fun x => by ring,
      E_add, E_add, E_smul]
  have hw0 : 0 ≤ E (fun x => w x ^ 2) := E_nonneg_of fun x => sq_nonneg _
  have h2 : E (fun x => u x * w x) ^ 2 ≤ (P * Q) ^ 2 := by
    calc _ ≤ E (fun x => u x ^ 2) * E (fun x => w x ^ 2) := E_mul_sq_le u w
      _ ≤ P ^ 2 * Q ^ 2 := mul_le_mul hu hw hw0 (sq_nonneg _)
      _ = (P * Q) ^ 2 := by ring
  have h3 : E (fun x => u x * w x) ≤ P * Q := by
    nlinarith [mul_nonneg hP hQ]
  rw [h1]
  nlinarith

/-- Hölder's inequality `E[u² w] ≤ ‖u‖₃² ‖w‖₃` for `u, w ≥ 0`. -/
lemma E_sq_mul_le {u w : (α → Bool) → ℝ} (hu0 : ∀ x, 0 ≤ u x) (hw0 : ∀ x, 0 ≤ w x)
    {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hu : E (fun x => u x ^ 3) ≤ P ^ 3) (hw : E (fun x => w x ^ 3) ≤ Q ^ 3) :
    E (fun x => u x ^ 2 * w x) ≤ P ^ 2 * Q := by
  rcases hP.eq_or_lt with rfl | hP'
  · have hz : ∀ x, u x = 0 := fun x => by
      have := eq_zero_of_E_nonpos (f := fun x => u x ^ 3) (fun x => pow_nonneg (hu0 x) 3)
        (by simpa using hu) x
      simpa using this
    simp [hz, E_const]
  rcases hQ.eq_or_lt with rfl | hQ'
  · have hz : ∀ x, w x = 0 := fun x => by
      have := eq_zero_of_E_nonpos (f := fun x => w x ^ 3) (fun x => pow_nonneg (hw0 x) 3)
        (by simpa using hw) x
      simpa using this
    simp [hz, E_const]
  -- AM-GM: `3 X² Y ≤ 2 X³ + Y³` with `X = Q u`, `Y = P w`.
  have key : ∀ x, 3 * P * Q ^ 2 * (u x ^ 2 * w x) ≤ 2 * Q ^ 3 * u x ^ 3 + P ^ 3 * w x ^ 3 := by
    intro x
    have hX := mul_nonneg hQ (hu0 x)
    have hY := mul_nonneg hP (hw0 x)
    nlinarith [mul_nonneg (sq_nonneg (Q * u x - P * w x)) (add_nonneg (add_nonneg hX hX) hY)]
  have h1 := E_mono key
  rw [E_smul, E_add, E_smul, E_smul] at h1
  have h2 : 3 * P * Q ^ 2 * E (fun x => u x ^ 2 * w x) ≤ 3 * P * Q ^ 2 * (P ^ 2 * Q) := by
    have := mul_le_mul_of_nonneg_left hu (by positivity : (0 : ℝ) ≤ 2 * Q ^ 3)
    have := mul_le_mul_of_nonneg_left hw (by positivity : (0 : ℝ) ≤ P ^ 3)
    nlinarith
  exact le_of_mul_le_mul_left h2 (by positivity)

/-- Minkowski's inequality in `L³`: `‖u + w‖₃ ≤ ‖u‖₃ + ‖w‖₃` (cubed), for `u, w ≥ 0`. -/
lemma E_add_cube_le {u w : (α → Bool) → ℝ} (hu0 : ∀ x, 0 ≤ u x) (hw0 : ∀ x, 0 ≤ w x)
    {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hu : E (fun x => u x ^ 3) ≤ P ^ 3) (hw : E (fun x => w x ^ 3) ≤ Q ^ 3) :
    E (fun x => (u x + w x) ^ 3) ≤ (P + Q) ^ 3 := by
  have h1 : E (fun x => (u x + w x) ^ 3) = E (fun x => u x ^ 3) +
      3 * E (fun x => u x ^ 2 * w x) + 3 * E (fun x => w x ^ 2 * u x) + E (fun x => w x ^ 3) := by
    rw [show (fun x => (u x + w x) ^ 3) = (fun x => u x ^ 3 + 3 * (u x ^ 2 * w x) +
      3 * (w x ^ 2 * u x) + w x ^ 3) from funext fun x => by ring,
      E_add, E_add, E_add, E_smul, E_smul]
  have h2 := E_sq_mul_le hu0 hw0 hP hQ hu hw
  have h3 := E_sq_mul_le hw0 hu0 hQ hP hw hu
  rw [h1]
  nlinarith

end Ineq

/-! ## Bonami's inequality for `p = 4, 6` -/

section Bonami

variable {α : Type u} [Fintype α] [DecidableEq α]

/-- An even moment of `T_σ h` on `Option α`, split over the new coordinate. -/
lemma E_T_pow_option (σ : ℝ) (h : (Option α → Bool) → ℝ) (n : ℕ) :
    E (fun x => T σ h x ^ n) = E (fun x =>
      ((T σ (fun y => (h (ocons true y) + h (ocons false y)) / 2) x +
          σ * T σ (fun y => (h (ocons true y) - h (ocons false y)) / 2) x) ^ n +
       (T σ (fun y => (h (ocons true y) + h (ocons false y)) / 2) x -
          σ * T σ (fun y => (h (ocons true y) - h (ocons false y)) / 2) x) ^ n) / 2) := by
  rw [E_option, E_half_add]
  congr 1
  funext x
  rw [T_option, T_option]
  simp only [sgn, if_true, Bool.false_eq_true, if_false]
  ring

/-- `‖h‖₂² = ‖a‖₂² + ‖b‖₂²` for the sections `a, b` of `h` in the new coordinate. -/
lemma E_sq_option (h : (Option α → Bool) → ℝ) :
    E (fun x => h x ^ 2) = E (fun x => ((h (ocons true x) + h (ocons false x)) / 2) ^ 2) +
      E (fun x => ((h (ocons true x) - h (ocons false x)) / 2) ^ 2) := by
  rw [E_option, E_half_add, ← E_add]
  congr 1
  funext x
  ring

lemma hc4_step {σ : ℝ} (hσ : σ ^ 2 ≤ 1 / 3)
    (ih : ∀ g : (α → Bool) → ℝ, E (fun x => T σ g x ^ 4) ≤ E (fun x => g x ^ 2) ^ 2)
    (h : (Option α → Bool) → ℝ) :
    E (fun x => T σ h x ^ 4) ≤ E (fun x => h x ^ 2) ^ 2 := by
  rw [E_T_pow_option, E_sq_option]
  set a : (α → Bool) → ℝ := fun y => (h (ocons true y) + h (ocons false y)) / 2
  set b : (α → Bool) → ℝ := fun y => (h (ocons true y) - h (ocons false y)) / 2
  have hs : 0 ≤ σ ^ 2 := sq_nonneg σ
  have hA : E (fun x => (T σ a x ^ 2) ^ 2) ≤ E (fun x => a x ^ 2) ^ 2 := by
    rw [show (fun x => (T σ a x ^ 2) ^ 2) = (fun x => T σ a x ^ 4) from
      funext fun x => by ring]
    exact ih a
  have hB : E (fun x => (T σ b x ^ 2) ^ 2) ≤ E (fun x => b x ^ 2) ^ 2 := by
    rw [show (fun x => (T σ b x ^ 2) ^ 2) = (fun x => T σ b x ^ 4) from
      funext fun x => by ring]
    exact ih b
  calc _ ≤ E (fun x => (T σ a x ^ 2 + T σ b x ^ 2) ^ 2) := by
        -- two-point inequality: `A⁴ + 6σ²A²B² + σ⁴B⁴ ≤ (A² + B²)²`
        apply E_mono
        intro x
        have hA2 := sq_nonneg (T σ a x)
        have hB2 := sq_nonneg (T σ b x)
        nlinarith [mul_nonneg (mul_nonneg hA2 hB2) (by linarith : (0 : ℝ) ≤ 2 - 6 * σ ^ 2),
          mul_nonneg (pow_nonneg hB2 2) (by nlinarith : (0 : ℝ) ≤ 1 - (σ ^ 2) ^ 2)]
    _ ≤ _ := E_add_sq_le (E_nonneg_of fun x => sq_nonneg _) (E_nonneg_of fun x => sq_nonneg _)
          hA hB

lemma hc6_step {σ : ℝ} (hσ : σ ^ 2 ≤ 1 / 5)
    (ih : ∀ g : (α → Bool) → ℝ, E (fun x => T σ g x ^ 6) ≤ E (fun x => g x ^ 2) ^ 3)
    (h : (Option α → Bool) → ℝ) :
    E (fun x => T σ h x ^ 6) ≤ E (fun x => h x ^ 2) ^ 3 := by
  rw [E_T_pow_option, E_sq_option]
  set a : (α → Bool) → ℝ := fun y => (h (ocons true y) + h (ocons false y)) / 2
  set b : (α → Bool) → ℝ := fun y => (h (ocons true y) - h (ocons false y)) / 2
  have hs : 0 ≤ σ ^ 2 := sq_nonneg σ
  have hA : E (fun x => (T σ a x ^ 2) ^ 3) ≤ E (fun x => a x ^ 2) ^ 3 := by
    rw [show (fun x => (T σ a x ^ 2) ^ 3) = (fun x => T σ a x ^ 6) from
      funext fun x => by ring]
    exact ih a
  have hB : E (fun x => (T σ b x ^ 2) ^ 3) ≤ E (fun x => b x ^ 2) ^ 3 := by
    rw [show (fun x => (T σ b x ^ 2) ^ 3) = (fun x => T σ b x ^ 6) from
      funext fun x => by ring]
    exact ih b
  calc _ ≤ E (fun x => (T σ a x ^ 2 + T σ b x ^ 2) ^ 3) := by
        -- two-point inequality: `A⁶ + 15σ²A⁴B² + 15σ⁴A²B⁴ + σ⁶B⁶ ≤ (A² + B²)³`
        apply E_mono
        intro x
        have hA2 := sq_nonneg (T σ a x)
        have hB2 := sq_nonneg (T σ b x)
        have hs2 : (σ ^ 2) ^ 2 ≤ 1 / 25 := by nlinarith
        have hs3 : (σ ^ 2) ^ 3 ≤ 1 / 125 := by nlinarith
        nlinarith [mul_nonneg (mul_nonneg (pow_nonneg hA2 2) hB2)
            (by linarith : (0 : ℝ) ≤ 3 - 15 * σ ^ 2),
          mul_nonneg (mul_nonneg hA2 (pow_nonneg hB2 2))
            (by linarith : (0 : ℝ) ≤ 3 - 15 * (σ ^ 2) ^ 2),
          mul_nonneg (pow_nonneg hB2 3) (by linarith : (0 : ℝ) ≤ 1 - (σ ^ 2) ^ 3)]
    _ ≤ _ := E_add_cube_le (fun x => sq_nonneg _) (fun x => sq_nonneg _)
          (E_nonneg_of fun x => sq_nonneg _) (E_nonneg_of fun x => sq_nonneg _) hA hB

end Bonami

/-- Bonami's inequality `E (T_σ h)^4 ≤ (E h²)²` for `σ² ≤ 1/3`, on every finite index type. -/
theorem hc4_all {σ : ℝ} (hσ : σ ^ 2 ≤ 1 / 3) (α : Type u) [Fintype α] [DecidableEq α]
    (h : (α → Bool) → ℝ) : E (fun x => T σ h x ^ 4) ≤ E (fun x => h x ^ 2) ^ 2 := by
  revert h
  refine cube_induction (P := fun α [Fintype α] [DecidableEq α] =>
    ∀ h : (α → Bool) → ℝ, E (fun x => T σ h x ^ 4) ≤ E (fun x => h x ^ 2) ^ 2) ?_ ?_ ?_ α
  · intro α β _ _ _ _ e hα h
    have := hα (fun y => h (y ∘ e.symm))
    rw [show (fun x => T σ (fun y => h (y ∘ e.symm)) x ^ 4) = (fun x => T σ h (x ∘ e.symm) ^ 4)
      from funext fun x => by rw [T_comp_equiv e σ h x]] at this
    rwa [E_comp_equiv e (fun z => T σ h z ^ 4), E_comp_equiv e (fun z => h z ^ 2)] at this
  · intro α _ _ _ h
    rw [E_of_isEmpty _ (fun _ => true), E_of_isEmpty _ (fun _ => true), T_of_isEmpty]
    ring_nf
    exact le_refl _
  · intro α _ _ ih h
    exact hc4_step hσ ih h

/-- Bonami's inequality `E (T_σ h)^6 ≤ (E h²)³` for `σ² ≤ 1/5`, on every finite index type. -/
theorem hc6_all {σ : ℝ} (hσ : σ ^ 2 ≤ 1 / 5) (α : Type u) [Fintype α] [DecidableEq α]
    (h : (α → Bool) → ℝ) : E (fun x => T σ h x ^ 6) ≤ E (fun x => h x ^ 2) ^ 3 := by
  revert h
  refine cube_induction (P := fun α [Fintype α] [DecidableEq α] =>
    ∀ h : (α → Bool) → ℝ, E (fun x => T σ h x ^ 6) ≤ E (fun x => h x ^ 2) ^ 3) ?_ ?_ ?_ α
  · intro α β _ _ _ _ e hα h
    have := hα (fun y => h (y ∘ e.symm))
    rw [show (fun x => T σ (fun y => h (y ∘ e.symm)) x ^ 6) = (fun x => T σ h (x ∘ e.symm) ^ 6)
      from funext fun x => by rw [T_comp_equiv e σ h x]] at this
    rwa [E_comp_equiv e (fun z => T σ h z ^ 6), E_comp_equiv e (fun z => h z ^ 2)] at this
  · intro α _ _ _ h
    rw [E_of_isEmpty _ (fun _ => true), E_of_isEmpty _ (fun _ => true), T_of_isEmpty]
    ring_nf
    exact le_refl _
  · intro α _ _ ih h
    exact hc6_step hσ ih h

/-! ## Semigroup law and the level bound -/

section Semigroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The semigroup law `T_a ∘ T_b = T_{ab}`. -/
lemma T_T (a b : ℝ) (h : (ι → Bool) → ℝ) (x : ι → Bool) : T a (T b h) x = T (a * b) h x := by
  rw [fourier_expansion (T a (T b h)) x, fourier_expansion (T (a * b) h) x]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [fc_T, fc_T, fc_T, mul_pow]
  ring

/-- `‖T_τ h‖₂² ≤ τ^{2d} ‖h‖₂²` for `h` supported on Fourier levels `≥ d` and `τ² ≤ 1`. -/
lemma E_T_sq_le_of_level {τ : ℝ} (hτ : τ ^ 2 ≤ 1) (d : ℕ) (h : (ι → Bool) → ℝ)
    (hd : ∀ S : Finset ι, S.card < d → fc h S = 0) :
    E (fun x => T τ h x ^ 2) ≤ (τ ^ 2) ^ d * E (fun x => h x ^ 2) := by
  rw [show (fun x => T τ h x ^ 2) = (fun x => T τ h x * T τ h x) from funext fun x => by ring,
    show (fun x => h x ^ 2) = (fun x => h x * h x) from funext fun x => by ring,
    plancherel, plancherel, Finset.mul_sum]
  refine Finset.sum_le_sum fun S _ => ?_
  rw [fc_T]
  by_cases hS : S.card < d
  · rw [hd S hS]
    simp
  · have hp : (τ ^ 2) ^ S.card ≤ (τ ^ 2) ^ d :=
      pow_le_pow_of_le_one (sq_nonneg τ) hτ (not_lt.mp hS)
    calc τ ^ S.card * fc h S * (τ ^ S.card * fc h S) = (τ ^ 2) ^ S.card * (fc h S * fc h S) := by
          rw [← pow_mul, mul_comm 2 S.card, pow_mul]
          ring
      _ ≤ (τ ^ 2) ^ d * (fc h S * fc h S) := mul_le_mul_of_nonneg_right hp (mul_self_nonneg _)

end Semigroup

/-! ## Combinatorics for Rademacher moments -/

section Comb

lemma sum_range_even_odd (f : ℕ → ℝ) (k : ℕ) :
    ∑ m ∈ range (2 * k + 1), f m =
      ∑ j ∈ range (k + 1), f (2 * j) + ∑ j ∈ range k, f (2 * j + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ (fun j => f (2 * j)) (k + 1),
      Finset.sum_range_succ (fun j => f (2 * j + 1)) k,
      show 2 * k + 1 + 1 = 2 * (k + 1) by ring]
    ring

/-- The even part of `(z + β)^{2k}`: `((z+β)^{2k} + (z-β)^{2k})/2 = Σ_j C(2k,2j) β^{2j} z^{2k-2j}`. -/
lemma even_part_pow (z β : ℝ) (k : ℕ) :
    ((z + β) ^ (2 * k) + (z - β) ^ (2 * k)) / 2 =
      ∑ j ∈ range (k + 1), ((2 * k).choose (2 * j) * β ^ (2 * j)) * z ^ (2 * (k - j)) := by
  have h1 : (z + β) ^ (2 * k) =
      ∑ m ∈ range (2 * k + 1), β ^ m * z ^ (2 * k - m) * ((2 * k).choose m : ℝ) := by
    rw [add_comm, add_pow]
  have h2 : (z - β) ^ (2 * k) =
      ∑ m ∈ range (2 * k + 1), (-β) ^ m * z ^ (2 * k - m) * ((2 * k).choose m : ℝ) := by
    rw [sub_eq_add_neg, add_comm, add_pow]
  rw [h1, h2, ← Finset.sum_add_distrib, Finset.sum_div, sum_range_even_odd]
  have hodd : ∀ j ∈ range k, (β ^ (2 * j + 1) * z ^ (2 * k - (2 * j + 1)) *
      ((2 * k).choose (2 * j + 1) : ℝ) + (-β) ^ (2 * j + 1) * z ^ (2 * k - (2 * j + 1)) *
      ((2 * k).choose (2 * j + 1) : ℝ)) / 2 = 0 := by
    intro j _
    rw [Odd.neg_pow ⟨j, rfl⟩]
    ring
  rw [Finset.sum_eq_zero hodd, add_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Even.neg_pow ⟨j, by ring⟩, show 2 * k - 2 * j = 2 * (k - j) by omega]
  ring

lemma factorial_two_mul_eq (n : ℕ) : (2 * n)! = 2 ^ n * n ! * (2 * n - 1)‼ := by
  cases n with
  | zero => simp
  | succ n =>
    have h := Nat.factorial_eq_mul_doubleFactorial (2 * n + 1)
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, h, show 2 * n + 1 + 1 = 2 * (n + 1) by ring,
      Nat.doubleFactorial_two_mul, show 2 * (n + 1) - 1 = 2 * n + 1 by omega]

/-- `C(2k,2j) (2j-1)!! (2k-2j-1)!! = C(k,j) (2k-1)!!`. -/
lemma choose_mul_dfac_eq (k j : ℕ) (hj : j ≤ k) :
    (2 * k).choose (2 * j) * (2 * j - 1)‼ * (2 * (k - j) - 1)‼ = k.choose j * (2 * k - 1)‼ := by
  have hfac := Nat.choose_mul_factorial_mul_factorial (show 2 * j ≤ 2 * k by omega)
  rw [show 2 * k - 2 * j = 2 * (k - j) by omega, factorial_two_mul_eq, factorial_two_mul_eq,
    factorial_two_mul_eq] at hfac
  have hk := Nat.choose_mul_factorial_mul_factorial hj
  have hpow : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by
    rw [← pow_add]
    congr 1
    omega
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 ^ k * j ! * (k - j)! by positivity)
  calc 2 ^ k * j ! * (k - j)! * ((2 * k).choose (2 * j) * (2 * j - 1)‼ * (2 * (k - j) - 1)‼)
      = (2 * k).choose (2 * j) * (2 ^ j * j ! * (2 * j - 1)‼) *
          (2 ^ (k - j) * (k - j)! * (2 * (k - j) - 1)‼) := by rw [hpow]; ring
    _ = 2 ^ k * k ! * (2 * k - 1)‼ := hfac
    _ = 2 ^ k * j ! * (k - j)! * (k.choose j * (2 * k - 1)‼) := by rw [← hk]; ring

/-- The coefficient comparison `C(2k,2j) (2k-2j-1)!! ≤ C(k,j) (2k-1)!!`. -/
lemma choose_mul_dfac_le (k j : ℕ) (hj : j ≤ k) :
    (2 * k).choose (2 * j) * (2 * (k - j) - 1)‼ ≤ k.choose j * (2 * k - 1)‼ := by
  rw [← choose_mul_dfac_eq k j hj]
  have h1 : 1 ≤ (2 * j - 1)‼ := Nat.doubleFactorial_pos _
  calc (2 * k).choose (2 * j) * (2 * (k - j) - 1)‼
      = (2 * k).choose (2 * j) * 1 * (2 * (k - j) - 1)‼ := by ring
    _ ≤ (2 * k).choose (2 * j) * (2 * j - 1)‼ * (2 * (k - j) - 1)‼ := by gcongr

end Comb

section EvenPart

variable {α : Type u} [Fintype α] [DecidableEq α]

/-- `E[((z+β)^{2k} + (z-β)^{2k})/2] = Σ_j C(2k,2j) β^{2j} E z^{2k-2j}`. -/
lemma E_even_part (z : (α → Bool) → ℝ) (β : ℝ) (k : ℕ) :
    E (fun x => ((z x + β) ^ (2 * k) + (z x - β) ^ (2 * k)) / 2) =
      ∑ j ∈ range (k + 1),
        ((2 * k).choose (2 * j) * β ^ (2 * j)) * E (fun x => z x ^ (2 * (k - j))) := by
  rw [show (fun x => ((z x + β) ^ (2 * k) + (z x - β) ^ (2 * k)) / 2) = (fun x =>
      ∑ j ∈ range (k + 1), ((2 * k).choose (2 * j) * β ^ (2 * j)) * z x ^ (2 * (k - j))) from
      funext fun x => even_part_pow (z x) β k, E_finset_sum]
  simp only [E_smul]

end EvenPart

end HC

end QStab

end

-- Source module: QStab.Fourier.Hypercontractive
section

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# Hypercontractivity for `p = 4, 6` and Rademacher moments (blueprint F4, F5)

Contracts:
* Bonami's hypercontractive inequality `‖T_σ h‖_p ≤ ‖h‖_2` for `(p, σ²) = (4, 1/3), (6, 1/5)`, stated without
  `rpow` as `E (T_σ h)^4 ≤ (E h²)²` and `E (T_σ h)^6 ≤ (E h²)³` ((M) (7.1), [17, Ch. 9]); suggested proof:
  induction over coordinates, the two-point coefficient comparison, Minkowski in `L²`/`L³`.
* The consequence (7.2) for functions supported on Fourier levels `≥ d`.
* Moments of Rademacher sums `Z = Σ_i b_i x_i`: exact `E Z^{2m}` for `m ≤ 5` in power sums
  `σ_p = Σ_i b_i^p` ((M) Lemma 7.5 proof), and `E Z^{2m} ≤ (2m-1)!! (Σ b_i²)^m` ((M) Lemma 7.4).

Proofs (worker W3; helpers in `QStab/Fourier/HCAux.lean`, namespace `QStab.HC`):
* Bonami: induction over the coordinates (`HC.cube_induction`); writing `h = a + x_new b`, one has
  `T_σ h = T_σ a + σ x_new T_σ b`, the two-point inequality bounds the average over `x_new` of
  `(T_σ h)^{2k}` by `((T_σ a)² + (T_σ b)²)^k`, and Minkowski in `L^k` (`k = 2, 3`, polynomial forms
  of Cauchy–Schwarz/Hölder) plus the induction hypothesis give `(E a² + E b²)^k = (E h²)^k`.
* (7.2): `T_ρ = T_σ T_{ρ/σ}` with `σ² = 1/(p-1)` (semigroup law `HC.T_T`, from the Walsh expansion), and
  `E (T_τ h)² = Σ_S τ^{2|S|} ĥ(S)² ≤ τ^{2d} E h²` (`HC.E_T_sq_le_of_level`); `ρ = 0` needs no special case.
* Rademacher moments: induction over the coordinates (`HC.radSum_induction`); adding a coordinate with
  weight `β` gives `E Z^{2k} = Σ_j C(2k,2j) β^{2j} E Z'^{2k-2j}` (odd powers cancel). The exact moments
  follow by `ring`; the Gaussian domination uses `C(2k,2j) (2k-2j-1)!! ≤ C(k,j) (2k-1)!!`
  (`HC.choose_mul_dfac_le`) and the binomial theorem.
-/

namespace QStab

open Finset

universe u

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Hypercontractivity -/

theorem hypercontractive_four {σ : ℝ} (hσ : σ ^ 2 ≤ 1 / 3) (h : (ι → Bool) → ℝ) :
    E (fun x => T σ h x ^ 4) ≤ E (fun x => h x ^ 2) ^ 2 :=
  HC.hc4_all hσ ι h

theorem hypercontractive_six {σ : ℝ} (hσ : σ ^ 2 ≤ 1 / 5) (h : (ι → Bool) → ℝ) :
    E (fun x => T σ h x ^ 6) ≤ E (fun x => h x ^ 2) ^ 3 :=
  HC.hc6_all hσ ι h

/-- (M) (7.2) for `p = 4`: if `ĥ(S) = 0` for `|S| < d` and `3ρ² ≤ 1`, then
`E (T_ρ h)^4 ≤ (3ρ²)^{2d} (E h²)²`. -/
theorem hypercontractive_four_level {ρ : ℝ} (hρ : 3 * ρ ^ 2 ≤ 1) (d : ℕ) (h : (ι → Bool) → ℝ)
    (hd : ∀ S : Finset ι, S.card < d → fc h S = 0) :
    E (fun x => T ρ h x ^ 4) ≤ (3 * ρ ^ 2) ^ (2 * d) * E (fun x => h x ^ 2) ^ 2 := by
  -- `T_ρ = T_σ T_τ` with `σ = √3/3 = 3^{-1/2}` and `τ = √3 ρ`.
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hσ : (Real.sqrt 3 / 3) ^ 2 ≤ 1 / 3 := by
    rw [div_pow, hs3]
    norm_num
  have hτ : (Real.sqrt 3 * ρ) ^ 2 = 3 * ρ ^ 2 := by rw [mul_pow, hs3]
  have hστ : Real.sqrt 3 / 3 * (Real.sqrt 3 * ρ) = ρ := by
    rw [show Real.sqrt 3 / 3 * (Real.sqrt 3 * ρ) = Real.sqrt 3 ^ 2 / 3 * ρ by ring, hs3]
    ring
  have hT : (fun x => T ρ h x ^ 4) =
      (fun x => T (Real.sqrt 3 / 3) (T (Real.sqrt 3 * ρ) h) x ^ 4) := by
    funext x
    rw [HC.T_T, hστ]
  have h1 := hypercontractive_four hσ (T (Real.sqrt 3 * ρ) h)
  have h2 := HC.E_T_sq_le_of_level (τ := Real.sqrt 3 * ρ) (by rw [hτ]; exact hρ) d h hd
  rw [hτ] at h2
  have h0 : 0 ≤ E (fun x => T (Real.sqrt 3 * ρ) h x ^ 2) := HC.E_nonneg_of fun x => sq_nonneg _
  rw [hT]
  calc _ ≤ E (fun x => T (Real.sqrt 3 * ρ) h x ^ 2) ^ 2 := h1
    _ ≤ ((3 * ρ ^ 2) ^ d * E (fun x => h x ^ 2)) ^ 2 := by gcongr
    _ = (3 * ρ ^ 2) ^ (2 * d) * E (fun x => h x ^ 2) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm d 2]

/-- (M) (7.2) for `p = 6`: if `ĥ(S) = 0` for `|S| < d` and `5ρ² ≤ 1`, then
`E (T_ρ h)^6 ≤ (5ρ²)^{3d} (E h²)³`. -/
theorem hypercontractive_six_level {ρ : ℝ} (hρ : 5 * ρ ^ 2 ≤ 1) (d : ℕ) (h : (ι → Bool) → ℝ)
    (hd : ∀ S : Finset ι, S.card < d → fc h S = 0) :
    E (fun x => T ρ h x ^ 6) ≤ (5 * ρ ^ 2) ^ (3 * d) * E (fun x => h x ^ 2) ^ 3 := by
  -- `T_ρ = T_σ T_τ` with `σ = √5/5 = 5^{-1/2}` and `τ = √5 ρ`.
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hσ : (Real.sqrt 5 / 5) ^ 2 ≤ 1 / 5 := by
    rw [div_pow, hs5]
    norm_num
  have hτ : (Real.sqrt 5 * ρ) ^ 2 = 5 * ρ ^ 2 := by rw [mul_pow, hs5]
  have hστ : Real.sqrt 5 / 5 * (Real.sqrt 5 * ρ) = ρ := by
    rw [show Real.sqrt 5 / 5 * (Real.sqrt 5 * ρ) = Real.sqrt 5 ^ 2 / 5 * ρ by ring, hs5]
    ring
  have hT : (fun x => T ρ h x ^ 6) =
      (fun x => T (Real.sqrt 5 / 5) (T (Real.sqrt 5 * ρ) h) x ^ 6) := by
    funext x
    rw [HC.T_T, hστ]
  have h1 := hypercontractive_six hσ (T (Real.sqrt 5 * ρ) h)
  have h2 := HC.E_T_sq_le_of_level (τ := Real.sqrt 5 * ρ) (by rw [hτ]; exact hρ) d h hd
  rw [hτ] at h2
  have h0 : 0 ≤ E (fun x => T (Real.sqrt 5 * ρ) h x ^ 2) := HC.E_nonneg_of fun x => sq_nonneg _
  rw [hT]
  calc _ ≤ E (fun x => T (Real.sqrt 5 * ρ) h x ^ 2) ^ 3 := h1
    _ ≤ ((5 * ρ ^ 2) ^ d * E (fun x => h x ^ 2)) ^ 3 := by gcongr
    _ = (5 * ρ ^ 2) ^ (3 * d) * E (fun x => h x ^ 2) ^ 3 := by
      rw [mul_pow, ← pow_mul, mul_comm d 3]

/-! ## Rademacher sums -/

/-- The Rademacher sum `Z(x) = Σ_i b_i x_i`. -/
def radSum (b : ι → ℝ) (x : ι → Bool) : ℝ :=
  ∑ i, b i * sgn (x i)

/-- Power sums `σ_p = Σ_i b_i^p`. -/
def pow_sum (b : ι → ℝ) (p : ℕ) : ℝ :=
  ∑ i, b i ^ p

namespace HC

section Rad

variable {α : Type u} [Fintype α]

lemma radSum_ocons (b : Option α → ℝ) (c : Bool) (x : α → Bool) :
    radSum b (ocons c x) = radSum (fun i => b (some i)) x + b none * sgn c := by
  simp only [radSum, Fintype.sum_option, ocons_none, ocons_some]
  ring

lemma pow_sum_option (b : Option α → ℝ) (p : ℕ) :
    pow_sum b p = b none ^ p + pow_sum (fun i => b (some i)) p := by
  simp only [pow_sum, Fintype.sum_option]

lemma pow_sum_two_nonneg (b : α → ℝ) : 0 ≤ pow_sum b 2 :=
  Finset.sum_nonneg fun i _ => sq_nonneg (b i)

/-- Adding a coordinate of weight `β = b none`: `E Z^k = E[((Z' + β)^k + (Z' - β)^k)/2]`. -/
lemma E_radSum_pow_option [DecidableEq α] (b : Option α → ℝ) (k : ℕ) :
    E (fun x => radSum b x ^ k) = E (fun x => ((radSum (fun i => b (some i)) x + b none) ^ k +
      (radSum (fun i => b (some i)) x - b none) ^ k) / 2) := by
  rw [E_option, E_half_add]
  congr 1
  funext x
  simp only [radSum_ocons, sgn, if_true, Bool.false_eq_true, if_false, mul_one, mul_neg,
    ← sub_eq_add_neg]

variable {β : Type*} [Fintype β]

lemma radSum_comp_equiv (e : α ≃ β) (b : β → ℝ) (x : α → Bool) :
    radSum (b ∘ e) x = radSum b (x ∘ e.symm) := by
  unfold radSum
  rw [← Equiv.sum_comp e (fun j => b j * sgn ((x ∘ e.symm) j))]
  simp

lemma pow_sum_comp_equiv (e : α ≃ β) (b : β → ℝ) (p : ℕ) : pow_sum (b ∘ e) p = pow_sum b p := by
  unfold pow_sum
  exact Equiv.sum_comp e (fun j => b j ^ p)

end Rad

/-- Induction principle for statements about the moments `k ↦ E Z^k` and power sums `p ↦ σ_p` of a
Rademacher sum, over all finite index types. -/
theorem radSum_induction {Φ : (ℕ → ℝ) → (ℕ → ℝ) → Prop}
    (h_empty : Φ (fun k => (0 : ℝ) ^ k) (fun _ => 0))
    (h_option : ∀ (α : Type u) [Fintype α] [DecidableEq α] (b : Option α → ℝ),
      Φ (fun k => E (fun x => radSum (fun i => b (some i)) x ^ k))
        (pow_sum (fun i => b (some i))) →
      Φ (fun k => E (fun x => radSum b x ^ k)) (pow_sum b))
    (α : Type u) [Fintype α] [DecidableEq α] (b : α → ℝ) :
    Φ (fun k => E (fun x => radSum b x ^ k)) (pow_sum b) := by
  revert b
  refine cube_induction (P := fun α [Fintype α] [DecidableEq α] =>
    ∀ b : α → ℝ, Φ (fun k => E (fun x => radSum b x ^ k)) (pow_sum b)) ?_ ?_ ?_ α
  · intro α β _ _ _ _ e hα b
    have h1 := hα (b ∘ e)
    have hm : (fun k => E (fun x => radSum (b ∘ e) x ^ k)) =
        (fun k => E (fun x => radSum b x ^ k)) := by
      funext k
      rw [← E_comp_equiv e (fun z => radSum b z ^ k)]
      congr 1
      funext x
      rw [radSum_comp_equiv]
    have hp : pow_sum (b ∘ e) = pow_sum b := funext fun p => pow_sum_comp_equiv e b p
    rwa [hm, hp] at h1
  · intro α _ _ _ b
    have hm : (fun k => E (fun x => radSum b x ^ k)) = fun k => (0 : ℝ) ^ k := by
      funext k
      rw [E_of_isEmpty _ (fun _ => true)]
      simp [radSum]
    have hp : pow_sum b = fun _ => 0 := by
      funext p
      simp [pow_sum]
    rw [hm, hp]
    exact h_empty
  · intro α _ _ ih b
    exact h_option α b (ih _)

end HC

theorem E_radSum_pow_two (b : ι → ℝ) : E (fun x => radSum b x ^ 2) = pow_sum b 2 := by
  refine HC.radSum_induction (Φ := fun M s => M 2 = s 2) (by simp) ?_ ι b
  intro α _ _ b ih
  simp only at ih ⊢
  rw [HC.E_radSum_pow_option, HC.pow_sum_option, ← ih]
  generalize radSum (fun i => b (some i)) = z
  rw [show (fun x => ((z x + b none) ^ 2 + (z x - b none) ^ 2) / 2) =
    (fun x => z x ^ 2 + b none ^ 2) from funext fun x => by ring, E_add, E_const]
  ring

theorem E_radSum_pow_four (b : ι → ℝ) :
    E (fun x => radSum b x ^ 4) = 3 * pow_sum b 2 ^ 2 - 2 * pow_sum b 4 := by
  refine HC.radSum_induction (Φ := fun M s => M 4 = 3 * s 2 ^ 2 - 2 * s 4) (by simp) ?_ ι b
  intro α _ _ b ih
  simp only at ih ⊢
  have h2 := E_radSum_pow_two (fun i => b (some i))
  rw [HC.E_radSum_pow_option]
  simp only [HC.pow_sum_option]
  generalize radSum (fun i => b (some i)) = z at ih h2 ⊢
  rw [show (fun x => ((z x + b none) ^ 4 + (z x - b none) ^ 4) / 2) =
    (fun x => z x ^ 4 + 6 * b none ^ 2 * z x ^ 2 + b none ^ 4) from funext fun x => by ring]
  simp only [E_add, E_smul, E_const]
  rw [ih, h2]
  ring

theorem E_radSum_pow_six (b : ι → ℝ) :
    E (fun x => radSum b x ^ 6) =
      15 * pow_sum b 2 ^ 3 - 30 * pow_sum b 2 * pow_sum b 4 + 16 * pow_sum b 6 := by
  refine HC.radSum_induction (Φ := fun M s => M 6 = 15 * s 2 ^ 3 - 30 * s 2 * s 4 + 16 * s 6)
    (by simp) ?_ ι b
  intro α _ _ b ih
  simp only at ih ⊢
  have h2 := E_radSum_pow_two (fun i => b (some i))
  have h4 := E_radSum_pow_four (fun i => b (some i))
  rw [HC.E_radSum_pow_option]
  simp only [HC.pow_sum_option]
  generalize radSum (fun i => b (some i)) = z at ih h2 h4 ⊢
  rw [show (fun x => ((z x + b none) ^ 6 + (z x - b none) ^ 6) / 2) =
    (fun x => z x ^ 6 + 15 * b none ^ 2 * z x ^ 4 + 15 * b none ^ 4 * z x ^ 2 + b none ^ 6) from
    funext fun x => by ring]
  simp only [E_add, E_smul, E_const]
  rw [ih, h2, h4]
  ring

theorem E_radSum_pow_eight (b : ι → ℝ) :
    E (fun x => radSum b x ^ 8) =
      105 * pow_sum b 2 ^ 4 - 420 * pow_sum b 2 ^ 2 * pow_sum b 4 + 140 * pow_sum b 4 ^ 2 +
        448 * pow_sum b 2 * pow_sum b 6 - 272 * pow_sum b 8 := by
  refine HC.radSum_induction (Φ := fun M s => M 8 = 105 * s 2 ^ 4 - 420 * s 2 ^ 2 * s 4 +
    140 * s 4 ^ 2 + 448 * s 2 * s 6 - 272 * s 8) (by simp) ?_ ι b
  intro α _ _ b ih
  simp only at ih ⊢
  have h2 := E_radSum_pow_two (fun i => b (some i))
  have h4 := E_radSum_pow_four (fun i => b (some i))
  have h6 := E_radSum_pow_six (fun i => b (some i))
  rw [HC.E_radSum_pow_option]
  simp only [HC.pow_sum_option]
  generalize radSum (fun i => b (some i)) = z at ih h2 h4 h6 ⊢
  rw [show (fun x => ((z x + b none) ^ 8 + (z x - b none) ^ 8) / 2) =
    (fun x => z x ^ 8 + 28 * b none ^ 2 * z x ^ 6 + 70 * b none ^ 4 * z x ^ 4 +
      28 * b none ^ 6 * z x ^ 2 + b none ^ 8) from funext fun x => by ring]
  simp only [E_add, E_smul, E_const]
  rw [ih, h2, h4, h6]
  ring

theorem E_radSum_pow_ten (b : ι → ℝ) :
    E (fun x => radSum b x ^ 10) =
      945 * pow_sum b 2 ^ 5 - 6300 * pow_sum b 2 ^ 3 * pow_sum b 4 +
        6300 * pow_sum b 2 * pow_sum b 4 ^ 2 + 10080 * pow_sum b 2 ^ 2 * pow_sum b 6 -
        6720 * pow_sum b 4 * pow_sum b 6 - 12240 * pow_sum b 2 * pow_sum b 8 + 7936 * pow_sum b 10 := by
  refine HC.radSum_induction (Φ := fun M s => M 10 = 945 * s 2 ^ 5 - 6300 * s 2 ^ 3 * s 4 +
    6300 * s 2 * s 4 ^ 2 + 10080 * s 2 ^ 2 * s 6 - 6720 * s 4 * s 6 - 12240 * s 2 * s 8 +
    7936 * s 10) (by simp) ?_ ι b
  intro α _ _ b ih
  simp only at ih ⊢
  have h2 := E_radSum_pow_two (fun i => b (some i))
  have h4 := E_radSum_pow_four (fun i => b (some i))
  have h6 := E_radSum_pow_six (fun i => b (some i))
  have h8 := E_radSum_pow_eight (fun i => b (some i))
  rw [HC.E_radSum_pow_option]
  simp only [HC.pow_sum_option]
  generalize radSum (fun i => b (some i)) = z at ih h2 h4 h6 h8 ⊢
  rw [show (fun x => ((z x + b none) ^ 10 + (z x - b none) ^ 10) / 2) =
    (fun x => z x ^ 10 + 45 * b none ^ 2 * z x ^ 8 + 210 * b none ^ 4 * z x ^ 6 +
      210 * b none ^ 6 * z x ^ 4 + 45 * b none ^ 8 * z x ^ 2 + b none ^ 10) from
    funext fun x => by ring]
  simp only [E_add, E_smul, E_const]
  rw [ih, h2, h4, h6, h8]
  ring

/-- Gaussian domination of even moments: `E Z^{2m} ≤ (2m-1)!! (Σ b_i²)^m`. -/
theorem E_radSum_pow_le (b : ι → ℝ) (m : ℕ) :
    E (fun x => radSum b x ^ (2 * m)) ≤ ((2 * m - 1).doubleFactorial : ℝ) * pow_sum b 2 ^ m := by
  refine HC.radSum_induction
    (Φ := fun M s => ∀ k : ℕ, M (2 * k) ≤ ((2 * k - 1).doubleFactorial : ℝ) * s 2 ^ k)
    ?_ ?_ ι b m
  · intro k
    rcases k with _ | k
    · simp
    · simp
  · intro α _ _ b ih k
    simp only at ih ⊢
    rw [HC.E_radSum_pow_option, HC.E_even_part, HC.pow_sum_option, add_pow, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hcoef : ((2 * k).choose (2 * j) : ℝ) * ((2 * (k - j) - 1).doubleFactorial : ℝ) ≤
        (k.choose j : ℝ) * ((2 * k - 1).doubleFactorial : ℝ) := by
      exact_mod_cast HC.choose_mul_dfac_le k j hjk
    have hs := HC.pow_sum_two_nonneg (fun i => b (some i))
    have hβ : 0 ≤ b none ^ (2 * j) := by
      rw [pow_mul]
      positivity
    have hprod : 0 ≤ b none ^ (2 * j) * pow_sum (fun i => b (some i)) 2 ^ (k - j) :=
      mul_nonneg hβ (pow_nonneg hs _)
    calc ((2 * k).choose (2 * j) * b none ^ (2 * j)) *
          E (fun x => radSum (fun i => b (some i)) x ^ (2 * (k - j)))
        ≤ ((2 * k).choose (2 * j) * b none ^ (2 * j)) *
          (((2 * (k - j) - 1).doubleFactorial : ℝ) *
            pow_sum (fun i => b (some i)) 2 ^ (k - j)) :=
          mul_le_mul_of_nonneg_left (ih (k - j)) (mul_nonneg (Nat.cast_nonneg _) hβ)
      _ = ((2 * k).choose (2 * j) * ((2 * (k - j) - 1).doubleFactorial : ℝ)) *
          (b none ^ (2 * j) * pow_sum (fun i => b (some i)) 2 ^ (k - j)) := by ring
      _ ≤ ((k.choose j : ℝ) * ((2 * k - 1).doubleFactorial : ℝ)) *
          (b none ^ (2 * j) * pow_sum (fun i => b (some i)) 2 ^ (k - j)) :=
          mul_le_mul_of_nonneg_right hcoef hprod
      _ = ((2 * k - 1).doubleFactorial : ℝ) * ((b none ^ 2) ^ j *
          pow_sum (fun i => b (some i)) 2 ^ (k - j) * (k.choose j : ℝ)) := by
        rw [← pow_mul]
        ring

end QStab

end

-- Source module: QStab.Stage1.FourierFacts
section

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# Fourier facts and moment bounds for balanced (monotone) Boolean functions
((M) Lemmas 7.3 and 7.4; blueprint A2, A3)

Notation in the contracts: `f` Boolean, balanced (`E f = 0`), `a_i = f̂({i}) = fc f {i}`, `W = W1 f`,
`u = T_ρ f`, `L = radSum (fun i => fc f {i}) = Σ_i a_i x_i`; for monotone `f`, `i0` is a coordinate with the
largest level-one coefficient `a = a_{i0}`, and `α = 1 - a`.
-/

/-!
## Proof infrastructure

Auxiliary lemmas live in the namespace `QStab.FF`: elementary facts about `E`, reflections in one
coordinate (`FF.Inv i g`: `g` does not depend on `x_i`), the sections `secS`/`secD`, the noise operator
(`FF.T_sgn_mul`, `FF.E_T_sq_le`), Rademacher sums, a Hölder inequality (`FF.E_holder`), and the
explicit forms `FF.Pk_two`, `FF.Pk_three` of the polynomials `Pk`.
-/

namespace QStab

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace FF

/-! ### Elementary facts about `E` -/

theorem E_congr {f g : (ι → Bool) → ℝ} (h : ∀ x, f x = g x) : E f = E g := by
  rw [show f = g from funext h]

theorem E_sub (f g : (ι → Bool) → ℝ) : E (fun x => f x - g x) = E f - E g := by
  unfold E; rw [Finset.sum_sub_distrib, sub_div]

theorem E_neg (f : (ι → Bool) → ℝ) : E (fun x => -f x) = -E f := by
  unfold E; rw [Finset.sum_neg_distrib, neg_div]

theorem E_sum {κ : Type*} (s : Finset κ) (g : κ → (ι → Bool) → ℝ) :
    E (fun x => ∑ k ∈ s, g k x) = ∑ k ∈ s, E (g k) := by
  unfold E; rw [Finset.sum_comm, Finset.sum_div]

theorem E_nonneg {f : (ι → Bool) → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ E f :=
  div_nonneg (Finset.sum_nonneg fun x _ => h x) (by positivity)

theorem eq_zero_of_E_le_zero {f : (ι → Bool) → ℝ} (h0 : ∀ x, 0 ≤ f x) (h : E f ≤ 0)
    (x : ι → Bool) : f x = 0 := by
  have hs : ∑ y, f y ≤ 0 := by
    unfold E at h
    rwa [div_le_iff₀ (by positivity), zero_mul] at h
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => h0 y)).1
    (le_antisymm hs (Finset.sum_nonneg fun y _ => h0 y)) x (Finset.mem_univ x)

/-- Cauchy–Schwarz for `E`. -/
theorem E_mul_sq_le (g h : (ι → Bool) → ℝ) :
    E (fun x => g x * h x) ^ 2 ≤ E (fun x => g x ^ 2) * E (fun x => h x ^ 2) := by
  unfold E
  rw [div_pow, div_mul_div_comm, ← pow_two]
  exact div_le_div_of_nonneg_right (Finset.sum_mul_sq_le_sq_mul_sq _ _ _) (by positivity)

/-! ### Signs, characters and reflections -/

theorem sgn_not (b : Bool) : sgn (!b) = -sgn b := by cases b <;> simp [sgn]

theorem sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by cases b <;> simp [sgn]

theorem abs_sgn (b : Bool) : |sgn b| = 1 := by cases b <;> simp [sgn]

omit [Fintype ι] [DecidableEq ι] in
theorem chi_singleton (i : ι) (x : ι → Bool) : chi {i} x = sgn (x i) := by simp [chi]

theorem fc_singleton (f : (ι → Bool) → ℝ) (i : ι) : fc f {i} = E (fun x => f x * sgn (x i)) := by
  unfold fc; simp only [chi_singleton]

/-- The mask of the single coordinate `i`. -/
def maskAt (i : ι) : ι → Bool := fun j => decide (j = i)

omit [Fintype ι] in
theorem reflect_self (i : ι) (x : ι → Bool) : reflectMask (maskAt i) x i = !x i := by
  simp [reflectMask, maskAt]

omit [Fintype ι] in
theorem reflect_ne {i j : ι} (h : j ≠ i) (x : ι → Bool) : reflectMask (maskAt i) x j = x j := by
  simp [reflectMask, maskAt, h]

omit [Fintype ι] in
theorem update_reflect (i : ι) (x : ι → Bool) (b : Bool) :
    Function.update (reflectMask (maskAt i) x) i b = Function.update x i b := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [Function.update_of_ne h, reflect_ne h]

/-- Reflection in a mask, as an involutive equivalence. -/
def reflEquiv (m : ι → Bool) : (ι → Bool) ≃ (ι → Bool) where
  toFun := reflectMask m
  invFun := reflectMask m
  left_inv x := by funext j; simp [reflectMask]
  right_inv x := by funext j; simp [reflectMask]

/-- `g` does not depend on the coordinate `i`. -/
def Inv (i : ι) (g : (ι → Bool) → ℝ) : Prop := ∀ x, g (reflectMask (maskAt i) x) = g x

omit [Fintype ι] in
theorem Inv.mul {i : ι} {g h : (ι → Bool) → ℝ} (hg : Inv i g) (hh : Inv i h) :
    Inv i (fun x => g x * h x) := fun x => by simp only [hg x, hh x]

omit [Fintype ι] in
theorem Inv.add {i : ι} {g h : (ι → Bool) → ℝ} (hg : Inv i g) (hh : Inv i h) :
    Inv i (fun x => g x + h x) := fun x => by simp only [hg x, hh x]

omit [Fintype ι] in
theorem Inv.pow {i : ι} {g : (ι → Bool) → ℝ} (hg : Inv i g) (n : ℕ) :
    Inv i (fun x => g x ^ n) := fun x => by simp only [hg x]

omit [Fintype ι] in
theorem Inv.const_mul {i : ι} {g : (ι → Bool) → ℝ} (hg : Inv i g) (c : ℝ) :
    Inv i (fun x => c * g x) := fun x => by simp only [hg x]

omit [Fintype ι] in
theorem inv_sgn {i j : ι} (h : j ≠ i) : Inv i (fun x => sgn (x j)) := fun x => by
  simp only [reflect_ne h]

/-- The key symmetry fact: `E[x_i g] = 0` if `g` does not depend on `x_i`. -/
theorem E_sgn_mul_eq_zero {i : ι} {g : (ι → Bool) → ℝ} (hg : Inv i g) :
    E (fun x => sgn (x i) * g x) = 0 := by
  have h := E_comp_reflectMask (maskAt i) (fun x => sgn (x i) * g x)
  have hg' : ∀ x, g (reflectMask (maskAt i) x) = g x := hg
  simp only [reflect_self, sgn_not, hg'] at h
  have h2 : E (fun x => -sgn (x i) * g x) = -E (fun x => sgn (x i) * g x) := by
    rw [← E_neg]; exact E_congr fun x => by ring
  linarith

theorem E_sgn (i : ι) : E (fun x : ι → Bool => sgn (x i)) = 0 := by
  have := E_sgn_mul_eq_zero (i := i) (g := fun _ => 1) (fun _ => rfl)
  simpa using this

theorem E_sgn_mul_sgn (i j : ι) :
    E (fun x : ι → Bool => sgn (x j) * sgn (x i)) = if j = i then 1 else 0 := by
  have := E_chi_mul_chi ({j} : Finset ι) {i}
  simpa only [chi_singleton, Finset.singleton_inj] using this

/-! ### Sections -/

omit [Fintype ι] in
theorem decomp (i : ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    f x = secS i f x + sgn (x i) * secD i f x := by
  unfold secS secD
  cases hx : x i
  · have : Function.update x i false = x := by rw [← hx]; exact Function.update_eq_self i x
    rw [this]; simp [sgn]; ring
  · have : Function.update x i true = x := by rw [← hx]; exact Function.update_eq_self i x
    rw [this]; simp [sgn]; ring

omit [Fintype ι] in
theorem inv_secS (i : ι) (f : (ι → Bool) → ℝ) : Inv i (secS i f) := fun x => by
  simp only [secS, update_reflect]

omit [Fintype ι] in
theorem inv_secD (i : ι) (f : (ι → Bool) → ℝ) : Inv i (secD i f) := fun x => by
  simp only [secD, update_reflect]

omit [Fintype ι] in
theorem update_false_le_true (i : ι) (x : ι → Bool) :
    Function.update x i false ≤ Function.update x i true := by
  intro j
  by_cases h : j = i
  · subst h; simp
  · simp [Function.update_of_ne h]

omit [Fintype ι] in
theorem secD_nonneg {f : (ι → Bool) → ℝ} (hmono : Monotone f) (i : ι) (x : ι → Bool) :
    0 ≤ secD i f x := by
  unfold secD
  have := hmono (update_false_le_true i x)
  linarith

omit [Fintype ι] in
theorem secSD_cases {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hmono : Monotone f) (i : ι)
    (x : ι → Bool) :
    (secD i f x = 0 ∧ (secS i f x = 1 ∨ secS i f x = -1)) ∨
      (secD i f x = 1 ∧ secS i f x = 0) := by
  have hle := hmono (update_false_le_true i x)
  unfold secS secD
  rcases hB (Function.update x i true) with h1 | h1 <;>
    rcases hB (Function.update x i false) with h2 | h2 <;>
    rw [h1, h2] at hle ⊢
  · left; norm_num
  · right; norm_num
  · norm_num at hle
  · left; norm_num

theorem E_secD (f : (ι → Bool) → ℝ) (i : ι) : E (secD i f) = fc f {i} := by
  rw [fc_singleton]
  have : ∀ x, f x * sgn (x i) = sgn (x i) * secS i f x + secD i f x := fun x => by
    linear_combination sgn (x i) * decomp i f x + secD i f x * sgn_sq (x i)
  rw [E_congr this, E_add, E_sgn_mul_eq_zero (inv_secS i f), zero_add]

theorem E_secS (f : (ι → Bool) → ℝ) (i : ι) : E (secS i f) = E f := by
  rw [E_congr (decomp i f), E_add, E_sgn_mul_eq_zero (inv_secD i f), add_zero]

theorem E_secS_mul_sgn (f : (ι → Bool) → ℝ) {i j : ι} (h : j ≠ i) :
    E (fun x => secS i f x * sgn (x j)) = fc f {j} := by
  rw [fc_singleton]
  have : ∀ x, f x * sgn (x j) = secS i f x * sgn (x j) + sgn (x i) * (secD i f x * sgn (x j)) :=
    fun x => by linear_combination sgn (x j) * decomp i f x
  rw [E_congr this, E_add, E_sgn_mul_eq_zero ((inv_secD i f).mul (inv_sgn h)), add_zero]

/-! ### The noise operator -/

theorem T_sum {κ : Type*} (ρ : ℝ) (s : Finset κ) (g : κ → (ι → Bool) → ℝ) (x : ι → Bool) :
    T ρ (fun y => ∑ k ∈ s, g k y) x = ∑ k ∈ s, T ρ (g k) x := by
  unfold T
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

theorem T_sub (ρ : ℝ) (f g : (ι → Bool) → ℝ) (x : ι → Bool) :
    T ρ (fun y => f y - g y) x = T ρ f x - T ρ g x := by
  unfold T; simp_rw [mul_sub]; rw [Finset.sum_sub_distrib]

theorem T_radSum (ρ : ℝ) (b : ι → ℝ) (x : ι → Bool) : T ρ (radSum b) x = ρ * radSum b x := by
  have h : radSum b = fun y => ∑ i, b i * sgn (y i) := rfl
  rw [h, T_sum]
  simp_rw [T_smul, T_sgn]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem inv_T (ρ : ℝ) {i : ι} {g : (ι → Bool) → ℝ} (hg : Inv i g) : Inv i (T ρ g) := by
  intro x
  rw [← T_comp_reflectMask]
  have hg' : ∀ y, g (reflectMask (maskAt i) y) = g y := hg
  simp only [hg']

theorem kfac_sum (ρ : ℝ) (a b : Bool) : kfac ρ a b + kfac ρ a (!b) = 1 := by
  cases a <;> cases b <;> simp [kfac] <;> ring

theorem kfac_diff (ρ : ℝ) (a b : Bool) : sgn b * (kfac ρ a b - kfac ρ a (!b)) = ρ * sgn a := by
  cases a <;> cases b <;> simp [kfac, sgn] <;> ring

theorem kernel_reflect (ρ : ℝ) (i : ι) (x y : ι → Bool) :
    (∏ j, kfac ρ (x j) (reflectMask (maskAt i) y j)) =
      kfac ρ (x i) (!y i) * ∏ j ∈ {i}ᶜ, kfac ρ (x j) (y j) := by
  rw [Fintype.prod_eq_mul_prod_compl i, reflect_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [reflect_ne (by simpa using hj)]

/-- `T_ρ (x_i g) = ρ x_i T_ρ g` if `g` does not depend on `x_i`. -/
theorem T_sgn_mul (ρ : ℝ) {i : ι} {g : (ι → Bool) → ℝ} (hg : Inv i g) (x : ι → Bool) :
    T ρ (fun y => sgn (y i) * g y) x = ρ * sgn (x i) * T ρ g x := by
  let K : (ι → Bool) → ℝ := fun y => ∏ j, kfac ρ (x j) (y j)
  let r := reflEquiv (maskAt i)
  have hT1 : T ρ (fun y => sgn (y i) * g y) x = ∑ y, K y * (sgn (y i) * g y) := rfl
  have hT2 : T ρ g x = ∑ y, K y * g y := rfl
  rw [hT1, hT2]
  have h1 : ∑ y, K y * (sgn (y i) * g y) = ∑ y, K (r y) * (sgn ((r y) i) * g (r y)) :=
    (Equiv.sum_comp r (fun y => K y * (sgn (y i) * g y))).symm
  have h2 : ∑ y, K y * g y = ∑ y, K (r y) * g (r y) :=
    (Equiv.sum_comp r (fun y => K y * g y)).symm
  have h3 : ∀ y, K y * (sgn (y i) * g y) + K (r y) * (sgn ((r y) i) * g (r y)) =
      ρ * sgn (x i) * (K y * g y + K (r y) * g (r y)) := by
    intro y
    have hr : r y = reflectMask (maskAt i) y := rfl
    rw [hr, hg y, reflect_self, sgn_not]
    have eK : K y = kfac ρ (x i) (y i) * ∏ j ∈ {i}ᶜ, kfac ρ (x j) (y j) :=
      Fintype.prod_eq_mul_prod_compl i _
    have eK' : K (reflectMask (maskAt i) y) =
        kfac ρ (x i) (!y i) * ∏ j ∈ {i}ᶜ, kfac ρ (x j) (y j) := kernel_reflect ρ i x y
    rw [eK, eK']
    linear_combination (∏ j ∈ {i}ᶜ, kfac ρ (x j) (y j)) * g y * kfac_diff ρ (x i) (y i) -
      ρ * sgn (x i) * (∏ j ∈ {i}ᶜ, kfac ρ (x j) (y j)) * g y * kfac_sum ρ (x i) (y i)
  have h4 : 2 * ∑ y, K y * (sgn (y i) * g y) = ρ * sgn (x i) * (2 * ∑ y, K y * g y) := by
    calc 2 * ∑ y, K y * (sgn (y i) * g y)
        = ∑ y, K y * (sgn (y i) * g y) + ∑ y, K (r y) * (sgn ((r y) i) * g (r y)) := by
          rw [← h1]; ring
      _ = ∑ y, (K y * (sgn (y i) * g y) + K (r y) * (sgn ((r y) i) * g (r y))) := by
          rw [Finset.sum_add_distrib]
      _ = ∑ y, ρ * sgn (x i) * (K y * g y + K (r y) * g (r y)) :=
          Finset.sum_congr rfl fun y _ => h3 y
      _ = ρ * sgn (x i) * (∑ y, K y * g y + ∑ y, K (r y) * g (r y)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ = ρ * sgn (x i) * (2 * ∑ y, K y * g y) := by rw [← h2]; ring
  linarith

theorem T_mem_Icc {ρ : ℝ} (hρ : |ρ| ≤ 1) {g : (ι → Bool) → ℝ} (h0 : ∀ x, 0 ≤ g x)
    (h1 : ∀ x, g x ≤ 1) (x : ι → Bool) : 0 ≤ T ρ g x ∧ T ρ g x ≤ 1 := by
  have hb : IsBounded (fun y => 2 * g y - 1) := fun y => by
    rw [abs_le]; constructor <;> linarith [h0 y, h1 y]
  have := abs_T_le_one hρ hb x
  have e : T ρ (fun y => 2 * g y - 1) x = 2 * T ρ g x - 1 := by
    rw [T_sub ρ (fun y => 2 * g y) (fun _ => 1), T_smul, T_const]
  rw [e, abs_le] at this
  constructor <;> linarith [this.1, this.2]

/-! ### Parseval -/

theorem E_sq_eq (g : (ι → Bool) → ℝ) : E (fun x => g x ^ 2) = ∑ S, fc g S ^ 2 := by
  rw [E_congr (g := fun x => g x * g x) (fun x => sq (g x)), plancherel]
  exact Finset.sum_congr rfl fun S _ => (sq (fc g S)).symm

theorem E_T_sq (ρ : ℝ) (g : (ι → Bool) → ℝ) :
    E (fun x => T ρ g x ^ 2) = ∑ S, (ρ ^ 2) ^ S.card * fc g S ^ 2 := by
  rw [E_sq_eq]
  exact Finset.sum_congr rfl fun S _ => by rw [fc_T]; ring

theorem E_T_sq_le {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1) {g : (ι → Bool) → ℝ} (hg : E g = 0) :
    E (fun x => T ρ g x ^ 2) ≤ ρ ^ 2 * E (fun x => g x ^ 2) := by
  rw [E_T_sq, E_sq_eq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro S _
  rcases Nat.eq_zero_or_pos S.card with h | h
  · rw [Finset.card_eq_zero.1 h, fc_empty, hg]; simp
  · exact mul_le_mul_of_nonneg_right (pow_le_of_le_one (sq_nonneg ρ) hρ (by omega)) (sq_nonneg _)

omit [DecidableEq ι] in
theorem sum_card_one (c : Finset ι → ℝ) :
    ∑ S, (if S.card = 1 then c S else 0) = ∑ i, c {i} := by
  rw [← Finset.sum_filter]
  have : (Finset.univ.filter fun S : Finset ι => S.card = 1) = Finset.univ.powersetCard 1 := by
    rw [Finset.powersetCard_eq_filter, Finset.powerset_univ]
  rw [this, Finset.powersetCard_one, Finset.sum_map]
  rfl

/-! ### Rademacher sums -/

theorem E_radSum_mul_sgn (b : ι → ℝ) (i : ι) : E (fun x => radSum b x * sgn (x i)) = b i := by
  have h : ∀ x, radSum b x * sgn (x i) = ∑ j, b j * (sgn (x j) * sgn (x i)) := fun x => by
    unfold radSum; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [E_congr h, E_sum]
  simp_rw [E_smul, E_sgn_mul_sgn]
  simp

theorem E_mul_radSum (f : (ι → Bool) → ℝ) (b : ι → ℝ) :
    E (fun x => f x * radSum b x) = ∑ i, b i * fc f {i} := by
  have h : ∀ x, f x * radSum b x = ∑ j, b j * (f x * sgn (x j)) := fun x => by
    unfold radSum; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [E_congr h, E_sum]
  simp_rw [E_smul, ← fc_singleton]

theorem E_radSum (b : ι → ℝ) : E (radSum b) = 0 := by
  have h : ∀ x, radSum b x = ∑ j, b j * sgn (x j) := fun x => rfl
  rw [E_congr h, E_sum]
  simp_rw [E_smul, E_sgn]
  simp

omit [DecidableEq ι] in
theorem radSum_not (b : ι → ℝ) (x : ι → Bool) : radSum b (fun i => !x i) = -radSum b x := by
  unfold radSum
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [sgn_not]; ring

theorem E_sq_of_isBoolean {f : (ι → Bool) → ℝ} (hB : IsBoolean f) : E (fun x => f x ^ 2) = 1 := by
  rw [E_congr (g := fun _ => 1) (fun x => by rcases hB x with h | h <;> rw [h] <;> norm_num),
    E_const]

end FF

/-- Monotone functions have nonnegative level-one coefficients. -/
theorem fc_singleton_nonneg_of_monotone {f : (ι → Bool) → ℝ} (hmono : Monotone f) (i : ι) :
    0 ≤ fc f {i} := by
  rw [← FF.E_secD]
  exact FF.E_nonneg (FF.secD_nonneg hmono i)

/-- `|f̂(S)| ≤ 1` for bounded `f`. -/
theorem abs_fc_le_one {f : (ι → Bool) → ℝ} (hf : IsBounded f) (S : Finset ι) : |fc f S| ≤ 1 := by
  have hchi : ∀ x, |chi S x| = 1 := fun x => by
    unfold chi; rw [Finset.abs_prod]; exact Finset.prod_eq_one fun i _ => FF.abs_sgn _
  have hb : ∀ x, |f x * chi S x| ≤ 1 := fun x => by
    rw [abs_mul, hchi, mul_one]; exact hf x
  unfold fc
  rw [abs_le]
  constructor
  · calc (-1 : ℝ) = E (fun _ : ι → Bool => (-1 : ℝ)) := (E_const _).symm
      _ ≤ _ := E_mono fun x => (abs_le.1 (hb x)).1
  · calc E _ ≤ E (fun _ : ι → Bool => (1 : ℝ)) := E_mono fun x => (abs_le.1 (hb x)).2
      _ = 1 := E_const 1

/-- `W₁(f) ≤ 1` for Boolean `f`. -/
theorem W1_le_one {f : (ι → Bool) → ℝ} (hf : IsBoolean f) : W1 f ≤ 1 := by
  unfold W1
  rw [← FF.sum_card_one (fun S => fc f S ^ 2), ← sum_fc_sq_of_isBoolean hf]
  apply Finset.sum_le_sum; intro S _
  split_ifs
  · exact le_rfl
  · exact sq_nonneg _

namespace FF

/-! ### Arithmetic helpers for (M) Lemma 7.3 -/

theorem le_of_sq_le_mul {V α : ℝ} (hV : 0 ≤ V) (hα : 0 ≤ α) (h : V ^ 2 ≤ α * V) : V ≤ α := by
  rcases eq_or_lt_of_le hV with h0 | hpos
  · rw [← h0]; exact hα
  · exact le_of_mul_le_mul_right (by rw [← sq]; exact h) hpos

theorem var_le_sq_sub (m2 m c : ℝ) : m2 - m ^ 2 ≤ m2 - 2 * c * m + c ^ 2 := by
  nlinarith [sq_nonneg (m - c)]

theorem iii_arith {ρ a X1 X2 X3 : ℝ} (h1 : X1 ≤ 9 * ρ ^ 4 * (1 - a) ^ 2)
    (h2 : X2 ≤ ρ ^ 2 * (a - a ^ 2)) (h3 : X3 ≤ ρ ^ 2 * (1 - a)) :
    2 * X1 + 8 * ρ ^ 4 * X2 + 4 * ρ ^ 2 * X3 ≤
      ρ ^ 4 * (1 - a) * (4 + 18 * (1 - a) + 8 * ρ ^ 2) := by
  have hfin : a - a ^ 2 ≤ 1 - a := by nlinarith [sq_nonneg (1 - a)]
  have e2 := mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ 8 * ρ ^ 4)
  have e3 := mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℝ) ≤ 4 * ρ ^ 2)
  have e4 := mul_le_mul_of_nonneg_left hfin (by positivity : (0:ℝ) ≤ 8 * ρ ^ 6)
  nlinarith [e2, e3, e4]

theorem iii_pt_A {us ud a ρ : ℝ} (hud0 : 0 ≤ ud) (hud1 : ud ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (us ^ 2 + ρ ^ 2 * ud ^ 2 - ρ ^ 2 * a ^ 2) ^ 2 ≤ 2 * us ^ 4 + 8 * ρ ^ 4 * (ud - a) ^ 2 := by
  have e : us ^ 2 + ρ ^ 2 * ud ^ 2 - ρ ^ 2 * a ^ 2 = us ^ 2 + ρ ^ 2 * ((ud - a) * (ud + a)) := by
    ring
  rw [e]
  have hb : ((ud - a) * (ud + a)) ^ 2 ≤ 4 * (ud - a) ^ 2 := by
    rw [mul_pow]
    have : (ud + a) ^ 2 ≤ 4 := by nlinarith
    nlinarith [sq_nonneg (ud - a)]
  nlinarith [sq_nonneg (us ^ 2 - ρ ^ 2 * ((ud - a) * (ud + a))),
    mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ ρ ^ 4)]

theorem iii_pt_B {us ud ρ : ℝ} (hud0 : 0 ≤ ud) (hud1 : ud ≤ 1) :
    (2 * ρ * us * ud) ^ 2 ≤ 4 * ρ ^ 2 * us ^ 2 := by
  have : ud ^ 2 ≤ 1 := by nlinarith
  have h := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 4 * ρ ^ 2 * us ^ 2)
  nlinarith [h]

end FF

/-- (M) Lemma 7.3(i): `W ≤ a² + min{α, √3 α^{3/2}}`, written as two bounds. -/
theorem fourierFacts_i {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (_hbal : E f = 0) (hmono : Monotone f)
    {i0 : ι} (_hmax : ∀ j, fc f {j} ≤ fc f {i0}) :
    W1 f ≤ 1 - fc f {i0} + fc f {i0} ^ 2 ∧
      W1 f ≤ fc f {i0} ^ 2 + Real.sqrt (3 * (1 - fc f {i0}) ^ 3) := by
  clear _hmax _hbal
  have hcases := FF.secSD_cases hB hmono i0
  have hEd : E (secD i0 f) = fc f {i0} := FF.E_secD f i0
  set a := fc f {i0} with ha_def
  set s := secS i0 f with hs_def
  set d := secD i0 f with hd_def
  have hs2 : ∀ x, s x ^ 2 = 1 - d x := fun x => by
    rcases hcases x with ⟨h1, h2 | h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> norm_num
  have hd1 : ∀ x, d x ≤ 1 := fun x => by
    rcases hcases x with ⟨h1, _⟩ | ⟨h1, _⟩ <;> norm_num [h1]
  have ha1 : a ≤ 1 := by
    rw [← hEd]
    calc E d ≤ E (fun _ : ι → Bool => (1 : ℝ)) := E_mono hd1
      _ = 1 := E_const 1
  have hα : 0 ≤ 1 - a := by linarith
  have hEs2 : E (fun x => s x ^ 2) = 1 - a := by
    rw [FF.E_congr hs2, FF.E_sub, E_const, hEd]
  set b : ι → ℝ := fun j => if j = i0 then 0 else fc f {j} with hb_def
  set Y := radSum b with hY_def
  set V := pow_sum b 2 with hV_def
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hsY : E (fun x => s x * Y x) = V := by
    rw [FF.E_mul_radSum]
    apply Finset.sum_congr rfl; intro j _
    by_cases hj : j = i0
    · simp [b, hj]
    · rw [FF.fc_singleton, FF.E_secS_mul_sgn f hj]
      simp [b, hj, sq]
  have hY2 : E (fun x => Y x ^ 2) = V := E_radSum_pow_two b
  have hY4 : E (fun x => Y x ^ 4) ≤ 3 * V ^ 2 := by
    rw [E_radSum_pow_four]
    have : 0 ≤ pow_sum b 4 := Finset.sum_nonneg fun j _ => by positivity
    linarith
  have hW : W1 f = a ^ 2 + V := by
    have hpt : ∀ j, fc f {j} ^ 2 = (if j = i0 then a ^ 2 else 0) + b j ^ 2 := fun j => by
      by_cases hj : j = i0
      · rw [hj]; simp [b, ha_def]
      · simp [b, hj]
    unfold W1
    rw [Finset.sum_congr rfl fun j _ => hpt j, Finset.sum_add_distrib]
    simp [V, pow_sum]
  constructor
  · -- `V ≤ α` by Cauchy–Schwarz
    have cs := FF.E_mul_sq_le s Y
    rw [hsY, hEs2, hY2] at cs
    have hVa : V ≤ 1 - a := FF.le_of_sq_le_mul hV0 hα cs
    rw [hW]; linarith
  · have hs3 : ∀ x, s x ^ 2 * (s x * Y x) = s x * Y x := fun x => by
      rcases hcases x with ⟨_, h2 | h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> ring
    have hs4 : ∀ x, (s x ^ 2) ^ 2 = s x ^ 2 := fun x => by
      rcases hcases x with ⟨_, h2 | h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> ring
    set Z := E (fun x => s x ^ 2 * Y x ^ 2) with hZ_def
    have cs2 := FF.E_mul_sq_le (fun x => s x ^ 2) (fun x => s x * Y x)
    rw [FF.E_congr hs3, hsY, FF.E_congr hs4, hEs2,
      FF.E_congr (fun x => mul_pow (s x) (Y x) 2)] at cs2
    have cs3 := FF.E_mul_sq_le (fun x => s x ^ 2) (fun x => Y x ^ 2)
    rw [FF.E_congr hs4, hEs2, ← hZ_def,
      FF.E_congr (fun x => (pow_mul (Y x) 2 2).symm)] at cs3
    -- `V⁴ ≤ α² Z² ≤ 3 α³ V²`
    have h4 : V ^ 2 * V ^ 2 ≤ (3 * (1 - a) ^ 3) * V ^ 2 := by
      have e1 : (V ^ 2) ^ 2 ≤ ((1 - a) * Z) ^ 2 := pow_le_pow_left₀ (sq_nonneg V) cs2 2
      have e2 : (1 - a) ^ 2 * Z ^ 2 ≤ (1 - a) ^ 2 * ((1 - a) * (3 * V ^ 2)) :=
        mul_le_mul_of_nonneg_left (cs3.trans (mul_le_mul_of_nonneg_left hY4 hα)) (sq_nonneg _)
      calc V ^ 2 * V ^ 2 = (V ^ 2) ^ 2 := by ring
        _ ≤ ((1 - a) * Z) ^ 2 := e1
        _ = (1 - a) ^ 2 * Z ^ 2 := by ring
        _ ≤ (1 - a) ^ 2 * ((1 - a) * (3 * V ^ 2)) := e2
        _ = (3 * (1 - a) ^ 3) * V ^ 2 := by ring
    rw [hW]
    rcases eq_or_lt_of_le hV0 with hV | hV
    · rw [← hV]; simp
    · have : V ^ 2 ≤ 3 * (1 - a) ^ 3 := le_of_mul_le_mul_right h4 (by positivity)
      have := Real.abs_le_sqrt this
      rw [abs_of_nonneg hV0] at this
      linarith

namespace FF

/-! ### The level-`≥ 2` part `f - L` and the FKN-type bound -/

/-- For balanced `f`, `f - L` has no Fourier weight on levels `0` and `1`. -/
theorem fc_sub_radSum_eq_zero {f : (ι → Bool) → ℝ} (hbal : E f = 0) (S : Finset ι)
    (hS : S.card ≤ 1) : fc (fun x => f x - radSum (fun i => fc f {i}) x) S = 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hS with h0 | h1
  · rw [Finset.card_eq_zero.1 h0, fc_empty, E_sub, hbal, E_radSum]; simp
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 h1
    rw [fc_singleton, E_congr (fun x => sub_mul (f x) (radSum _ x) (sgn (x i))), E_sub,
      ← fc_singleton, E_radSum_mul_sgn]
    simp

/-- For Boolean `f`, `E (f - L)² = 1 - W`. -/
theorem E_sub_radSum_sq {f : (ι → Bool) → ℝ} (hB : IsBoolean f) :
    E (fun x => (f x - radSum (fun i => fc f {i}) x) ^ 2) = 1 - W1 f := by
  have e : ∀ x, (f x - radSum (fun i => fc f {i}) x) ^ 2 =
      f x ^ 2 + (-2) * (f x * radSum (fun i => fc f {i}) x) +
        radSum (fun i => fc f {i}) x ^ 2 := fun x => by ring
  rw [E_congr e, E_add, E_add, E_smul, E_sq_of_isBoolean hB, E_mul_radSum, E_radSum_pow_two]
  have : ∑ i, fc f {i} * fc f {i} = W1 f := Finset.sum_congr rfl fun i _ => (sq _).symm
  rw [this]
  unfold pow_sum W1
  ring

theorem radSum_reflect (b : ι → ℝ) (i : ι) (x : ι → Bool) :
    radSum b (reflectMask (maskAt i) x) = radSum b x - 2 * b i * sgn (x i) := by
  have h : radSum b (reflectMask (maskAt i) x) - radSum b x = -2 * b i * sgn (x i) := by
    unfold radSum
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · rw [reflect_self, sgn_not]; ring
    · intro j _ hj; rw [reflect_ne hj]; ring
    · intro h; exact absurd (Finset.mem_univ i) h
  linarith

/-- `E[L³ x_i] = 3 b_i σ₂ - 2 b_i³`. -/
theorem E_radSum_cube_mul_sgn (b : ι → ℝ) (i : ι) :
    E (fun x => radSum b x ^ 3 * sgn (x i)) = 3 * b i * pow_sum b 2 - 2 * b i ^ 3 := by
  set L := radSum b with hL
  set Li : (ι → Bool) → ℝ := fun x => L x - b i * sgn (x i) with hLi
  have hInv : Inv i Li := fun x => by
    simp only [Li, L, radSum_reflect, reflect_self, sgn_not]; ring
  have hLi2 : E (fun x => Li x ^ 2) = pow_sum b 2 - b i ^ 2 := by
    have e : ∀ x, Li x ^ 2 = L x ^ 2 + (-2 * b i) * (L x * sgn (x i)) + b i ^ 2 := fun x => by
      simp only [Li]; linear_combination b i ^ 2 * sgn_sq (x i)
    rw [E_congr e, E_add, E_add, E_smul, E_const, E_radSum_pow_two, E_radSum_mul_sgn]; ring
  have e : ∀ x, L x ^ 3 * sgn (x i) =
      sgn (x i) * (Li x ^ 3 + 3 * b i ^ 2 * Li x) + (3 * b i * Li x ^ 2 + b i ^ 3) := fun x => by
    have hL' : L x = Li x + b i * sgn (x i) := by simp only [Li]; ring
    rw [hL']
    linear_combination (3 * Li x ^ 2 * b i + 3 * Li x * b i ^ 2 * sgn (x i) +
      b i ^ 3 * (sgn (x i) ^ 2 + 1)) * sgn_sq (x i)
  rw [E_congr e, E_add, E_sgn_mul_eq_zero ((hInv.pow 3).add (hInv.const_mul (3 * b i ^ 2))),
    zero_add, E_add, E_smul, E_const, hLi2]
  ring

/-- Arithmetic of the FKN-type bound: from `V - X ≤ -2Q`, `Q² ≤ 3XV` deduce `X ≥ (c'/2) V`. -/
theorem ii_arith {W a V X Q : ℝ} (hX0 : 0 ≤ X)
    (hVa : 2 * W * (W - a ^ 2) ≤ V) (hVQ : V - X ≤ -2 * Q) (hQ : Q ^ 2 ≤ 3 * X * V) :
    (1435 / 10000 : ℝ) * W * (W - a ^ 2) ≤ X := by
  by_contra hcon
  rw [not_le] at hcon
  have hκ : X < 287 / 4000 * V := by nlinarith
  have hVpos : 0 < V := by nlinarith
  have h1 : 3713 / 4000 * V < V - X := by linarith
  have h2 : (V - X) ^ 2 ≤ 4 * Q ^ 2 := by
    have := pow_le_pow_left₀ (by linarith) hVQ 2
    linarith [show (-2 * Q) ^ 2 = 4 * Q ^ 2 by ring]
  have h3 : (3713 / 4000 * V) ^ 2 < (V - X) ^ 2 :=
    pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
  have h4 : X * V < 287 / 4000 * V * V := mul_lt_mul_of_pos_right hκ hVpos
  nlinarith

end FF

/-- (M) Lemma 7.3(ii) (FKN-type bound) with `c' = 1435/10000 < c_⋆ = 2(7 - 4√3)`:
`c' W (W - a²) ≤ 1 - W`, where `a = max_i |a_i|`. -/
theorem fourierFacts_ii {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0)
    {a : ℝ} (ha : ∀ j, |fc f {j}| ≤ a) :
    (1435 / 10000 : ℝ) * W1 f * (W1 f - a ^ 2) ≤ 1 - W1 f := by
  have hW1 : W1 f ≤ 1 := W1_le_one hB
  have hR2 := FF.E_sub_radSum_sq hB
  have hRi : ∀ i, E (fun x => (f x - radSum (fun i => fc f {i}) x) * sgn (x i)) = 0 := fun i => by
    have := FF.fc_sub_radSum_eq_zero hbal {i} (by simp)
    rwa [FF.fc_singleton] at this
  set b : ι → ℝ := fun i => fc f {i} with hb_def
  set L := radSum b with hL_def
  set W := W1 f with hW_def
  have hWb : W = pow_sum b 2 := rfl
  set R : (ι → Bool) → ℝ := fun x => f x - L x with hR_def
  set σ4 := pow_sum b 4 with hσ4_def
  set σ6 := pow_sum b 6 with hσ6_def
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun i _ => sq_nonneg _
  -- `m_i = E[L³ x_i]`
  set m : ι → ℝ := fun i => 3 * b i * W - 2 * b i ^ 3 with hm_def
  have hLm : ∀ i, E (fun x => L x ^ 3 * sgn (x i)) = m i := fun i => FF.E_radSum_cube_mul_sgn b i
  set M : (ι → Bool) → ℝ := fun x => L x ^ 3 - radSum m x with hM_def
  -- `E[R L³] = E[R M]`
  have hRm : E (fun x => R x * radSum m x) = 0 := by
    rw [FF.E_mul_radSum]
    exact Finset.sum_eq_zero fun i _ => by rw [FF.fc_singleton, hRi, mul_zero]
  have hRL3 : E (fun x => R x * L x ^ 3) = E (fun x => R x * M x) := by
    have e : ∀ x, R x * L x ^ 3 = R x * M x + R x * radSum m x := fun x => by
      simp only [M]; ring
    rw [FF.E_congr e, E_add, hRm, add_zero]
  -- `E M² = 6W³ - 18Wσ₄ + 12σ₆`
  have hsum_m : pow_sum m 2 = 9 * W ^ 3 - 12 * W * σ4 + 4 * σ6 := by
    have e : ∀ i, m i ^ 2 = 9 * W ^ 2 * b i ^ 2 + (-12 * W) * b i ^ 4 + 4 * b i ^ 6 :=
      fun i => by simp only [m]; ring
    unfold pow_sum
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hσ4_def, hσ6_def, hWb]
    unfold pow_sum
    ring
  have hL3m : E (fun x => L x ^ 3 * radSum m x) = pow_sum m 2 := by
    rw [FF.E_mul_radSum]
    unfold pow_sum
    exact Finset.sum_congr rfl fun i _ => by rw [FF.fc_singleton, hLm, sq]
  have hM2 : E (fun x => M x ^ 2) = 6 * W ^ 3 - 18 * W * σ4 + 12 * σ6 := by
    have e : ∀ x, M x ^ 2 = L x ^ 6 + (-2) * (L x ^ 3 * radSum m x) + radSum m x ^ 2 :=
      fun x => by simp only [M]; ring
    rw [FF.E_congr e, E_add, E_add, E_smul, E_radSum_pow_six, E_radSum_pow_two, hL3m, hsum_m,
      ← hWb]
    ring
  -- power-sum inequalities
  have hb2W : ∀ i, b i ^ 2 ≤ W := fun i =>
    Finset.single_le_sum (f := fun j => b j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have hσ6 : σ6 ≤ W * σ4 := by
    rw [hσ6_def, hσ4_def]; unfold pow_sum
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      calc b i ^ 6 = b i ^ 2 * b i ^ 4 := by ring
        _ ≤ W * b i ^ 4 := mul_le_mul_of_nonneg_right (hb2W i) (by positivity)
  have hσ4a : σ4 ≤ a ^ 2 * W := by
    rw [hσ4_def, hWb]; unfold pow_sum
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      have : b i ^ 2 ≤ a ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (ha i) 2
      calc b i ^ 4 = b i ^ 2 * b i ^ 2 := by ring
        _ ≤ a ^ 2 * b i ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
  have hσ4W : σ4 ≤ W ^ 2 := by
    rw [hσ4_def, sq, hWb]; unfold pow_sum
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      calc b i ^ 4 = b i ^ 2 * b i ^ 2 := by ring
        _ ≤ (∑ j, b j ^ 2) * b i ^ 2 := mul_le_mul_of_nonneg_right (hb2W i) (sq_nonneg _)
  -- the identity `W = E L⁴ + 2 E[R L³] + E[R² L²]`
  have hid : W = (3 * W ^ 2 - 2 * σ4) + 2 * E (fun x => R x * L x ^ 3) +
      E (fun x => R x ^ 2 * L x ^ 2) := by
    have e : ∀ x, L x ^ 2 = L x ^ 4 + 2 * (R x * L x ^ 3) + R x ^ 2 * L x ^ 2 := fun x => by
      simp only [R]
      have hf2 : f x ^ 2 = 1 := by rcases hB x with h | h <;> rw [h] <;> norm_num
      linear_combination (-(L x ^ 2)) * hf2
    have h := FF.E_congr e
    rw [E_radSum_pow_two, E_add, E_add, E_smul, E_radSum_pow_four] at h
    rw [hWb]; linarith
  have hRRLL : 0 ≤ E (fun x => R x ^ 2 * L x ^ 2) := FF.E_nonneg fun x => by positivity
  set Q := E (fun x => R x * L x ^ 3) with hQ_def
  have hCS : Q ^ 2 ≤ (1 - W) * (6 * W ^ 3 - 18 * W * σ4 + 12 * σ6) := by
    have := FF.E_mul_sq_le R M
    rw [← hRL3, hR2, hM2] at this
    exact this
  -- assemble
  have hX0 : 0 ≤ 1 - W := by linarith
  have hV0 : 0 ≤ 2 * (W ^ 2 - σ4) := by linarith
  have hVa : 2 * W * (W - a ^ 2) ≤ 2 * (W ^ 2 - σ4) := by nlinarith
  have hVQ : 2 * (W ^ 2 - σ4) - (1 - W) ≤ -2 * Q := by nlinarith [sq_nonneg (1 - W)]
  have hM2le : 6 * W ^ 3 - 18 * W * σ4 + 12 * σ6 ≤ 3 * (2 * (W ^ 2 - σ4)) := by
    nlinarith [mul_nonneg hV0 hX0]
  have hQ : Q ^ 2 ≤ 3 * (1 - W) * (2 * (W ^ 2 - σ4)) := by
    calc Q ^ 2 ≤ (1 - W) * (6 * W ^ 3 - 18 * W * σ4 + 12 * σ6) := hCS
      _ ≤ (1 - W) * (3 * (2 * (W ^ 2 - σ4))) := mul_le_mul_of_nonneg_left hM2le hX0
      _ = 3 * (1 - W) * (2 * (W ^ 2 - σ4)) := by ring
  exact FF.ii_arith hX0 hVa hVQ hQ

/-- (M) Lemma 7.3(iii): for `0 ≤ ρ ≤ 1/√3`, `Var(u²) ≤ ρ⁴ α (4 + 18α + 8ρ²)`. -/
theorem fourierFacts_iii {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0) (hmono : Monotone f)
    {i0 : ι} (_hmax : ∀ j, fc f {j} ≤ fc f {i0}) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : 3 * ρ ^ 2 ≤ 1) :
    Var (fun x => T ρ f x ^ 2) ≤
      ρ ^ 4 * (1 - fc f {i0}) * (4 + 18 * (1 - fc f {i0}) + 8 * ρ ^ 2) := by
  clear _hmax
  have hcases := FF.secSD_cases hB hmono i0
  have hEd : E (secD i0 f) = fc f {i0} := FF.E_secD f i0
  have hEs : E (secS i0 f) = 0 := by rw [FF.E_secS, hbal]
  have ha0 : 0 ≤ fc f {i0} := fc_singleton_nonneg_of_monotone hmono i0
  have hdec : ∀ x, T ρ f x = T ρ (secS i0 f) x + ρ * sgn (x i0) * T ρ (secD i0 f) x := fun x => by
    calc T ρ f x = T ρ (fun y => secS i0 f y + sgn (y i0) * secD i0 f y) x := by
          congr 1; funext y; exact FF.decomp i0 f y
      _ = T ρ (secS i0 f) x + T ρ (fun y => sgn (y i0) * secD i0 f y) x := T_add ρ _ _ x
      _ = _ := by rw [FF.T_sgn_mul ρ (FF.inv_secD i0 f)]
  have hIs : FF.Inv i0 (T ρ (secS i0 f)) := FF.inv_T ρ (FF.inv_secS i0 f)
  have hId : FF.Inv i0 (T ρ (secD i0 f)) := FF.inv_T ρ (FF.inv_secD i0 f)
  set a := fc f {i0} with ha_def
  set s := secS i0 f with hs_def
  set d := secD i0 f with hd_def
  set Us := T ρ s with hUs_def
  set Ud := T ρ d with hUd_def
  have hρ' : |ρ| ≤ 1 := by rw [abs_of_nonneg hρ0]; nlinarith
  have hρ2 : ρ ^ 2 ≤ 1 := by nlinarith
  have hs2 : ∀ x, s x ^ 2 = 1 - d x := fun x => by
    rcases hcases x with ⟨h1, h2 | h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> norm_num
  have hd2 : ∀ x, d x ^ 2 = d x := fun x => by
    rcases hcases x with ⟨h1, _⟩ | ⟨h1, _⟩ <;> norm_num [h1]
  have hd0 : ∀ x, 0 ≤ d x := fun x => by
    rcases hcases x with ⟨h1, _⟩ | ⟨h1, _⟩ <;> norm_num [h1]
  have hd1 : ∀ x, d x ≤ 1 := fun x => by
    rcases hcases x with ⟨h1, _⟩ | ⟨h1, _⟩ <;> norm_num [h1]
  have ha1 : a ≤ 1 := by
    rw [← hEd]
    calc E d ≤ E (fun _ : ι → Bool => (1 : ℝ)) := E_mono hd1
      _ = 1 := E_const 1
  have hEs2 : E (fun x => s x ^ 2) = 1 - a := by
    rw [FF.E_congr hs2, FF.E_sub, E_const, hEd]
  have hUd01 : ∀ x, 0 ≤ Ud x ∧ Ud x ≤ 1 := FF.T_mem_Icc hρ' hd0 hd1
  -- moments of `Us`
  have hUs4 : E (fun x => Us x ^ 4) ≤ 9 * ρ ^ 4 * (1 - a) ^ 2 := by
    have h := hypercontractive_four_level hρ1 1 s (fun S hS => by
      rw [Finset.card_eq_zero.1 (show S.card = 0 by omega), fc_empty, hEs])
    rw [hEs2] at h
    calc E (fun x => Us x ^ 4) ≤ (3 * ρ ^ 2) ^ (2 * 1) * (1 - a) ^ 2 := h
      _ = 9 * ρ ^ 4 * (1 - a) ^ 2 := by ring
  have hUs2 : E (fun x => Us x ^ 2) ≤ ρ ^ 2 * (1 - a) := by
    have := FF.E_T_sq_le hρ2 hEs
    rwa [hEs2] at this
  -- variance of `Ud`
  have hUd2 : E (fun x => (Ud x - a) ^ 2) ≤ ρ ^ 2 * (a - a ^ 2) := by
    have hsub : ∀ x, Ud x - a = T ρ (fun y => d y - a) x := fun x => by
      rw [FF.T_sub, T_const]
    have hE0 : E (fun y => d y - a) = 0 := by rw [FF.E_sub, E_const, hEd]; ring
    have h := FF.E_T_sq_le hρ2 hE0
    have hvar : E (fun y => (d y - a) ^ 2) = a - a ^ 2 := by
      have : ∀ y, (d y - a) ^ 2 = (1 - 2 * a) * d y + a ^ 2 := fun y => by
        linear_combination hd2 y
      rw [FF.E_congr this, E_add, E_smul, E_const, hEd]; ring
    rw [hvar] at h
    rw [FF.E_congr (fun x => by rw [hsub x])]
    exact h
  -- decomposition of `u²`
  set A : (ι → Bool) → ℝ := fun x => Us x ^ 2 + ρ ^ 2 * Ud x ^ 2 with hA_def
  set B : (ι → Bool) → ℝ := fun x => 2 * ρ * Us x * Ud x with hB_def
  have hIA : FF.Inv i0 A := fun x => by simp only [A, hIs x, hId x]
  have hIB : FF.Inv i0 B := fun x => by simp only [B, hIs x, hId x]
  have hu2 : ∀ x, T ρ f x ^ 2 = A x + sgn (x i0) * B x := fun x => by
    rw [hdec x]; simp only [A, B]
    linear_combination ρ ^ 2 * Ud x ^ 2 * FF.sgn_sq (x i0)
  have hu4 : ∀ x, (T ρ f x ^ 2) ^ 2 = (A x ^ 2 + B x ^ 2) + sgn (x i0) * (2 * (A x * B x)) :=
    fun x => by rw [hu2 x]; linear_combination B x ^ 2 * FF.sgn_sq (x i0)
  have hEu2 : E (fun x => T ρ f x ^ 2) = E A := by
    rw [FF.E_congr hu2, E_add, FF.E_sgn_mul_eq_zero hIB, add_zero]
  have hEu4 : E (fun x => (T ρ f x ^ 2) ^ 2) = E (fun x => A x ^ 2) + E (fun x => B x ^ 2) := by
    rw [FF.E_congr hu4, E_add, FF.E_sgn_mul_eq_zero ((hIA.mul hIB).const_mul 2), add_zero, E_add]
  unfold Var
  rw [hEu4, hEu2]
  -- `Var A ≤ E (A - ρ²a²)²`
  set c := ρ ^ 2 * a ^ 2 with hc_def
  have hvarA : E (fun x => A x ^ 2) - E A ^ 2 ≤ E (fun x => (A x - c) ^ 2) := by
    have : E (fun x => (A x - c) ^ 2) = E (fun x => A x ^ 2) - 2 * c * E A + c ^ 2 := by
      have e : ∀ x, (A x - c) ^ 2 = A x ^ 2 + (-2 * c) * A x + c ^ 2 := fun x => by ring
      rw [FF.E_congr e, E_add, E_add, E_smul, E_const]; ring
    rw [this]; exact FF.var_le_sq_sub _ _ _
  have hEAc : E (fun x => (A x - c) ^ 2) ≤ 2 * E (fun x => Us x ^ 4) +
      8 * ρ ^ 4 * E (fun x => (Ud x - a) ^ 2) := by
    rw [← E_smul, ← E_smul, ← E_add]
    exact E_mono fun x => FF.iii_pt_A (hUd01 x).1 (hUd01 x).2 ha0 ha1
  have hEB : E (fun x => B x ^ 2) ≤ 4 * ρ ^ 2 * E (fun x => Us x ^ 2) := by
    rw [← E_smul]
    exact E_mono fun x => FF.iii_pt_B (hUd01 x).1 (hUd01 x).2
  have := FF.iii_arith hUs4 hUd2 hUs2
  linarith

/-- (M) Lemma 7.3(iv): `E u² ≤ ρ² W + ρ⁴ (1 - W)` for `|ρ| ≤ 1`. -/
theorem fourierFacts_iv {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0) {ρ : ℝ}
    (hρ : |ρ| ≤ 1) :
    E (fun x => T ρ f x ^ 2) ≤ ρ ^ 2 * W1 f + ρ ^ 4 * (1 - W1 f) := by
  have hρ2 : ρ ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg ρ) hρ
  have hsum := sum_fc_sq_of_isBoolean hB
  have hW : W1 f = ∑ S, (if S.card = 1 then fc f S ^ 2 else 0) := by
    unfold W1; rw [FF.sum_card_one (fun S => fc f S ^ 2)]
  rw [FF.E_T_sq]
  have key : ∀ S : Finset ι, (ρ ^ 2) ^ S.card * fc f S ^ 2 ≤
      ρ ^ 4 * fc f S ^ 2 + (ρ ^ 2 - ρ ^ 4) * (if S.card = 1 then fc f S ^ 2 else 0) := by
    intro S
    rcases Nat.lt_or_ge S.card 2 with h | h
    · interval_cases hc : S.card
      · rw [Finset.card_eq_zero.1 hc, fc_empty, hbal]; simp
      · simp only [pow_one, if_true]; ring_nf; exact le_rfl
    · have : S.card ≠ 1 := by omega
      rw [if_neg this, mul_zero, add_zero]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      calc (ρ ^ 2) ^ S.card ≤ (ρ ^ 2) ^ 2 := pow_le_pow_of_le_one (sq_nonneg _) hρ2 h
        _ = ρ ^ 4 := by ring
  calc ∑ S, (ρ ^ 2) ^ S.card * fc f S ^ 2
      ≤ ∑ S, (ρ ^ 4 * fc f S ^ 2 + (ρ ^ 2 - ρ ^ 4) * (if S.card = 1 then fc f S ^ 2 else 0)) :=
        Finset.sum_le_sum fun S _ => key S
    _ = ρ ^ 4 * ∑ S, fc f S ^ 2 +
          (ρ ^ 2 - ρ ^ 4) * ∑ S, (if S.card = 1 then fc f S ^ 2 else 0) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ = ρ ^ 2 * W1 f + ρ ^ 4 * (1 - W1 f) := by rw [hsum, ← hW]; ring

/-- (M) Lemma 7.4, first part: `E L⁴ ≤ E₂(a, W)` and `E L⁶ ≤ E₃(a, W)` for `a = max_i |a_i|` (attained). -/
theorem moments_L {f : (ι → Bool) → ℝ} (_hB : IsBoolean f) {a : ℝ} (ha : ∀ j, |fc f {j}| ≤ a)
    (hatt : ∃ i, |fc f {i}| = a) :
    E (fun x => radSum (fun i => fc f {i}) x ^ 4) ≤ E2 a (W1 f) ∧
      E (fun x => radSum (fun i => fc f {i}) x ^ 6) ≤ E3 a (W1 f) := by
  clear _hB
  obtain ⟨i0, hi0⟩ := hatt
  set b : ι → ℝ := fun i => fc f {i} with hb
  have hW : W1 f = pow_sum b 2 := rfl
  have hb2 : ∀ j, b j ^ 2 ≤ a ^ 2 := fun j => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (ha j) 2
  have hai : b i0 ^ 2 = a ^ 2 := by rw [← sq_abs]; exact congrArg (· ^ 2) hi0
  have hs4 : a ^ 4 ≤ pow_sum b 4 := by
    unfold pow_sum
    have : a ^ 4 = b i0 ^ 4 := by
      rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, hai]
    rw [this]
    exact Finset.single_le_sum (f := fun j => b j ^ 4) (fun j _ => by positivity)
      (Finset.mem_univ i0)
  have hs6 : pow_sum b 6 ≤ a ^ 2 * pow_sum b 4 := by
    unfold pow_sum; rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro j _
    calc b j ^ 6 = b j ^ 2 * b j ^ 4 := by ring
      _ ≤ a ^ 2 * b j ^ 4 := mul_le_mul_of_nonneg_right (hb2 j) (by positivity)
  have hW2 : a ^ 2 ≤ pow_sum b 2 := by
    unfold pow_sum; rw [← hai]
    exact Finset.single_le_sum (f := fun j => b j ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i0)
  constructor
  · rw [E_radSum_pow_four, E2, hW]
    linarith
  · rw [E_radSum_pow_six, E3, hW]
    have h1 : 0 ≤ 30 * pow_sum b 2 - 16 * a ^ 2 := by nlinarith [sq_nonneg a]
    nlinarith [mul_nonneg (sub_nonneg.2 hs4) h1]

namespace FF

/-! ### Tools for (M) Lemma 7.4 -/

omit [Fintype ι] [DecidableEq ι] in
theorem chi_not (S : Finset ι) (x : ι → Bool) :
    chi S (fun i => !x i) = (-1) ^ S.card * chi S x := by
  unfold chi
  simp_rw [sgn_not]
  rw [Finset.prod_neg]

/-- Odd functions have no Fourier weight on even levels. -/
theorem fc_eq_zero_of_odd {h : (ι → Bool) → ℝ} (hodd : ∀ x, h (fun i => !x i) = -h x)
    {S : Finset ι} (hS : Even S.card) : fc h S = 0 := by
  unfold fc
  have e := E_comp_not (fun x => h x * chi S x)
  simp only [hodd, chi_not, hS.neg_one_pow, one_mul] at e
  have : E (fun x => -h x * chi S x) = -E (fun x => h x * chi S x) := by
    rw [← E_neg]; exact E_congr fun x => by ring
  linarith

/-- The `j = 1` term: if `g` has no weight on levels `≤ 1` and `h` none on levels `0, 2`, then
`E[h T_ρ g]² ≤ ρ⁶ E h² E g²` (only levels `≥ 3` contribute). -/
theorem E_mul_T_sq_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {g h : (ι → Bool) → ℝ}
    (hg : ∀ S : Finset ι, S.card ≤ 1 → fc g S = 0)
    (hh : ∀ S : Finset ι, S.card = 0 ∨ S.card = 2 → fc h S = 0) :
    E (fun x => h x * T ρ g x) ^ 2 ≤ ρ ^ 6 * (E (fun x => h x ^ 2) * E (fun x => g x ^ 2)) := by
  rw [plancherel, E_sq_eq, E_sq_eq]
  have hpt : ∀ S : Finset ι, |fc h S * fc (T ρ g) S| ≤ ρ ^ 3 * (|fc h S| * |fc g S|) := by
    intro S
    rw [fc_T, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hρ0 _)]
    rcases Nat.lt_or_ge S.card 3 with h3 | h3
    · interval_cases hc : S.card
      · rw [hg S (by omega)]; simp
      · rw [hg S (by omega)]; simp
      · rw [hh S (Or.inr hc)]; simp
    · have : ρ ^ S.card ≤ ρ ^ 3 := pow_le_pow_of_le_one hρ0 hρ1 h3
      have h0 : 0 ≤ |fc h S| * |fc g S| := by positivity
      nlinarith
  have h1 : |∑ S, fc h S * fc (T ρ g) S| ≤ ρ ^ 3 * ∑ S, |fc h S| * |fc g S| := by
    rw [Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ => hpt S)
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun S => |fc h S|) (fun S => |fc g S|)
  simp only [sq_abs] at h2
  calc (∑ S, fc h S * fc (T ρ g) S) ^ 2 = |∑ S, fc h S * fc (T ρ g) S| ^ 2 := (sq_abs _).symm
    _ ≤ (ρ ^ 3 * ∑ S, |fc h S| * |fc g S|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = ρ ^ 6 * (∑ S, |fc h S| * |fc g S|) ^ 2 := by ring
    _ ≤ ρ ^ 6 * ((∑ S, fc h S ^ 2) * ∑ S, fc g S ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)

/-- Weighted AM–GM with natural weights: `(p+q) x^p y^q ≤ p x^{p+q} + q y^{p+q}`. -/
theorem young_nat {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (p q : ℕ) (hn : 0 < p + q) :
    ((p + q : ℕ) : ℝ) * (x ^ p * y ^ q) ≤ p * x ^ (p + q) + q * y ^ (p + q) := by
  have hn' : (0 : ℝ) < ((p + q : ℕ) : ℝ) := by exact_mod_cast hn
  have hw : (p : ℝ) / ((p + q : ℕ) : ℝ) + (q : ℝ) / ((p + q : ℕ) : ℝ) = 1 := by
    rw [← add_div, div_eq_one_iff_eq hn'.ne']; push_cast; ring
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := (p : ℝ) / ((p + q : ℕ) : ℝ))
    (w₂ := (q : ℝ) / ((p + q : ℕ) : ℝ)) (p₁ := x ^ (p + q)) (p₂ := y ^ (p + q))
    (by positivity) (by positivity) (by positivity) (by positivity) hw
  have e1 : (x ^ (p + q)) ^ ((p : ℝ) / ((p + q : ℕ) : ℝ)) = x ^ p := by
    rw [← Real.rpow_natCast x (p + q), ← Real.rpow_mul hx,
      show ((p + q : ℕ) : ℝ) * ((p : ℝ) / ((p + q : ℕ) : ℝ)) = p by field_simp, Real.rpow_natCast]
  have e2 : (y ^ (p + q)) ^ ((q : ℝ) / ((p + q : ℕ) : ℝ)) = y ^ q := by
    rw [← Real.rpow_natCast y (p + q), ← Real.rpow_mul hy,
      show ((p + q : ℕ) : ℝ) * ((q : ℝ) / ((p + q : ℕ) : ℝ)) = q by field_simp, Real.rpow_natCast]
  rw [e1, e2] at h
  calc ((p + q : ℕ) : ℝ) * (x ^ p * y ^ q)
      ≤ ((p + q : ℕ) : ℝ) * ((p : ℝ) / ((p + q : ℕ) : ℝ) * x ^ (p + q) +
          (q : ℝ) / ((p + q : ℕ) : ℝ) * y ^ (p + q)) := mul_le_mul_of_nonneg_left h hn'.le
    _ = p * x ^ (p + q) + q * y ^ (p + q) := by field_simp

/-- Hölder's inequality for `E` in the form needed by (M) Lemma 7.4. -/
theorem E_holder {X Y : (ι → Bool) → ℝ} {p q : ℕ} (hn : 0 < p + q) {A B : ℝ} (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hX : E (fun x => |X x| ^ (p + q)) ≤ A ^ (p + q))
    (hY : E (fun x => |Y x| ^ (p + q)) ≤ B ^ (p + q)) :
    E (fun x => |X x| ^ p * |Y x| ^ q) ≤ A ^ p * B ^ q := by
  rcases eq_or_lt_of_le hA with hA0 | hApos
  · have h0 : E (fun x => |X x| ^ (p + q)) ≤ 0 := by
      rw [← hA0, zero_pow hn.ne'] at hX; exact hX
    have hX0 : ∀ x, X x = 0 := fun x => by
      have := eq_zero_of_E_le_zero (fun x => by positivity) h0 x
      exact abs_eq_zero.1 ((pow_eq_zero_iff hn.ne').1 this)
    rcases Nat.eq_zero_or_pos p with hp | hp
    · subst hp; simpa using hY
    · have e : ∀ x, |X x| ^ p * |Y x| ^ q = 0 := fun x => by rw [hX0 x]; simp [hp.ne']
      rw [E_congr e, E_const, ← hA0, zero_pow hp.ne', zero_mul]
  rcases eq_or_lt_of_le hB with hB0 | hBpos
  · have h0 : E (fun x => |Y x| ^ (p + q)) ≤ 0 := by
      rw [← hB0, zero_pow hn.ne'] at hY; exact hY
    have hY0 : ∀ x, Y x = 0 := fun x => by
      have := eq_zero_of_E_le_zero (fun x => by positivity) h0 x
      exact abs_eq_zero.1 ((pow_eq_zero_iff hn.ne').1 this)
    rcases Nat.eq_zero_or_pos q with hq | hq
    · subst hq; simpa using hX
    · have e : ∀ x, |X x| ^ p * |Y x| ^ q = 0 := fun x => by rw [hY0 x]; simp [hq.ne']
      rw [E_congr e, E_const, ← hB0, zero_pow hq.ne', mul_zero]
  have hpt : ∀ x, ((p + q : ℕ) : ℝ) * (B ^ p * A ^ q) * (|X x| ^ p * |Y x| ^ q) ≤
      (p * B ^ (p + q)) * |X x| ^ (p + q) + (q * A ^ (p + q)) * |Y x| ^ (p + q) := fun x => by
    have := young_nat (mul_nonneg (abs_nonneg (X x)) hB) (mul_nonneg (abs_nonneg (Y x)) hA)
      p q hn
    calc ((p + q : ℕ) : ℝ) * (B ^ p * A ^ q) * (|X x| ^ p * |Y x| ^ q)
        = ((p + q : ℕ) : ℝ) * ((|X x| * B) ^ p * (|Y x| * A) ^ q) := by ring
      _ ≤ p * (|X x| * B) ^ (p + q) + q * (|Y x| * A) ^ (p + q) := this
      _ = (p * B ^ (p + q)) * |X x| ^ (p + q) + (q * A ^ (p + q)) * |Y x| ^ (p + q) := by ring
  have hE := E_mono hpt
  rw [E_smul, E_add, E_smul, E_smul] at hE
  have h2 : (p * B ^ (p + q)) * E (fun x => |X x| ^ (p + q)) +
      (q * A ^ (p + q)) * E (fun x => |Y x| ^ (p + q)) ≤
      ((p + q : ℕ) : ℝ) * (B ^ p * A ^ q) * (A ^ p * B ^ q) := by
    calc _ ≤ (p * B ^ (p + q)) * A ^ (p + q) + (q * A ^ (p + q)) * B ^ (p + q) :=
          add_le_add (mul_le_mul_of_nonneg_left hX (by positivity))
            (mul_le_mul_of_nonneg_left hY (by positivity))
      _ = _ := by push_cast; ring
  have hpos : 0 < ((p + q : ℕ) : ℝ) * (B ^ p * A ^ q) := by
    have : (0 : ℝ) < ((p + q : ℕ) : ℝ) := by exact_mod_cast hn
    positivity
  exact le_of_mul_le_mul_left (hE.trans h2) hpos

/-- Hölder with even total exponent `n = p + q`. -/
theorem E_mul_pow_le {X Y : (ι → Bool) → ℝ} {p q n : ℕ} (hpq : p + q = n) (hn : Even n)
    (hn0 : 0 < n) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hX : E (fun x => X x ^ n) ≤ A ^ n) (hY : E (fun x => Y x ^ n) ≤ B ^ n) :
    E (fun x => X x ^ p * Y x ^ q) ≤ A ^ p * B ^ q := by
  subst hpq
  have hX' : E (fun x => |X x| ^ (p + q)) ≤ A ^ (p + q) := by
    simpa only [hn.pow_abs] using hX
  have hY' : E (fun x => |Y x| ^ (p + q)) ≤ B ^ (p + q) := by
    simpa only [hn.pow_abs] using hY
  calc E (fun x => X x ^ p * Y x ^ q) ≤ E (fun x => |X x| ^ p * |Y x| ^ q) := E_mono fun x => by
        rw [← abs_pow, ← abs_pow, ← abs_mul]; exact le_abs_self _
    _ ≤ A ^ p * B ^ q := E_holder hn0 hA hB hX' hY'

/-- The `j = 1` term of (M) Lemma 7.4 for `L^{2k+1}` against `R = T_ρ (f - L)`. -/
theorem E_Lpow_mul_R_le {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (k : ℕ) {D : ℝ}
    (hD : E (fun x => radSum (fun i => fc f {i}) x ^ (2 * (2 * k + 1))) ≤ D) :
    E (fun x => radSum (fun i => fc f {i}) x ^ (2 * k + 1) *
        T ρ (fun y => f y - radSum (fun i => fc f {i}) y) x) ≤
      ρ ^ 3 * Real.sqrt (D * (1 - W1 f)) := by
  set L := radSum (fun i => fc f {i}) with hL
  have hpar : ∀ S : Finset ι, S.card = 0 ∨ S.card = 2 →
      fc (fun x => L x ^ (2 * k + 1)) S = 0 := by
    intro S hS
    apply fc_eq_zero_of_odd
    · intro x; simp only [L, radSum_not]; exact Odd.neg_pow ⟨k, rfl⟩ _
    · rcases hS with h | h <;> rw [h]
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  have h := E_mul_T_sq_le hρ0 hρ1 (fc_sub_radSum_eq_zero hbal) hpar
  rw [E_sub_radSum_sq hB] at h
  have hW1 : 0 ≤ 1 - W1 f := sub_nonneg.2 (W1_le_one hB)
  have e : E (fun x => (L x ^ (2 * k + 1)) ^ 2) = E (fun x => L x ^ (2 * (2 * k + 1))) :=
    E_congr fun x => by rw [← pow_mul, mul_comm]
  rw [e] at h
  have h' : E (fun x => L x ^ (2 * k + 1) * T ρ (fun y => f y - L y) x) ^ 2 ≤
      (ρ ^ 3) ^ 2 * (D * (1 - W1 f)) := by
    calc _ ≤ ρ ^ 6 * (E (fun x => L x ^ (2 * (2 * k + 1))) * (1 - W1 f)) := h
      _ ≤ ρ ^ 6 * (D * (1 - W1 f)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hD hW1) (by positivity)
      _ = _ := by ring
  calc _ ≤ |E (fun x => L x ^ (2 * k + 1) * T ρ (fun y => f y - L y) x)| := le_abs_self _
    _ ≤ Real.sqrt ((ρ ^ 3) ^ 2 * (D * (1 - W1 f))) := Real.abs_le_sqrt h'
    _ = ρ ^ 3 * Real.sqrt (D * (1 - W1 f)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

theorem Pk_two (Ek ρ W : ℝ) : Pk 2 Ek ρ W =
    Ek + 4 * ρ ^ 2 * Real.sqrt (15 * W ^ 3 * (1 - W)) +
      (6 * (Ek ^ ((1 : ℝ) / 4)) ^ 2 * (3 * ρ * Real.sqrt (1 - W)) ^ 2 +
        4 * (Ek ^ ((1 : ℝ) / 4)) ^ 1 * (3 * ρ * Real.sqrt (1 - W)) ^ 3 +
        (3 * ρ * Real.sqrt (1 - W)) ^ 4) := by
  unfold Pk dfac
  rw [show Finset.Icc 2 (2 * 2) = {2, 3, 4} from by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [Nat.choose]
  ring

theorem Pk_three (Ek ρ W : ℝ) : Pk 3 Ek ρ W =
    Ek + 6 * ρ ^ 2 * Real.sqrt (945 * W ^ 5 * (1 - W)) +
      (15 * (Ek ^ ((1 : ℝ) / 6)) ^ 4 * (5 * ρ * Real.sqrt (1 - W)) ^ 2 +
        20 * (Ek ^ ((1 : ℝ) / 6)) ^ 3 * (5 * ρ * Real.sqrt (1 - W)) ^ 3 +
        15 * (Ek ^ ((1 : ℝ) / 6)) ^ 2 * (5 * ρ * Real.sqrt (1 - W)) ^ 4 +
        6 * (Ek ^ ((1 : ℝ) / 6)) ^ 1 * (5 * ρ * Real.sqrt (1 - W)) ^ 5 +
        (5 * ρ * Real.sqrt (1 - W)) ^ 6) := by
  unfold Pk dfac
  rw [show Finset.Icc 2 (2 * 3) = {2, 3, 4, 5, 6} from by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  norm_num [Nat.choose]
  ring

end FF

/-- (M) Lemma 7.4, `k = 2`: for `0 ≤ ρ`, `3ρ² ≤ 1`, `E u⁴ ≤ ρ⁴ P₂`. -/
theorem moments_u_four {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0) {a : ℝ}
    (ha : ∀ j, |fc f {j}| ≤ a) (hatt : ∃ i, |fc f {i}| = a) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : 3 * ρ ^ 2 ≤ 1) :
    E (fun x => T ρ f x ^ 4) ≤ ρ ^ 4 * Pk 2 (E2 a (W1 f)) ρ (W1 f) := by
  have hL4 := (moments_L hB ha hatt).1
  have hW1 : W1 f ≤ 1 := W1_le_one hB
  have hg2 := FF.E_sub_radSum_sq hB
  have hρ1' : ρ ≤ 1 := by nlinarith
  have hD : E (fun x => radSum (fun i => fc f {i}) x ^ (2 * (2 * 1 + 1))) ≤ 15 * W1 f ^ 3 := by
    have := E_radSum_pow_le (fun i => fc f {i}) 3
    have h15 : ((2 * 3 - 1).doubleFactorial : ℝ) = 15 := by
      rw [show Nat.doubleFactorial (2 * 3 - 1) = 15 from by decide]; norm_num
    rw [h15] at this
    exact this
  have hj1 := FF.E_Lpow_mul_R_le hB hbal hρ0 hρ1' 1 hD
  set b : ι → ℝ := fun i => fc f {i} with hb_def
  set L := radSum b with hL_def
  set W := W1 f with hW_def
  set g : (ι → Bool) → ℝ := fun y => f y - L y with hg_def
  set R := T ρ g with hR_def
  have hu : ∀ x, T ρ f x = ρ * L x + R x := fun x => by
    calc T ρ f x = T ρ (fun y => L y + g y) x := by congr 1; funext y; simp only [g]; ring
      _ = T ρ L x + T ρ g x := T_add ρ _ _ x
      _ = ρ * L x + R x := by rw [FF.T_radSum]
  -- moments of `R`
  set r := 3 * ρ * Real.sqrt (1 - W) with hr_def
  have hR4 : E (fun x => R x ^ 4) ≤ (ρ * r) ^ 4 := by
    have h := hypercontractive_four_level hρ1 2 g
      (fun S hS => FF.fc_sub_radSum_eq_zero hbal S (by omega))
    rw [hg2] at h
    have hs : Real.sqrt (1 - W) ^ 2 = 1 - W := Real.sq_sqrt (by linarith)
    calc E (fun x => R x ^ 4) ≤ (3 * ρ ^ 2) ^ (2 * 2) * (1 - W) ^ 2 := h
      _ = (ρ * r) ^ 4 := by
          rw [hr_def, show (ρ * (3 * ρ * Real.sqrt (1 - W))) ^ 4 =
            (3 * ρ ^ 2) ^ (2 * 2) * (Real.sqrt (1 - W) ^ 2) ^ 2 by ring, hs]
  -- moments of `L`
  have hE2 : 0 ≤ E2 a W := le_trans (FF.E_nonneg fun x => by positivity) hL4
  set ℓ := E2 a W ^ ((1 : ℝ) / 4) with hℓ_def
  have hℓ0 : 0 ≤ ℓ := Real.rpow_nonneg hE2 _
  have hℓ4 : ℓ ^ 4 = E2 a W := by
    rw [hℓ_def, show (1 : ℝ) / 4 = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.rpow_inv_natCast_pow hE2 (by norm_num)
  have hL4' : E (fun x => L x ^ 4) ≤ ℓ ^ 4 := by rw [hℓ4]; exact hL4
  have hBr : 0 ≤ ρ * r := by positivity
  have hj2 : E (fun x => L x ^ 2 * R x ^ 2) ≤ ℓ ^ 2 * (ρ * r) ^ 2 :=
    FF.E_mul_pow_le (by norm_num) (by decide) (by norm_num) hℓ0 hBr hL4' hR4
  have hj3 : E (fun x => L x ^ 1 * R x ^ 3) ≤ ℓ ^ 1 * (ρ * r) ^ 3 :=
    FF.E_mul_pow_le (by norm_num) (by decide) (by norm_num) hℓ0 hBr hL4' hR4
  have hexp : ∀ x, T ρ f x ^ 4 = ρ ^ 4 * L x ^ 4 + 4 * ρ ^ 3 * (L x ^ (2 * 1 + 1) * R x) +
      6 * ρ ^ 2 * (L x ^ 2 * R x ^ 2) + 4 * ρ * (L x ^ 1 * R x ^ 3) + R x ^ 4 := fun x => by
    rw [hu x]; ring
  rw [FF.E_congr hexp, E_add, E_add, E_add, E_add, E_smul, E_smul, E_smul, E_smul, FF.Pk_two]
  calc ρ ^ 4 * E (fun x => L x ^ 4) + 4 * ρ ^ 3 * E (fun x => L x ^ (2 * 1 + 1) * R x) +
        6 * ρ ^ 2 * E (fun x => L x ^ 2 * R x ^ 2) + 4 * ρ * E (fun x => L x ^ 1 * R x ^ 3) +
        E (fun x => R x ^ 4)
      ≤ ρ ^ 4 * E2 a W + 4 * ρ ^ 3 * (ρ ^ 3 * Real.sqrt (15 * W ^ 3 * (1 - W))) +
        6 * ρ ^ 2 * (ℓ ^ 2 * (ρ * r) ^ 2) + 4 * ρ * (ℓ ^ 1 * (ρ * r) ^ 3) + (ρ * r) ^ 4 := by
        gcongr
    _ = _ := by ring

/-- (M) Lemma 7.4, `k = 3`: for `0 ≤ ρ`, `5ρ² ≤ 1`, `E u⁶ ≤ ρ⁶ P₃`. -/
theorem moments_u_six {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0) {a : ℝ}
    (ha : ∀ j, |fc f {j}| ≤ a) (hatt : ∃ i, |fc f {i}| = a) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : 5 * ρ ^ 2 ≤ 1) :
    E (fun x => T ρ f x ^ 6) ≤ ρ ^ 6 * Pk 3 (E3 a (W1 f)) ρ (W1 f) := by
  have hL6 := (moments_L hB ha hatt).2
  have hW1 : W1 f ≤ 1 := W1_le_one hB
  have hg2 := FF.E_sub_radSum_sq hB
  have hρ1' : ρ ≤ 1 := by nlinarith
  have hD : E (fun x => radSum (fun i => fc f {i}) x ^ (2 * (2 * 2 + 1))) ≤ 945 * W1 f ^ 5 := by
    have := E_radSum_pow_le (fun i => fc f {i}) 5
    have h945 : ((2 * 5 - 1).doubleFactorial : ℝ) = 945 := by
      rw [show Nat.doubleFactorial (2 * 5 - 1) = 945 from by decide]; norm_num
    rw [h945] at this
    exact this
  have hj1 := FF.E_Lpow_mul_R_le hB hbal hρ0 hρ1' 2 hD
  set b : ι → ℝ := fun i => fc f {i} with hb_def
  set L := radSum b with hL_def
  set W := W1 f with hW_def
  set g : (ι → Bool) → ℝ := fun y => f y - L y with hg_def
  set R := T ρ g with hR_def
  have hu : ∀ x, T ρ f x = ρ * L x + R x := fun x => by
    calc T ρ f x = T ρ (fun y => L y + g y) x := by congr 1; funext y; simp only [g]; ring
      _ = T ρ L x + T ρ g x := T_add ρ _ _ x
      _ = ρ * L x + R x := by rw [FF.T_radSum]
  -- moments of `R`
  set r := 5 * ρ * Real.sqrt (1 - W) with hr_def
  have hR6 : E (fun x => R x ^ 6) ≤ (ρ * r) ^ 6 := by
    have h := hypercontractive_six_level hρ1 2 g
      (fun S hS => FF.fc_sub_radSum_eq_zero hbal S (by omega))
    rw [hg2] at h
    have hs : Real.sqrt (1 - W) ^ 2 = 1 - W := Real.sq_sqrt (by linarith)
    calc E (fun x => R x ^ 6) ≤ (5 * ρ ^ 2) ^ (3 * 2) * (1 - W) ^ 3 := h
      _ = (ρ * r) ^ 6 := by
          rw [hr_def, show (ρ * (5 * ρ * Real.sqrt (1 - W))) ^ 6 =
            (5 * ρ ^ 2) ^ (3 * 2) * (Real.sqrt (1 - W) ^ 2) ^ 3 by ring, hs]
  -- moments of `L`
  have hE3 : 0 ≤ E3 a W := le_trans (FF.E_nonneg fun x => by positivity) hL6
  set ℓ := E3 a W ^ ((1 : ℝ) / 6) with hℓ_def
  have hℓ0 : 0 ≤ ℓ := Real.rpow_nonneg hE3 _
  have hℓ6 : ℓ ^ 6 = E3 a W := by
    rw [hℓ_def, show (1 : ℝ) / 6 = ((6 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.rpow_inv_natCast_pow hE3 (by norm_num)
  have hL6' : E (fun x => L x ^ 6) ≤ ℓ ^ 6 := by rw [hℓ6]; exact hL6
  have hBr : 0 ≤ ρ * r := by positivity
  have hj2 : E (fun x => L x ^ 4 * R x ^ 2) ≤ ℓ ^ 4 * (ρ * r) ^ 2 :=
    FF.E_mul_pow_le (by norm_num) (by decide) (by norm_num) hℓ0 hBr hL6' hR6
  have hj3 : E (fun x => L x ^ 3 * R x ^ 3) ≤ ℓ ^ 3 * (ρ * r) ^ 3 :=
    FF.E_mul_pow_le (by norm_num) (by decide) (by norm_num) hℓ0 hBr hL6' hR6
  have hj4 : E (fun x => L x ^ 2 * R x ^ 4) ≤ ℓ ^ 2 * (ρ * r) ^ 4 :=
    FF.E_mul_pow_le (by norm_num) (by decide) (by norm_num) hℓ0 hBr hL6' hR6
  have hj5 : E (fun x => L x ^ 1 * R x ^ 5) ≤ ℓ ^ 1 * (ρ * r) ^ 5 :=
    FF.E_mul_pow_le (by norm_num) (by decide) (by norm_num) hℓ0 hBr hL6' hR6
  have hexp : ∀ x, T ρ f x ^ 6 = ρ ^ 6 * L x ^ 6 + 6 * ρ ^ 5 * (L x ^ (2 * 2 + 1) * R x) +
      15 * ρ ^ 4 * (L x ^ 4 * R x ^ 2) + 20 * ρ ^ 3 * (L x ^ 3 * R x ^ 3) +
      15 * ρ ^ 2 * (L x ^ 2 * R x ^ 4) + 6 * ρ * (L x ^ 1 * R x ^ 5) + R x ^ 6 := fun x => by
    rw [hu x]; ring
  rw [FF.E_congr hexp, E_add, E_add, E_add, E_add, E_add, E_add, E_smul, E_smul, E_smul, E_smul,
    E_smul, E_smul, FF.Pk_three]
  calc ρ ^ 6 * E (fun x => L x ^ 6) + 6 * ρ ^ 5 * E (fun x => L x ^ (2 * 2 + 1) * R x) +
        15 * ρ ^ 4 * E (fun x => L x ^ 4 * R x ^ 2) + 20 * ρ ^ 3 * E (fun x => L x ^ 3 * R x ^ 3) +
        15 * ρ ^ 2 * E (fun x => L x ^ 2 * R x ^ 4) + 6 * ρ * E (fun x => L x ^ 1 * R x ^ 5) +
        E (fun x => R x ^ 6)
      ≤ ρ ^ 6 * E3 a W + 6 * ρ ^ 5 * (ρ ^ 3 * Real.sqrt (945 * W ^ 5 * (1 - W))) +
        15 * ρ ^ 4 * (ℓ ^ 4 * (ρ * r) ^ 2) + 20 * ρ ^ 3 * (ℓ ^ 3 * (ρ * r) ^ 3) +
        15 * ρ ^ 2 * (ℓ ^ 2 * (ρ * r) ^ 4) + 6 * ρ * (ℓ ^ 1 * (ρ * r) ^ 5) + (ρ * r) ^ 6 := by
        gcongr
    _ = _ := by ring

end QStab

end

-- Source module: QStab.Stage2.Cont.Central
section

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# Section 10.5: the central band at mean zero (Lemmas 10.11–10.14 and Proposition 10.10)

Contracts and assembly proofs for `(M)` Section 10.5 (`refs/M/qstability_below_one_v6.txt`,
l. 3580–3798; `(C)` l. 577–586), conditional only on `ScalarHyp ρ` (and therefore independent
of `CertIface.lean`):
* **Lemma 10.11** (`energy_bound_main`, `energy_bound_10_7`, `energy_bound_10_8`, l. 3590–3628):
  for `g = F(T_ρ f)` with `E(T_ρ f) ≤ K(ρ)`,
  `Var g + H_0(g) + Φ̂(ρ, l(g)) ≤ K(ρ)`, hence `(10.7)` and `(10.8)`.
* **Lemma 10.12** (`split_variance_gain`, l. 3647–3687): `C_0 V_0(ρ, g) ≤ Var g - M(ρ)`, with
  equality only if `|T_ρ f(x)| = ρ` for all `x`.
* **Lemma 10.13** (`mean_bound_pointwise`, `mean_bound`, l. 3690–3701): `|R(ρ, x)| ≤ k_0 |Θ(ρ, x)|`
  on `(-1, 1)` (proved here from `ScalarHyp.KA` and parity), hence `|E g| ≤ k_0 √(V_0(ρ, g))`.
* **Lemma 10.14** (`first_level_spread`, l. 3703–3747): `w_1 - l ≤ W / (2 w_1)` and
  `√W ≤ √V_0 + c(g) √(w_1 H_0)`.
* **Spread absorption** (`absorb_spread`, `(10.10)` l. 3753–3784) and **Proposition 10.10**
  (`prop_10_10`, l. 3581–3583, 3749–3798, proved here without `sorry` from Lemmas 10.11, 10.12,
  `absorb_spread`, and `isDictator_of_abs_T_eq`).
-/

namespace QStab.Cont

open Finset Set Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Helper lemmas for expectations on the cube -/

private theorem E_sq_le (X : (ι → Bool) → ℝ) : (E X) ^ 2 ≤ E (fun x => X x ^ 2) := by
  have h := FF.E_mul_sq_le X (fun _ => 1)
  simpa [E_const] using h

private theorem abs_E_le_E_abs (X : (ι → Bool) → ℝ) : |E X| ≤ E (fun x => |X x|) := by
  rw [abs_le]
  refine ⟨?_, E_mono fun x => le_abs_self (X x)⟩
  rw [← FF.E_neg]
  exact E_mono fun x => neg_abs_le (X x)

private theorem E_R_eq_E_F_T {f : (ι → Bool) → ℝ} (hbal : E f = 0) (ρ : ℝ) :
    E (fun x => R ρ (T ρ f x)) = E (fun x => F (T ρ f x)) := by
  have h1 : (fun x => R ρ (T ρ f x)) = fun x => F (T ρ f x) - alpha ρ * T ρ f x := rfl
  rw [h1, FF.E_sub, E_smul, E_T, hbal, mul_zero, sub_zero]

private theorem E_Theta_eq {f : (ι → Bool) → ℝ} (ρ : ℝ) :
    E (fun x => Theta ρ (T ρ f x)) = E (fun x => F (T ρ f x) ^ 2) - M ρ := by
  have h1 : (fun x => Theta ρ (T ρ f x)) = fun x => F (T ρ f x) ^ 2 - M ρ := rfl
  rw [h1, FF.E_sub, E_const]

private theorem E_Theta_sq_eq_V0 {f : (ι → Bool) → ℝ} (ρ : ℝ) :
    E (fun x => Theta ρ (T ρ f x) ^ 2) = V0 ρ (fun x => F (T ρ f x)) := rfl

private theorem E_Z_eq_zero {f : (ι → Bool) → ℝ} {ρ : ℝ}
    (hD : E (fun x => Spec.D (T ρ f x)) = Spec.D ρ) :
    E (fun x => Z ρ (T ρ f x)) = 0 := by
  have h1 : (fun x => Z ρ (T ρ f x)) = fun x => lam ρ * (Spec.D (T ρ f x) - Spec.D ρ) := rfl
  rw [h1, E_smul, FF.E_sub, hD, E_const, sub_self, mul_zero]

private theorem Q_pos_of_abs_ne {ρ x : ℝ} (hs : ScalarHyp ρ) (hx : |x| < 1) (hne : |x| ≠ ρ) :
    0 < Q ρ x := by
  have hmem : |x| ∈ Ico (0 : ℝ) 1 := ⟨abs_nonneg x, hx⟩
  have hpos : 0 < Q ρ |x| := hs.V2 |x| hmem hne
  rcases le_or_gt 0 x with h0 | h0
  · rwa [abs_of_nonneg h0] at hpos
  · rwa [abs_of_neg h0, Q_even ρ hx] at hpos

private theorem Q_nonneg_of_abs_lt_one {ρ x : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hs : ScalarHyp ρ)
    (hx : |x| < 1) : 0 ≤ Q ρ x := by
  by_cases hne : |x| = ρ
  · rcases abs_cases x with ⟨hpos, _⟩ | ⟨hneg, _⟩
    · have h1 : x = ρ := by linarith
      rw [h1]
      exact (Qw_self (varpi ρ) hρ.1.ne').ge
    · have h1 : x = -ρ := by linarith
      rw [h1, Q_even ρ (by rw [abs_of_pos hρ.1]; exact hρ.2)]
      exact (Qw_self (varpi ρ) hρ.1.ne').ge
  · exact (Q_pos_of_abs_ne hs hx hne).le

/-! ## Lemma 10.11: the energy bound (`(M)` l. 3590–3628) -/

/-- `(M)` Lemma 10.11 first claim (l. 3592): for balanced Boolean `f`, `ρ ∈ (0, 1)` satisfying
`ScalarHyp ρ`, and `E(T_ρ f) ≤ K(ρ)`, the transformed function `g = F(T_ρ f)` satisfies
`Var g + H_0(g) + Φ̂(ρ, l(g)) ≤ K(ρ)`. -/
theorem energy_bound_main {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0)
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hs : ScalarHyp ρ) (hE : energy (T ρ f) ≤ K ρ) :
    let g := fun x => F (T ρ f x)
    Var g + H0 g + PhiHat ρ (maxL1 g) ≤ K ρ := by
  intro g
  have hd : ∀ x, |T ρ f x| < 1 := abs_T_lt_one hB hbal hρ
  have hcoord : ∀ i : ι, E (fun x => secD i g x ^ 2) +
      E (fun x => PhiHat ρ (secD i g x ^ 2)) ≤
      E (fun x => secD i (T ρ f) x * secD i (fun y => phi (T ρ f y)) x) := by
    intro i
    rw [← E_add]
    exact E_mono (secD_F_sq_add_PhiHat_le hd hs.tangent i)
  have hsum : (∑ i : ι, E (fun x => secD i g x ^ 2)) +
      (∑ i : ι, E (fun x => PhiHat ρ (secD i g x ^ 2))) ≤ energy (T ρ f) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => hcoord i
  have h1 : Var g + H0 g ≤ ∑ i : ι, E (fun x => secD i g x ^ 2) :=
    Var_add_H0_le_sum_E_secD_sq g
  have : Nonempty ι := nonempty_of_isBoolean_balanced hB hbal
  obtain ⟨iStar, hiStar⟩ := exists_fc_singleton_sq_eq_maxL1 g
  have h2 : PhiHat ρ (maxL1 g) ≤ ∑ i : ι, E (fun x => PhiHat ρ (secD i g x ^ 2)) := by
    calc PhiHat ρ (maxL1 g)
        = PhiHat ρ (fc g {iStar} ^ 2) := by rw [hiStar]
      _ ≤ PhiHat ρ (E (fun x => secD iStar g x ^ 2)) :=
          PhiHat_mono hs.pstar_nonneg (fc_singleton_sq_le_E_secD_sq iStar g)
      _ ≤ E (fun x => PhiHat ρ (secD iStar g x ^ 2)) :=
          jensen_cube (PhiHat_convexOn ρ) _
      _ ≤ ∑ i : ι, E (fun x => PhiHat ρ (secD i g x ^ 2)) := by
          refine Finset.single_le_sum
            (f := fun i => E (fun x => PhiHat ρ (secD i g x ^ 2))) (fun i _ => ?_)
            (Finset.mem_univ iStar)
          rw [← E_const (ι := ι) 0]
          exact E_mono fun x => PhiHat_nonneg ρ _
  linarith

/-- `(M)` Lemma 10.11 `(10.7)` (l. 3597): `Var g - M(ρ) + H_0(g) ≤ Φ(M(ρ))`. -/
theorem energy_bound_10_7 {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0)
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hs : ScalarHyp ρ) (hE : energy (T ρ f) ≤ K ρ) :
    let g := fun x => F (T ρ f x)
    Var g - M ρ + H0 g ≤ PhiM ρ := by
  intro g
  have hm : Var g + H0 g + PhiHat ρ (maxL1 g) ≤ K ρ := energy_bound_main hB hbal hρ hs hE
  have hnn := PhiHat_nonneg ρ (maxL1 g)
  have hK := K_eq_M_add_PhiM ρ
  linarith

/-- `(M)` Lemma 10.11 `(10.8)` (l. 3598):
`(1 + p_*(ρ)) (Var g - M(ρ)) + (1 - p_*(ρ)) H_0(g) - p_*(ρ) (w_1(g) - l(g)) ≤ 0`. -/
theorem energy_bound_10_8 {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0)
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hs : ScalarHyp ρ) (hE : energy (T ρ f) ≤ K ρ) :
    let g := fun x => F (T ρ f x)
    (1 + pstar ρ) * (Var g - M ρ) + (1 - pstar ρ) * H0 g - pstar ρ * (W1 g - maxL1 g) ≤ 0 := by
  intro g
  have hm : Var g + H0 g + PhiHat ρ (maxL1 g) ≤ K ρ := energy_bound_main hB hbal hρ hs hE
  have hlin := PhiHat_ge_linear ρ (maxL1 g)
  have hK := K_eq_M_add_PhiM ρ
  have hid : pstar ρ * (maxL1 g - M ρ) =
      pstar ρ * (Var g - M ρ) - pstar ρ * H0 g - pstar ρ * (W1 g - maxL1 g) := by
    unfold H0; ring
  linarith

/-! ## Lemma 10.12: split variance gain (`(M)` l. 3647–3687) -/

/-- `(M)` Lemma 10.12 (Split variance gain, l. 3647–3687): under `ScalarHyp ρ` and the crossing
conditions `E D(T_ρ f) = D(ρ)` and `E(T_ρ f) ≤ K(ρ)`, for `g = F(T_ρ f)` we have
`C_0 V_0(ρ, g) ≤ Var g - M(ρ)`, with equality only if `|T_ρ f(x)| = ρ` for all `x`. -/
theorem split_variance_gain {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0)
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hs : ScalarHyp ρ)
    (hD : E (fun x => Spec.D (T ρ f x)) = Spec.D ρ) (hE : energy (T ρ f) ≤ K ρ) :
    let g := fun x => F (T ρ f x)
    (C0 : ℝ) * V0 ρ g ≤ Var g - M ρ ∧
      (Var g - M ρ = (C0 : ℝ) * V0 ρ g → ∀ x, |T ρ f x| = ρ) := by
  intro g
  set d := T ρ f with hd_def
  have hd : ∀ x, |d x| < 1 := abs_T_lt_one hB hbal hρ
  have hER : E (fun x => R ρ (d x)) = E g := E_R_eq_E_F_T hbal ρ
  have hETh : E (fun x => Theta ρ (d x)) = E (fun x => g x ^ 2) - M ρ := E_Theta_eq ρ
  have hEZ : E (fun x => Z ρ (d x)) = 0 := E_Z_eq_zero hD
  have hQ_nn : ∀ x, 0 ≤ Q ρ (d x) := fun x => Q_nonneg_of_abs_lt_one hρ hs (hd x)
  -- Step 1: pointwise bound on P0 and tail probability π ≤ π_0
  let P : (ι → Bool) → Prop := fun x => |d x| < (xstar : ℝ)
  have hP0_pt : ∀ x, (if P x then (0 : ℝ) else 1) * (PhiM ρ / (pi0 : ℝ)) ≤ P0 ρ (d x) := by
    intro x
    by_cases hPx : P x
    · rw [if_pos hPx, zero_mul]
      have hvp : varpi (d x) = (wMain : ℝ) := if_pos hPx
      have hQ := hQ_nn x
      have hid : P0 ρ (d x) = Q ρ (d x) + (C0 : ℝ) * Theta ρ (d x) ^ 2 +
          (beta : ℝ) * R ρ (d x) ^ 2 := by
        unfold P0 Q Qw
        rw [hvp]
        norm_num [wMain, C0, beta]
        ring
      rw [hid]
      have : (0 : ℝ) ≤ (C0 : ℝ) * Theta ρ (d x) ^ 2 := by norm_num [C0]; positivity
      have : (0 : ℝ) ≤ (beta : ℝ) * R ρ (d x) ^ 2 := by norm_num [beta]; positivity
      linarith
    · rw [if_neg hPx, one_mul]
      have hge : (xstar : ℝ) ≤ |d x| := not_lt.mp hPx
      have hV1 := hs.V1 |d x| ⟨hge, hd x⟩
      rcases le_or_gt 0 (d x) with h0 | h0
      · rwa [abs_of_nonneg h0] at hV1
      · rwa [abs_of_neg h0, P0_even ρ (hd x)] at hV1
  have hEP0_le : E (fun x => P0 ρ (d x)) ≤ Var g - M ρ := by
    have h1 : E (fun x => P0 ρ (d x)) =
        E (fun x => Theta ρ (d x)) - E (fun x => R ρ (d x) ^ 2) + E (fun x => Z ρ (d x)) := by
      unfold P0
      rw [FF.E_congr (fun x => by ring : ∀ x, Theta ρ (d x) - R ρ (d x) ^ 2 + Z ρ (d x) =
        (Theta ρ (d x) - R ρ (d x) ^ 2) + Z ρ (d x)), E_add, FF.E_sub]
    have hcs := E_sq_le (fun x => R ρ (d x))
    rw [hER] at hcs
    unfold Var
    linarith
  have h107 := energy_bound_10_7 hB hbal hρ hs hE
  have hH0 := H0_nonneg g
  have hπ : E (fun x => if P x then (0 : ℝ) else 1) ≤ (pi0 : ℝ) := by
    have hle1 : E (fun x => (if P x then (0 : ℝ) else 1) * (PhiM ρ / (pi0 : ℝ))) ≤
        E (fun x => P0 ρ (d x)) := E_mono hP0_pt
    have hle2 : E (fun x => (if P x then (0 : ℝ) else 1) * (PhiM ρ / (pi0 : ℝ))) =
        (PhiM ρ / (pi0 : ℝ)) * E (fun x => if P x then (0 : ℝ) else 1) := by
      rw [← E_smul]
      exact FF.E_congr fun x => mul_comm _ _
    have hPhiM := hs.PhiM_pos
    have hpi0 : (0 : ℝ) < (pi0 : ℝ) := by norm_num [pi0]
    have hdiv : 0 < PhiM ρ / (pi0 : ℝ) := div_pos hPhiM hpi0
    have hle3 : (PhiM ρ / (pi0 : ℝ)) * E (fun x => if P x then (0 : ℝ) else 1) ≤
        (PhiM ρ / (pi0 : ℝ)) * (pi0 : ℝ) := by
      rw [div_mul_cancel₀ _ hpi0.ne']
      dsimp only at h107
      linarith
    exact le_of_mul_le_mul_left hle3 hdiv
  -- Step 2: split Cauchy-Schwarz bound
  have hβ : (0 : ℝ) < (beta : ℝ) := by norm_num [beta]
  have hsplit := weighted_cs_split P (fun x => R ρ (d x)) hβ hπ
  have hvp_eq : ∀ x, (if P x then 1 + (beta : ℝ) else (1 + 1 / (beta : ℝ)) * (pi0 : ℝ)) =
      varpi (d x) := by
    intro x
    unfold varpi P
    split_ifs <;> norm_num [beta, pi0, wMain, wTail]
  have hsplit' : (E g) ^ 2 ≤ E (fun x => varpi (d x) * R ρ (d x) ^ 2) := by
    rw [← hER]
    refine hsplit.trans (le_of_eq (FF.E_congr fun x => by rw [hvp_eq x]))
  -- Step 3: conclude Var g - M ρ ≥ C0 * V0 + E[Q(d)]
  have hQ_decomp : E (fun x => Theta ρ (d x)) - E (fun x => varpi (d x) * R ρ (d x) ^ 2) +
      E (fun x => Z ρ (d x)) = (C0 : ℝ) * V0 ρ g + E (fun x => Q ρ (d x)) := by
    have hpt : ∀ x, (Theta ρ (d x) - varpi (d x) * R ρ (d x) ^ 2) + Z ρ (d x) =
        (C0 : ℝ) * Theta ρ (d x) ^ 2 + Q ρ (d x) := by
      intro x; unfold Q Qw; ring
    have hL := FF.E_congr hpt
    rw [E_add, FF.E_sub, E_add, E_smul, E_Theta_sq_eq_V0] at hL
    exact hL
  have hVG_ge : (C0 : ℝ) * V0 ρ g + E (fun x => Q ρ (d x)) ≤ Var g - M ρ := by
    unfold Var
    linarith
  have hEQ_nn : 0 ≤ E (fun x => Q ρ (d x)) := FF.E_nonneg hQ_nn
  refine ⟨by linarith, fun heq x => ?_⟩
  by_contra hne
  have hQ_pos : 0 < Q ρ (d x) := Q_pos_of_abs_ne hs (hd x) hne
  have hEQ_pos : 0 < E (fun y => Q ρ (d y)) := by
    rw [← E_const (ι := ι) 0]
    exact E_lt_of_le_of_lt hQ_nn x hQ_pos
  linarith

/-! ## Lemma 10.13: mean bound (`(M)` l. 3690–3701) -/

/-- Pointwise mean bound on `(-1, 1)` (`(M)` Lemma 10.13, l. 3690–3700):
`|R(ρ, x)| ≤ k_0 |Θ(ρ, x)|` for all `x ∈ (-1, 1)`, proved from `ScalarHyp.KA` and parity. -/
theorem mean_bound_pointwise {ρ x : ℝ} (hs : ScalarHyp ρ) (hx : |x| < 1) :
    |R ρ x| ≤ (k0 : ℝ) * |Theta ρ x| := by
  rcases le_or_gt 0 x with h0 | h0
  · exact hs.KA x ⟨h0, (abs_lt.mp hx).2⟩
  · have hnx : -x ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith [(abs_lt.mp hx).1]⟩
    have h := hs.KA (-x) hnx
    rw [R_odd ρ hx, abs_neg, Theta_even ρ hx] at h
    exact h

/-- `(M)` Lemma 10.13 second claim (l. 3690, 3701): for balanced Boolean `f`, `ρ ∈ (0, 1)`,
and `g = F(T_ρ f)`, `|E g| ≤ k_0 √(V_0(ρ, g))`. -/
theorem mean_bound {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0)
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hs : ScalarHyp ρ) :
    let g := fun x => F (T ρ f x)
    |E g| ≤ (k0 : ℝ) * Real.sqrt (V0 ρ g) := by
  intro g
  have hd : ∀ x, |T ρ f x| < 1 := abs_T_lt_one hB hbal hρ
  have hER : E (fun x => R ρ (T ρ f x)) = E g := E_R_eq_E_F_T hbal ρ
  have h1 : |E g| ≤ E (fun x => |R ρ (T ρ f x)|) := by
    rw [← hER]
    exact abs_E_le_E_abs _
  have h2 : E (fun x => |R ρ (T ρ f x)|) ≤ (k0 : ℝ) * E (fun x => |Theta ρ (T ρ f x)|) := by
    rw [← E_smul]
    exact E_mono fun x => mean_bound_pointwise hs (hd x)
  have hETh_nn : 0 ≤ E (fun x => |Theta ρ (T ρ f x)|) :=
    FF.E_nonneg fun x => abs_nonneg _
  have hcs : E (fun x => |Theta ρ (T ρ f x)|) ^ 2 ≤ V0 ρ g := by
    have h := E_sq_le (fun x => |Theta ρ (T ρ f x)|)
    simpa only [sq_abs, E_Theta_sq_eq_V0] using h
  have h3 : E (fun x => |Theta ρ (T ρ f x)|) ≤ Real.sqrt (V0 ρ g) := by
    rw [← Real.sqrt_sq hETh_nn]
    exact Real.sqrt_le_sqrt hcs
  have hk0 : (0 : ℝ) ≤ (k0 : ℝ) := by norm_num [k0]
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 hk0))

/-! ## Lemma 10.14: first-level spread (`(M)` l. 3703–3747) -/

set_option maxHeartbeats 400000 in
/-- `(M)` Lemma 10.14 (First-level spread, l. 3703–3747): for any `g : (ι → Bool) → ℝ` with
`w_1(g) > 0` and any `ρ : ℝ`,
`w_1(g) - l(g) ≤ W(g) / (2 w_1(g))`, `0 ≤ W(g)`, and
`√(W(g)) ≤ √(V_0(ρ, g)) + c(g) √(w_1(g) H_0(g))`. -/
theorem first_level_spread (ρ : ℝ) (g : (ι → Bool) → ℝ) (hw1 : 0 < W1 g) :
    W1 g - maxL1 g ≤ spreadW g / (2 * W1 g) ∧
      0 ≤ spreadW g ∧
      Real.sqrt (spreadW g) ≤ Real.sqrt (V0 ρ g) + cSpread g * Real.sqrt (W1 g * H0 g) := by
  set b : ι → ℝ := fun i => fc g {i} with hb_def
  set w1 := W1 g with hw1_def
  have hw1_pow : w1 = pow_sum b 2 := rfl
  set σ4 := pow_sum b 4 with hσ4_def
  set σ6 := pow_sum b 6 with hσ6_def
  set W := spreadW g with hW_def
  have hW_eq : W = 2 * (w1 ^ 2 - σ4) := rfl
  -- Part 1: w1 - maxL1 ≤ W / (2 * w1)
  have hσ4_le_max : σ4 ≤ maxL1 g * w1 := by
    unfold σ4 w1 pow_sum W1
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    calc b i ^ 4 = b i ^ 2 * b i ^ 2 := by ring
      _ ≤ maxL1 g * b i ^ 2 :=
        mul_le_mul_of_nonneg_right (fc_singleton_sq_le_maxL1 g i) (sq_nonneg _)
  have hpart1 : w1 - maxL1 g ≤ W / (2 * w1) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  -- Part 2 & 3: Rademacher decomposition g = μ + L1 + Zg
  set μ := E g with hμ_def
  set L1 := radSum b with hL1_def
  set Zg : (ι → Bool) → ℝ := fun x => g x - μ - L1 x with hZg_def
  set Pi : (ι → Bool) → ℝ := fun x => L1 x ^ 2 - w1 with hPi_def
  have hEL1 : E L1 = 0 := FF.E_radSum b
  have hEL1_sq : E (fun x => L1 x ^ 2) = w1 := E_radSum_pow_two b
  have hEgL1 : E (fun x => g x * L1 x) = w1 := by
    rw [FF.E_mul_radSum]
    exact Finset.sum_congr rfl fun i _ => (sq (b i)).symm
  -- Zg is orthogonal to constants and all Rademacher sums
  have hZg_sgn : ∀ i, E (fun x => Zg x * sgn (x i)) = 0 := by
    intro i
    have h1 : (fun x => Zg x * sgn (x i)) =
        fun x => g x * sgn (x i) - μ * sgn (x i) - L1 x * sgn (x i) := by
      funext x; simp only [Zg]; ring
    rw [h1, FF.E_sub, FF.E_sub, ← FF.fc_singleton, E_smul, E_sgn, FF.E_radSum_mul_sgn]
    simp [b]
  have hZg_radSum : ∀ c : ι → ℝ, E (fun x => Zg x * radSum c x) = 0 := by
    intro c
    rw [FF.E_mul_radSum]
    exact Finset.sum_eq_zero fun i _ => by rw [FF.fc_singleton, hZg_sgn i, mul_zero]
  have hEZg_sq : E (fun x => Zg x ^ 2) = H0 g := by
    have h1 : ∀ x, Zg x ^ 2 = g x ^ 2 - 2 * μ * g x + μ ^ 2 -
        2 * (g x * L1 x) + 2 * μ * L1 x + L1 x ^ 2 := by
      intro x; simp only [Zg]; ring
    rw [FF.E_congr h1, E_add, E_add, FF.E_sub, E_add, FF.E_sub,
      E_smul, E_const, E_smul, E_smul, hEgL1, hEL1, hEL1_sq]
    unfold H0 Var w1 μ
    ring
  -- Expectations involving Pi
  have hEPi : E Pi = 0 := by
    simp only [Pi, FF.E_sub, hEL1_sq, E_const, sub_self]
  have hEPi_sq : E (fun x => Pi x ^ 2) = W := by
    have h1 : ∀ x, Pi x ^ 2 = L1 x ^ 4 - 2 * w1 * L1 x ^ 2 + w1 ^ 2 := by
      intro x; simp only [Pi]; ring
    rw [FF.E_congr h1, E_add, FF.E_sub, E_radSum_pow_four, E_smul, hEL1_sq, E_const,
      ← hw1_pow, hW_eq]
    ring
  have hW_nn : 0 ≤ W := by
    rw [← hEPi_sq]
    exact FF.E_nonneg fun x => sq_nonneg _
  have hEL1_Pi : E (fun x => L1 x * Pi x) = 0 := by
    have hodd : E (fun x => L1 (fun i => !x i) * Pi (fun i => !x i)) =
        -E (fun x => L1 x * Pi x) := by
      rw [← FF.E_neg]
      refine FF.E_congr fun x => ?_
      simp only [L1, Pi, FF.radSum_not]
      ring
    have hinv := E_comp_not (fun x => L1 x * Pi x)
    linarith
  have hEL1_sq_Pi : E (fun x => L1 x ^ 2 * Pi x) = W := by
    have h1 : ∀ x, L1 x ^ 2 * Pi x = Pi x ^ 2 + w1 * Pi x := by
      intro x; simp only [Pi]; ring
    rw [FF.E_congr h1, E_add, hEPi_sq, E_smul, hEPi, mul_zero, add_zero]
  -- Degree-3 projection M3 of L1^3
  set m : ι → ℝ := fun i => 3 * b i * w1 - 2 * b i ^ 3 with hm_def
  have hLm : ∀ i, E (fun x => L1 x ^ 3 * sgn (x i)) = m i :=
    fun i => FF.E_radSum_cube_mul_sgn b i
  set M3 : (ι → Bool) → ℝ := fun x => L1 x ^ 3 - radSum m x with hM3_def
  have hZg_L1_Pi : E (fun x => Zg x * (L1 x * Pi x)) = E (fun x => Zg x * M3 x) := by
    have h1 : ∀ x, Zg x * (L1 x * Pi x) =
        Zg x * M3 x + Zg x * radSum m x - w1 * (Zg x * L1 x) := by
      intro x; simp only [Pi, M3, L1]; ring
    rw [FF.E_congr h1, FF.E_sub, E_add, hZg_radSum m, E_smul, hZg_radSum b]
    ring
  have hsum_m : pow_sum m 2 = 9 * w1 ^ 3 - 12 * w1 * σ4 + 4 * σ6 := by
    have e : ∀ i, m i ^ 2 = 9 * w1 ^ 2 * b i ^ 2 + (-12 * w1) * b i ^ 4 + 4 * b i ^ 6 :=
      fun i => by simp only [m]; ring
    unfold pow_sum
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hσ4_def, hσ6_def, hw1_pow]
    unfold pow_sum
    ring
  have hL3m : E (fun x => L1 x ^ 3 * radSum m x) = pow_sum m 2 := by
    rw [FF.E_mul_radSum]
    unfold pow_sum
    exact Finset.sum_congr rfl fun i _ => by rw [FF.fc_singleton, hLm, sq]
  have hM3_sq : E (fun x => M3 x ^ 2) = 6 * w1 ^ 3 - 18 * w1 * σ4 + 12 * σ6 := by
    have e : ∀ x, M3 x ^ 2 = L1 x ^ 6 + (-2) * (L1 x ^ 3 * radSum m x) + radSum m x ^ 2 :=
      fun x => by simp only [M3]; ring
    rw [FF.E_congr e, E_add, E_add, E_smul, E_radSum_pow_six, E_radSum_pow_two, hL3m, hsum_m,
      ← hw1_pow]
    ring
  have hb2W : ∀ i, b i ^ 2 ≤ w1 := fun i =>
    Finset.single_le_sum (f := fun j => b j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have hσ6 : σ6 ≤ w1 * σ4 := by
    rw [hσ6_def, hσ4_def]; unfold pow_sum
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      calc b i ^ 6 = b i ^ 2 * b i ^ 4 := by ring
        _ ≤ w1 * b i ^ 4 := mul_le_mul_of_nonneg_right (hb2W i) (by positivity)
  have hM3_le : E (fun x => M3 x ^ 2) ≤ 3 * w1 * W := by
    rw [hM3_sq, hW_eq]
    nlinarith
  -- Decomposition of E[(g^2 - M ρ) * Pi]
  have hdecomp : E (fun x => (g x ^ 2 - M ρ) * Pi x) =
      W + 2 * E (fun x => Zg x * M3 x) + 2 * μ * E (fun x => Zg x * Pi x) +
        E (fun x => Zg x ^ 2 * Pi x) := by
    have hpt : ∀ x, (g x ^ 2 - M ρ) * Pi x =
        (μ ^ 2 - M ρ) * Pi x + 2 * μ * (L1 x * Pi x) + L1 x ^ 2 * Pi x +
          2 * (Zg x * (L1 x * Pi x)) + 2 * μ * (Zg x * Pi x) + Zg x ^ 2 * Pi x := by
      intro x
      have hg : g x = μ + L1 x + Zg x := by simp only [Zg]; ring
      rw [hg]; ring
    rw [FF.E_congr hpt, E_add, E_add, E_add, E_add, E_add,
      E_smul, hEPi, E_smul, hEL1_Pi, hEL1_sq_Pi, E_smul, hZg_L1_Pi, E_smul]
    ring
  -- Cauchy-Schwarz bounds for the four terms
  set z := Real.sqrt W
  set A := Real.sqrt (V0 ρ g)
  set B := Real.sqrt (w1 * H0 g)
  have hz_nn : 0 ≤ z := Real.sqrt_nonneg _
  have hA_nn : 0 ≤ A := Real.sqrt_nonneg _
  have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
  have hH0_nn : 0 ≤ H0 g := H0_nonneg g
  have hz_sq : z ^ 2 = W := Real.sq_sqrt hW_nn
  have hV0_nn : 0 ≤ V0 ρ g := FF.E_nonneg fun x => sq_nonneg _
  have hA_sq : A ^ 2 = V0 ρ g := Real.sq_sqrt hV0_nn
  have hB_sq : B ^ 2 = w1 * H0 g := Real.sq_sqrt (mul_nonneg hw1.le hH0_nn)
  -- Bound 1: E[(g^2 - M ρ) * Pi] ≤ A * z
  have hbnd1 : E (fun x => (g x ^ 2 - M ρ) * Pi x) ≤ A * z := by
    have hcs := FF.E_mul_sq_le (fun x => g x ^ 2 - M ρ) Pi
    change E (fun x => (g x ^ 2 - M ρ) * Pi x) ^ 2 ≤ V0 ρ g * E (fun x => Pi x ^ 2) at hcs
    rw [hEPi_sq, ← hA_sq, ← hz_sq, ← mul_pow] at hcs
    calc E (fun x => (g x ^ 2 - M ρ) * Pi x)
        ≤ |E (fun x => (g x ^ 2 - M ρ) * Pi x)| := le_abs_self _
      _ ≤ Real.sqrt ((A * z) ^ 2) := Real.abs_le_sqrt hcs
      _ = A * z := Real.sqrt_sq (mul_nonneg hA_nn hz_nn)
  -- Bound 2: -2 * E[Zg * M3] ≤ 2 * √3 * B * z
  have hbnd2 : -2 * E (fun x => Zg x * M3 x) ≤ 2 * Real.sqrt 3 * B * z := by
    have hcs := FF.E_mul_sq_le Zg M3
    rw [hEZg_sq] at hcs
    have hcs' : E (fun x => Zg x * M3 x) ^ 2 ≤ (Real.sqrt 3 * B * z) ^ 2 := by
      calc E (fun x => Zg x * M3 x) ^ 2
          ≤ H0 g * E (fun x => M3 x ^ 2) := hcs
        _ ≤ H0 g * (3 * w1 * W) := mul_le_mul_of_nonneg_left hM3_le hH0_nn
        _ = 3 * (w1 * H0 g) * W := by ring
        _ = Real.sqrt 3 ^ 2 * B ^ 2 * z ^ 2 := by
            rw [Real.sq_sqrt (by norm_num), hB_sq, hz_sq]
        _ = (Real.sqrt 3 * B * z) ^ 2 := by ring
    have habs : |E (fun x => Zg x * M3 x)| ≤ Real.sqrt 3 * B * z := by
      calc |E (fun x => Zg x * M3 x)|
          ≤ Real.sqrt ((Real.sqrt 3 * B * z) ^ 2) := Real.abs_le_sqrt hcs'
        _ = Real.sqrt 3 * B * z := Real.sqrt_sq (by positivity)
    linarith [neg_abs_le (E (fun x => Zg x * M3 x))]
  -- Bound 3: -2 * μ * E[Zg * Pi] ≤ (2 * |μ| / √w1) * B * z
  have hbnd3 : -2 * μ * E (fun x => Zg x * Pi x) ≤ (2 * |μ| / Real.sqrt w1) * B * z := by
    have hcs := FF.E_mul_sq_le Zg Pi
    rw [hEZg_sq, hEPi_sq] at hcs
    have hcs' : (Real.sqrt w1 * (μ * E (fun x => Zg x * Pi x))) ^ 2 ≤ (|μ| * B * z) ^ 2 := by
      calc (Real.sqrt w1 * (μ * E (fun x => Zg x * Pi x))) ^ 2
          = w1 * μ ^ 2 * E (fun x => Zg x * Pi x) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hw1.le]; ring
        _ ≤ w1 * μ ^ 2 * (H0 g * W) :=
            mul_le_mul_of_nonneg_left hcs (mul_nonneg hw1.le (sq_nonneg μ))
        _ = |μ| ^ 2 * (w1 * H0 g) * W := by rw [sq_abs]; ring
        _ = (|μ| * B * z) ^ 2 := by rw [ ← hB_sq, ← hz_sq]; ring
    have habs : |Real.sqrt w1 * (μ * E (fun x => Zg x * Pi x))| ≤ |μ| * B * z := by
      calc |Real.sqrt w1 * (μ * E (fun x => Zg x * Pi x))|
          ≤ Real.sqrt ((|μ| * B * z) ^ 2) := Real.abs_le_sqrt hcs'
        _ = |μ| * B * z := Real.sqrt_sq (by positivity)
    have h2 : -(Real.sqrt w1 * (μ * E (fun x => Zg x * Pi x))) ≤ |μ| * B * z :=
      (neg_le_abs _).trans habs
    have h3 : Real.sqrt w1 * ((2 * |μ| / Real.sqrt w1) * B * z) = 2 * (|μ| * B * z) := by
      have hne : Real.sqrt w1 ≠ 0 := (Real.sqrt_pos.mpr hw1).ne'
      calc Real.sqrt w1 * ((2 * |μ| / Real.sqrt w1) * B * z)
          = (2 * |μ| / Real.sqrt w1 * Real.sqrt w1) * (B * z) := by ring
        _ = 2 * (|μ| * B * z) := by rw [div_mul_cancel₀ _ hne]; ring
    have hle : Real.sqrt w1 * (-2 * μ * E (fun x => Zg x * Pi x)) ≤
        Real.sqrt w1 * ((2 * |μ| / Real.sqrt w1) * B * z) := by
      linarith only [h2, h3]
    exact le_of_mul_le_mul_left hle (Real.sqrt_pos.mpr hw1)
  -- Bound 4: -E[Zg^2 * Pi] ≤ B^2
  have hbnd4 : -E (fun x => Zg x ^ 2 * Pi x) ≤ B ^ 2 := by
    have hpt : ∀ x, -w1 * Zg x ^ 2 ≤ Zg x ^ 2 * Pi x := by
      intro x
      simp only [Pi]
      nlinarith [sq_nonneg (L1 x), sq_nonneg (Zg x)]
    have hE := E_mono hpt
    rw [E_smul, hEZg_sq] at hE
    linarith only [hE, hB_sq]
  -- Quadratic root bound
  have hquad : z ^ 2 ≤ (A + c0Spread g * B) * z + B ^ 2 := by
    have hc0 : (A + c0Spread g * B) * z =
        A * z + 2 * Real.sqrt 3 * B * z + (2 * |μ| / Real.sqrt w1) * B * z := by
      unfold c0Spread
      ring
    rw [hz_sq, hc0]
    linarith only [hdecomp, hbnd1, hbnd2, hbnd3, hbnd4]
  have hc0_nn : 0 ≤ c0Spread g := by
    unfold c0Spread
    positivity
  exact ⟨hpart1, hW_nn, quad_root_bound hz_nn hA_nn hB_nn hc0_nn hquad⟩

/-! ## Absorbing the spread and Proposition 10.10 (`(M)` l. 3749–3798; `(C)` l. 577–586) -/

/-- `(M)` Proposition 10.10 spread absorption `(10.10)` (l. 3753–3784): if `Var g - M(ρ) > C_0 V_0(ρ, g)`
for `g = F(T_ρ f)`, then
`p_*(ρ) (w_1(g) - l(g)) ≤ (1 + p_*(ρ)) C_0 V_0(ρ, g) + (1 - p_*(ρ)) H_0(g)`. -/
theorem absorb_spread {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0)
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hs : ScalarHyp ρ)
    (hD : E (fun x => Spec.D (T ρ f x)) = Spec.D ρ) (hE : energy (T ρ f) ≤ K ρ)
    (hstrict : (C0 : ℝ) * V0 ρ (fun x => F (T ρ f x)) < Var (fun x => F (T ρ f x)) - M ρ) :
    let g := fun x => F (T ρ f x)
    pstar ρ * (W1 g - maxL1 g) ≤
      (1 + pstar ρ) * (C0 : ℝ) * V0 ρ g + (1 - pstar ρ) * H0 g := by
  have _ := hD
  intro g
  change (C0 : ℝ) * V0 ρ g < Var g - M ρ at hstrict
  have hV0_nn : 0 ≤ V0 ρ g := FF.E_nonneg fun x => sq_nonneg _
  have hH0_nn : 0 ≤ H0 g := H0_nonneg g
  have hC0_pos : (0 : ℝ) < (C0 : ℝ) := by norm_num [C0]
  have hCV0_nn : 0 ≤ (C0 : ℝ) * V0 ρ g := mul_nonneg hC0_pos.le hV0_nn
  have hps_nn : 0 ≤ pstar ρ := hs.pstar_nonneg
  have hps_lt : pstar ρ < 1 := hs.pstar_lt_one
  have hqlo_pos : 0 < qlo ρ := hs.qlo_pos
  rcases hps_nn.eq_or_lt with hps0 | hps_pos
  · rw [← hps0, zero_mul]
    positivity
  -- Step 1: Resource bounds w1 ≥ qlo > 0 and C0 * V0 ≤ PhiM
  have h107 : Var g - M ρ + H0 g ≤ PhiM ρ := energy_bound_10_7 hB hbal hρ hs hE
  have hw1_ge_qlo : qlo ρ ≤ W1 g := by
    have hH0_def : H0 g = Var g - W1 g := rfl
    have hqlo_def : qlo ρ = M ρ - PhiM ρ := rfl
    linarith only [h107, hstrict, hCV0_nn, hH0_def, hqlo_def]
  have hw1_pos : 0 < W1 g := hqlo_pos.trans_le hw1_ge_qlo
  have hCV0_le_PhiM : (C0 : ℝ) * V0 ρ g ≤ PhiM ρ := by
    linarith only [h107, hstrict, hH0_nn]
  -- Step 2: Bound cSpread g ≤ cbar ρ
  have hmean : |E g| ≤ (k0 : ℝ) * Real.sqrt (V0 ρ g) := mean_bound hB hbal hρ hs
  have hmubar_le : |E g| / Real.sqrt (W1 g) ≤ mubar ρ := by
    have hdiv : V0 ρ g / W1 g ≤ PhiM ρ / ((C0 : ℝ) * qlo ρ) := by
      rw [div_le_div_iff₀ hw1_pos (mul_pos hC0_pos hqlo_pos)]
      calc V0 ρ g * ((C0 : ℝ) * qlo ρ)
          = ((C0 : ℝ) * V0 ρ g) * qlo ρ := by ring
        _ ≤ PhiM ρ * W1 g :=
            mul_le_mul hCV0_le_PhiM hw1_ge_qlo hqlo_pos.le hs.PhiM_pos.le
    calc |E g| / Real.sqrt (W1 g)
        ≤ (k0 : ℝ) * Real.sqrt (V0 ρ g) / Real.sqrt (W1 g) :=
          div_le_div_of_nonneg_right hmean (Real.sqrt_nonneg _)
      _ = (k0 : ℝ) * Real.sqrt (V0 ρ g / W1 g) := by
          rw [mul_div_assoc, ← Real.sqrt_div hV0_nn]
      _ ≤ (k0 : ℝ) * Real.sqrt (PhiM ρ / ((C0 : ℝ) * qlo ρ)) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiv) (by norm_num [k0])
  have hc0_le : c0Spread g ≤ cbar0 ρ := by
    unfold c0Spread cbar0
    rw [mul_div_assoc]
    linarith only [hmubar_le]
  have hc0_nn : 0 ≤ c0Spread g := by
    unfold c0Spread
    positivity
  have hc_le : cSpread g ≤ cbar ρ := by
    unfold cSpread cbar
    have hsq : c0Spread g ^ 2 + 4 ≤ cbar0 ρ ^ 2 + 4 := by nlinarith only [hc0_le, hc0_nn]
    have hrt : Real.sqrt (c0Spread g ^ 2 + 4) ≤ Real.sqrt (cbar0 ρ ^ 2 + 4) :=
      Real.sqrt_le_sqrt hsq
    linarith only [hc0_le, hrt]
  -- Step 3: Apply first_level_spread and absorb via t1 + t2 < 2
  obtain ⟨hsp1, hsp2, hsp3⟩ := first_level_spread ρ g hw1_pos
  set X := Real.sqrt (V0 ρ g)
  set Y := cbar ρ * Real.sqrt (W1 g * H0 g)
  have hcbar_pos : 0 < cbar ρ := by
    unfold cbar
    have : 0 < Real.sqrt (cbar0 ρ ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
    have : 0 ≤ cbar0 ρ := hc0_nn.trans hc0_le
    linarith
  have hW_le_XY : spreadW g ≤ (X + Y) ^ 2 := by
    have hle1 : cSpread g * Real.sqrt (W1 g * H0 g) ≤ Y :=
      mul_le_mul_of_nonneg_right hc_le (Real.sqrt_nonneg _)
    have hle : Real.sqrt (spreadW g) ≤ X + Y := by linarith only [hsp3, hle1]
    calc spreadW g = Real.sqrt (spreadW g) ^ 2 := (Real.sq_sqrt hsp2).symm
      _ ≤ (X + Y) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
  have ht1_pos : 0 < t1 ρ := by
    unfold t1
    positivity
  have ht2_pos : 0 < t2 ρ := by
    unfold t2
    have : 0 < 1 - pstar ρ := by linarith only [hps_lt]
    positivity
  have habs := hs.absorb
  -- Algebraic Cauchy-Schwarz: t1 * t2 * (X + Y)^2 ≤ 2 * (t2 * X^2 + t1 * Y^2)
  have hcs_alg : t1 ρ * t2 ρ * (X + Y) ^ 2 ≤ 2 * (t2 ρ * X ^ 2 + t1 ρ * Y ^ 2) := by
    have hid : (t1 ρ + t2 ρ) * (t2 ρ * X ^ 2 + t1 ρ * Y ^ 2) - t1 ρ * t2 ρ * (X + Y) ^ 2 =
        (t2 ρ * X - t1 ρ * Y) ^ 2 := by ring
    have hnn : 0 ≤ t2 ρ * X ^ 2 + t1 ρ * Y ^ 2 := by positivity
    nlinarith only [hid, hnn, habs, sq_nonneg (t2 ρ * X - t1 ρ * Y)]
  have hX_sq : X ^ 2 = V0 ρ g := Real.sq_sqrt hV0_nn
  have hY_sq : Y ^ 2 = cbar ρ ^ 2 * (W1 g * H0 g) := by
    simp only [Y, mul_pow, Real.sq_sqrt (mul_nonneg hw1_pos.le hH0_nn)]
  have ht1_eq : t1 ρ * ((1 + pstar ρ) * qlo ρ * (C0 : ℝ)) = pstar ρ := by
    unfold t1
    exact div_mul_cancel₀ _ (by positivity)
  have ht2_eq : t2 ρ * (1 - pstar ρ) = pstar ρ * cbar ρ ^ 2 := by
    unfold t2
    exact div_mul_cancel₀ _ (by linarith only [hps_lt])
  have hterm1 : pstar ρ * (2 * X ^ 2) ≤
      2 * W1 g * t1 ρ * ((1 + pstar ρ) * (C0 : ℝ) * V0 ρ g) := by
    rw [hX_sq]
    have heq : 2 * qlo ρ * (t1 ρ * ((1 + pstar ρ) * (C0 : ℝ) * V0 ρ g)) =
        pstar ρ * (2 * V0 ρ g) := by
      calc 2 * qlo ρ * (t1 ρ * ((1 + pstar ρ) * (C0 : ℝ) * V0 ρ g))
          = (t1 ρ * ((1 + pstar ρ) * qlo ρ * (C0 : ℝ))) * (2 * V0 ρ g) := by ring
        _ = pstar ρ * (2 * V0 ρ g) := by rw [ht1_eq]
    rw [← heq]
    have hfac : 0 ≤ t1 ρ * ((1 + pstar ρ) * (C0 : ℝ) * V0 ρ g) := by positivity
    have h2 : 2 * qlo ρ ≤ 2 * W1 g := by linarith only [hw1_ge_qlo]
    calc 2 * qlo ρ * (t1 ρ * ((1 + pstar ρ) * (C0 : ℝ) * V0 ρ g))
        ≤ 2 * W1 g * (t1 ρ * ((1 + pstar ρ) * (C0 : ℝ) * V0 ρ g)) :=
          mul_le_mul_of_nonneg_right h2 hfac
      _ = 2 * W1 g * t1 ρ * ((1 + pstar ρ) * (C0 : ℝ) * V0 ρ g) := by ring
  have hterm2 : pstar ρ * (2 * Y ^ 2) =
      2 * W1 g * t2 ρ * ((1 - pstar ρ) * H0 g) := by
    rw [hY_sq]
    calc pstar ρ * (2 * (cbar ρ ^ 2 * (W1 g * H0 g)))
        = (pstar ρ * cbar ρ ^ 2) * (2 * W1 g * H0 g) := by ring
      _ = (t2 ρ * (1 - pstar ρ)) * (2 * W1 g * H0 g) := by rw [← ht2_eq]
      _ = 2 * W1 g * t2 ρ * ((1 - pstar ρ) * H0 g) := by ring
  have hcomb : t1 ρ * t2 ρ * (2 * W1 g * (pstar ρ * (W1 g - maxL1 g))) ≤
      t1 ρ * t2 ρ * (2 * W1 g * ((1 + pstar ρ) * (C0 : ℝ) * V0 ρ g + (1 - pstar ρ) * H0 g)) := by
    have h1 : 2 * W1 g * (pstar ρ * (W1 g - maxL1 g)) ≤ pstar ρ * spreadW g := by
      have hsp1' := (le_div_iff₀ (by positivity : 0 < 2 * W1 g)).mp hsp1
      have := mul_le_mul_of_nonneg_left hsp1' hps_pos.le
      linarith only [this]
    have h2 : pstar ρ * spreadW g ≤ pstar ρ * (X + Y) ^ 2 :=
      mul_le_mul_of_nonneg_left hW_le_XY hps_pos.le
    calc t1 ρ * t2 ρ * (2 * W1 g * (pstar ρ * (W1 g - maxL1 g)))
        ≤ t1 ρ * t2 ρ * (pstar ρ * (X + Y) ^ 2) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
      _ = pstar ρ * (t1 ρ * t2 ρ * (X + Y) ^ 2) := by ring
      _ ≤ pstar ρ * (2 * (t2 ρ * X ^ 2 + t1 ρ * Y ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs_alg hps_pos.le
      _ = t2 ρ * (pstar ρ * (2 * X ^ 2)) + t1 ρ * (pstar ρ * (2 * Y ^ 2)) := by ring
      _ ≤ t2 ρ * (2 * W1 g * t1 ρ * ((1 + pstar ρ) * (C0 : ℝ) * V0 ρ g)) +
          t1 ρ * (2 * W1 g * t2 ρ * ((1 - pstar ρ) * H0 g)) := by
          rw [hterm2]
          exact add_le_add (mul_le_mul_of_nonneg_left hterm1 ht2_pos.le) le_rfl
      _ = t1 ρ * t2 ρ * (2 * W1 g * ((1 + pstar ρ) * (C0 : ℝ) * V0 ρ g + (1 - pstar ρ) * H0 g)) := by
          ring
  have hpos : 0 < t1 ρ * t2 ρ * (2 * W1 g) := by positivity
  have hcomb' : (t1 ρ * t2 ρ * (2 * W1 g)) * (pstar ρ * (W1 g - maxL1 g)) ≤
      (t1 ρ * t2 ρ * (2 * W1 g)) * ((1 + pstar ρ) * (C0 : ℝ) * V0 ρ g + (1 - pstar ρ) * H0 g) := by
    linarith only [hcomb]
  exact le_of_mul_le_mul_left hcomb' hpos


/-- `(M)` Proposition 10.10 (l. 3581–3583, 3749–3798; `(C)` l. 577–586): for balanced Boolean `f`,
`ρ ∈ (0, 1)` satisfying `ScalarHyp ρ`, `E D(T_ρ f) = D(ρ)`, and `E(T_ρ f) ≤ K(ρ)`, `f` is a
dictator `±x_j`. -/
theorem prop_10_10 {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0)
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hs : ScalarHyp ρ)
    (hD : E (fun x => Spec.D (T ρ f x)) = Spec.D ρ) (hE : energy (T ρ f) ≤ K ρ) :
    IsDictator f := by
  by_cases habs : ∀ x, |T ρ f x| = ρ
  · exact isDictator_of_abs_T_eq hB hbal hρ habs
  · obtain ⟨hVG_le, hVG_eq⟩ := split_variance_gain hB hbal hρ hs hD hE
    have hVG_ne : Var (fun x => F (T ρ f x)) - M ρ ≠ (C0 : ℝ) * V0 ρ (fun x => F (T ρ f x)) :=
      fun heq => habs (hVG_eq heq)
    have hVG_lt : (C0 : ℝ) * V0 ρ (fun x => F (T ρ f x)) < Var (fun x => F (T ρ f x)) - M ρ :=
      lt_of_le_of_ne hVG_le hVG_ne.symm
    have habs_sp := absorb_spread hB hbal hρ hs hD hE hVG_lt
    have h108 := energy_bound_10_8 hB hbal hρ hs hE
    have hps : 0 < 1 + pstar ρ := by linarith [hs.pstar_nonneg]
    dsimp only at habs_sp h108
    nlinarith

end QStab.Cont

end

namespace QStab.Cont

open Set

private theorem D_expect_abs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (ρ : ℝ) :
    E (fun x => Spec.D (T ρ f x)) = E (fun x => Spec.D (T |ρ| f x)) := by
  rcases le_or_gt 0 ρ with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h]
    have hT : ∀ x, T ρ f x = T (-ρ) f (fun i => !x i) := by
      intro x
      simpa only [neg_neg] using T_neg (-ρ) f x
    simp_rw [hT]
    exact E_comp_not (fun y => Spec.D (T (-ρ) f y))

private theorem dictator_value {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → ℝ} (hf : IsDictator f) (ρ : ℝ) :
    E (fun x => Spec.D (T ρ f x)) = Spec.D ρ := by
  have key : ∀ x, Spec.D (T ρ f x) = Spec.D ρ := by
    intro x
    obtain ⟨i, hi | hi⟩ := hf
    · have hfe : f = fun y => sgn (y i) := funext hi
      rw [hfe, T_sgn]
      unfold sgn
      split_ifs <;> simp [D_neg]
    · have hfe : f = fun y => (-1) * sgn (y i) := funext fun y => by rw [hi]; ring
      rw [hfe, T_smul, T_sgn]
      unfold sgn
      split_ifs <;> simp [D_neg]
  simp_rw [key]
  exact E_const _

/-- Continue the Boolean bound from the overlap endpoint by crossing rigidity. -/
private theorem continue_from_endpoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → ℝ} (hf : IsBoolean f) (hbal : E f = 0)
    (hstart : Spec.D (27 / 50) ≤ E (fun x => Spec.D (T (27 / 50) f x)))
    {ρ : ℝ} (hlo : 1 / 4 ≤ |ρ|) (hhi : |ρ| ≤ 27 / 50) :
    Spec.D |ρ| ≤ E (fun x => Spec.D (T ρ f x)) := by
  rw [D_expect_abs]
  rcases hhi.eq_or_lt with h_eq | h_lt
  · simpa only [h_eq] using hstart
  · by_contra! hneg
    obtain ⟨r, hr, hr_value, hr_energy⟩ :=
      crossing_lemma hf hbal (by linarith) h_lt (by norm_num) hstart hneg
    have hr_closed : r ∈ Icc (1 / 4 : ℝ) (27 / 50) := ⟨hlo.trans hr.1.le, hr.2⟩
    have hr_open : r ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hr_closed.1], by linarith [hr_closed.2]⟩
    have hd : IsDictator f := prop_10_10 hf hbal hr_open (scalarHyp_of_mem hr_closed) hr_value hr_energy
    exact hneg.ne (dictator_value hd |ρ|)

end QStab.Cont

open SymQStab.Spec (IsBalanced IsBounded deficit)

private theorem deficit_nonneg_iff {N : ℕ} (f : (Fin N → Bool) → ℝ) (ρ : ℝ) :
    0 ≤ deficit ρ f ↔ QStab.Spec.D |ρ| ≤ QStab.E (fun x => QStab.Spec.D (QStab.T ρ f x)) := by
  change 0 ≤ QStab.Spec.deficit ρ f ↔ _
  rw [QStab.Spec.deficit, QStab.spec_expect_eq, sub_nonneg]
  simp only [QStab.spec_noiseOp_eq]

theorem solution :
    (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBounded f → 13 / 25 ≤ |ρ| → |ρ| ≤ 27 / 50 → 0 ≤ deficit ρ f) →
    (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBounded f → 1 / 4 ≤ |ρ| → |ρ| ≤ 27 / 50 → 0 ≤ deficit ρ f) := by
  intro hOverlap N f ρ hfbal hfbdd hlo hhi
  apply (deficit_nonneg_iff f ρ).2
  have hbal : QStab.E f = 0 := (QStab.spec_isBalanced_iff f).mp hfbal
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst N
    have hf0 : f = fun _ => 0 := by
      funext x
      have hE : QStab.E f = f x := by
        simp only [QStab.E, Fintype.card_fin, pow_zero, div_one, Fintype.sum_unique]
        exact congrArg f (Subsingleton.elim _ _)
      exact hE.symm.trans hbal
    simp only [hf0, QStab.T_const, QStab.E_const, QStab.D_zero]
    exact QStab.D_le_sqrt_two |ρ|
  · have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    apply QStab.hull_ineq (hhi.trans (by norm_num)) _ hfbdd hbal
    intro g hg hgmean
    have hgbal : IsBalanced g := (QStab.spec_isBalanced_iff g).mpr hgmean
    have hgbdd : IsBounded g := by
      intro x
      rcases hg x with hx | hx <;> rw [hx] <;> norm_num
    have hstart := (deficit_nonneg_iff g (27 / 50)).1
      (hOverlap N g (27 / 50) hgbal hgbdd (by norm_num) (by norm_num))
    rw [abs_of_nonneg (by norm_num : 0 ≤ (27 / 50 : ℝ))] at hstart
    exact QStab.Cont.continue_from_endpoint hg hgmean hstart hlo hhi

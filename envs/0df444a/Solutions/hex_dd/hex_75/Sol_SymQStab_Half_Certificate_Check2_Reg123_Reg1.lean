-- Prove2me | solution 1 for SymQStab.Half.Certificate.Check2_Reg123_Reg1
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:00:50.013926+00:00
-- url     : https://prove2.me/submissions/7226189d-f4bb-4dae-b4f8-6a14e687aba5


/-
Modified from the Google Research Lean release v1.0.0 for Prove2Me.
Adapted the released assembly to use the registered certificate lemmas.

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
import Theorems.hex_6b.hex_99.Thm_SymQStab_Half_Certificate_Check2_Reg123_Analytic
import Theorems.hex_ab.hex_1e.Thm_SymQStab_Half_Certificate_Check2_Reg123_Ball
import Theorems.hex_63.hex_1f.Thm_SymQStab_Half_Certificate_Kernel_Check0
import Definitions.hex_c5.hex_ab.Def_YuHalf_Profile_IsoHelpers
import Definitions.hex_6e.hex_59.Def_YuHalf_Kernel_Defs
import Definitions.hex_09.hex_49.Def_YuHalf_Cert_YTableP3
import Definitions.hex_19.hex_cb.Def_YuHalf_Cert_Ball96Sound
import Definitions.hex_77.hex_43.Def_YuHalf_Cert_JetSound
import Definitions.hex_a6.hex_d3.Def_YuHalf_Cert_Check0Eval
import Definitions.hex_b7.hex_fd.Def_YuHalf_Cert_Check1Eval
import Definitions.hex_12.hex_ae.Def_YuHalf_Cert_Check2Eval
import Definitions.hex_4b.hex_46.Def_YuHalf_Cert_Check3Eval
import Definitions.hex_a2.hex_0a.Def_YuHalf_Cert_Check4Eval
import Definitions.hex_96.hex_f7.Def_QStab_Stage2_Induction
import Definitions.hex_76.hex_c3.Def_QStab_Stage1_Hull
import Definitions.hex_be.hex_ab.Def_YuHalf_Interface_Kernel_Check0
import Definitions.hex_47.hex_f4.Def_YuHalf_Interface_Profile_IsoProfile
import Definitions.hex_46.hex_2d.Def_YuHalf_Interface_Profile_Check1
import Definitions.hex_98.hex_01.Def_YuHalf_Interface_Check2_Reg123_Ball
import Definitions.hex_8a.hex_58.Def_YuHalf_Interface_Check2_Regions123
import Definitions.hex_1d.hex_3d.Def_YuHalf_Interface_Check2_Reg4_Common
import Definitions.hex_3f.hex_e7.Def_YuHalf_Interface_Duality_CSReduction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval
open YuHalf.Kernel
open YuHalf.Check2

namespace YuHalf.Kernel
open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check0Eval
private theorem G_kern_nonneg : (∀ {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1), 0 ≤ G_kern p) := SymQStab.Half.Certificate.Kernel_Check0.2.2.2.2.2.2.1
private theorem KOde_ge_one : (∀ {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 16), 1 ≤ KOde_real d) := SymQStab.Half.Certificate.Kernel_Check0.2.2.2.2.2.2.2.2.2.2.2.2.1
end YuHalf.Kernel

namespace YuHalf.Check2
open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Kernel
open YuHalf.Cert.Check2Eval
private theorem Bmem_lbOf : (∀ (a : B), Bmem a a.lbOf) := SymQStab.Half.Certificate.Check2_Reg123_Ball.2.2.2.1
private theorem Bmem_ubOf : (∀ (a : B), Bmem a a.ubOf) := SymQStab.Half.Certificate.Check2_Reg123_Ball.2.2.2.2.1
private theorem D_twoPt_ge_of_neg_d2_ge : (∀ {a b d c : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hc : ∀ w ∈ Set.Ioo a b, c ≤ -deriv (deriv G_kern) w), (1 / 2) * d * (1 - d) * (b - a) ^ 2 * c ≤ D_twoPt a b d) := SymQStab.Half.Certificate.Check2_Reg123_Analytic.2.2.2.2.2.2.2.2.2.2.2.1
private theorem D_twoPt_nonneg : (∀ {p0 p1 d : ℝ} (hp0 : 0 ≤ p0) (hp01 : p0 ≤ p1) (hp1 : p1 ≤ 1)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1), 0 ≤ D_twoPt p0 p1 d) := SymQStab.Half.Certificate.Check2_Reg123_Analytic.2.2.2.2.2.2.2.2.2.1
private theorem cL_real_pos : (0 < cL_real) := SymQStab.Half.Certificate.Check2_Reg123_Analytic.1
private theorem fSh_real_continuousOn : (ContinuousOn fSh_real (Set.Icc 0 1)) := SymQStab.Half.Certificate.Check2_Reg123_Analytic.2.2.2.2.2.1
private theorem fSh_real_hasDerivAt : (∀ {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1), HasDerivAt fSh_real (1 - deriv G_kern p / (4 * cL_real)) p) := SymQStab.Half.Certificate.Check2_Reg123_Analytic.2.2.2.2.2.2.1
private theorem fastCD0_props : (0 < fastCD0.w0Lo.lbOf ∧
    0 < fastCD0.phi1Hi.ubOf ∧
    0 < fastCD0.psiHi.ubOf ∧
    0 < fastCD0.cgHi.ubOf ∧
    0 < 4 * cL_real - (1 / 16) * fastCD0.psiHi.ubOf ∧
    fastCD0.cgHi.ubOf * (1 / 8) < 1 ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (1 / 16), fastCD0.w0Lo.lbOf ≤ w0_kern t) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (1 / 16), w0_kern t ≤ fastCD0.w0Hi.ubOf) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (1 / 16), phi1_kern t ≤ fastCD0.phi1Hi.ubOf) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (1 / 16), psi_kern t ≤ fastCD0.psiHi.ubOf) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (1 / 16), cg_kern t ≤ fastCD0.cgHi.ubOf) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (1 / 16), fastCD0.cqLo.lbOf ≤ cq_kern t)) := SymQStab.Half.Certificate.Check2_Reg123_Ball.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem four_cL_real_pos : (0 < 4 * cL_real) := SymQStab.Half.Certificate.Check2_Reg123_Analytic.2.1
private theorem mvt_hasDerivAt_Ioo : (∀ {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hder : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x), ∃ c ∈ Set.Ioo a b, f b - f a = f' c * (b - a)) := SymQStab.Half.Certificate.Check2_Reg123_Analytic.2.2.2.2.2.2.2.1
private theorem sh_twoPt_nonneg : (∀ {p0 p1 : ℝ} (hp0 : 0 ≤ p0) (hp01 : p0 ≤ p1) (hp1 : p1 ≤ 1), 0 ≤ sh_twoPt p0 p1) := SymQStab.Half.Certificate.Check2_Reg123_Analytic.2.2.2.2.2.2.2.2.2.2.1
end YuHalf.Check2

namespace YuHalf.Check2

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval
open YuHalf.Kernel

theorem checkReg1_sound_aux {b : BandSpec} (hb : b.Valid)
    (h1 : checkReg1 b.al.toB b.mu.toB = true)
    {p0 p1 d : ℝ} (hd : 0 < d ∧ d ≤ b.dHiR)
    (hp : 0 ≤ p0 ∧ p0 ≤ p1 ∧ p1 ≤ 1 / 256) :
    TwoPtIneqAux b.alR b.muR b.lamR p0 p1 d := by
  have hd16 : d ≤ 1 / 16 := hd.2.trans (hb.dHi_le_max.trans (by norm_num))
  have hd2  : d ≤ 1 / 2  := hd16.trans (by norm_num)
  have hp1_le1 : p1 ≤ 1 := hp.2.2.trans (by norm_num)
  have hD_nn : 0 ≤ D_twoPt p0 p1 d :=
    D_twoPt_nonneg hp.1 hp.2.1 hp1_le1 hd.1.le (hd2.trans (by norm_num))
  rcases hp.2.1.eq_or_lt with rfl | hp01
  · unfold TwoPtIneqAux D_twoPt sh_twoPt; simp
  · refine ⟨hD_nn, ?_⟩
    set z := p1 - p0
    have hz : 0 < z := sub_pos.mpr hp01
    have hp1_pos : 0 < p1 := lt_of_le_of_lt hp.1 hp01
    set t0 := Real.sqrt p1
    have ht0_pos : 0 < t0 := Real.sqrt_pos.mpr hp1_pos
    have ht0_sq : t0 ^ 2 = p1 := Real.sq_sqrt hp1_pos.le
    have ht0_le : t0 ≤ 1 / 16 := by
      have : Real.sqrt p1 ≤ Real.sqrt ((1 / 16 : ℝ) ^ 2) :=
        Real.sqrt_le_sqrt (by linarith [hp.2.2])
      rwa [Real.sqrt_sq (by norm_num)] at this
    obtain ⟨hw0_pos, hphi1_pos, hpsi_pos, _, hfourL_psi, _, hw0_bd, _, hphi1_bd, hpsi_bd, _, _⟩ :=
      fastCD0_props
    set w0_lo := fastCD0.w0Lo.lbOf
    set phi1_hi := fastCD0.phi1Hi.ubOf
    set psi_hi := fastCD0.psiHi.ubOf
    -- 1. Lower bound on `D_twoPt p0 p1 d`
    have hD_lo : (1 / 2) * d * (1 - d) * z ^ 2 * (w0_lo / t0) ≤ D_twoPt p0 p1 d := by
      apply D_twoPt_ge_of_neg_d2_ge hp.1 hp01 hp1_le1 hd.1.le (hd2.trans (by norm_num))
      intro w hw
      have hw0 : 0 < w := lt_of_le_of_lt hp.1 hw.1
      set tw := Real.sqrt w
      have htw_pos : 0 < tw := Real.sqrt_pos.mpr hw0
      have htw_lt : tw < t0 := Real.sqrt_lt_sqrt hw0.le hw.2
      have htw_sq : tw ^ 2 = w := Real.sq_sqrt hw0.le
      have htw_34 : tw ≤ 3 / 4 := (htw_lt.le.trans ht0_le).trans (by norm_num)
      have hd2_eq := (G_deriv_corner_zero htw_pos htw_34).2.1
      rw [htw_sq] at hd2_eq
      rw [hd2_eq]
      have hw0_tw : w0_lo ≤ w0_kern tw := hw0_bd tw ⟨htw_pos.le, htw_lt.le.trans ht0_le⟩
      calc w0_lo / t0 ≤ w0_lo / tw :=
            div_le_div_of_nonneg_left hw0_pos.le htw_pos htw_lt.le
        _ ≤ w0_kern tw / tw := div_le_div_of_nonneg_right hw0_tw htw_pos.le
    -- 2. Lower bound on `Spair_twoPt + lam * D_twoPt`
    have hal_pos : 0 < b.alR := by linarith [hb.al_gt_half]
    have hal1_nn : 0 ≤ 1 - b.alR := by linarith [hb.al_lt_one]
    have hlam_nn : 0 ≤ b.lamR := by linarith [hb.mu_pos, hb.mu_lt_lam]
    have hG1_lo : t0 ^ 2 * (4 * cL_real - (1 / 16) * psi_hi) ≤ G_kern p1 := by
      rw [← ht0_sq, G_kern_corner_zero ht0_pos.le (ht0_le.trans (by norm_num))]
      have hpsi_t0 : psi_kern t0 ≤ psi_hi := hpsi_bd t0 ⟨ht0_pos.le, ht0_le⟩
      have hmul : t0 * psi_kern t0 ≤ (1 / 16) * psi_hi := by
        calc t0 * psi_kern t0 ≤ t0 * psi_hi := mul_le_mul_of_nonneg_left hpsi_t0 ht0_pos.le
          _ ≤ (1 / 16) * psi_hi := mul_le_mul_of_nonneg_right ht0_le hpsi_pos.le
      have : 4 * cL_real * t0 ^ 2 - t0 ^ 3 * psi_kern t0 =
          t0 ^ 2 * (4 * cL_real - t0 * psi_kern t0) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg t0)
    have hSp_lo : b.alR * t0 ^ 2 * (4 * cL_real - (1 / 16) * psi_hi) ≤
        Spair_twoPt b.alR p0 p1 + b.lamR * D_twoPt p0 p1 d := by
      unfold Spair_twoPt
      have hg0_nn := G_kern_nonneg hp.1 (hp.2.1.trans hp1_le1)
      have h1_term : b.alR * (t0 ^ 2 * (4 * cL_real - (1 / 16) * psi_hi)) ≤ b.alR * G_kern p1 :=
        mul_le_mul_of_nonneg_left hG1_lo hal_pos.le
      nlinarith [mul_nonneg hal1_nn hg0_nn, mul_nonneg hlam_nn hD_nn]
    -- 3. Upper bound on `sh_twoPt p0 p1`
    have hsh_nn : 0 ≤ sh_twoPt p0 p1 := sh_twoPt_nonneg hp.1 hp.2.1 hp1_le1
    have hsh_hi : sh_twoPt p0 p1 ≤ (t0 * phi1_hi / (4 * cL_real)) * z := by
      have hsub : Set.Icc p0 p1 ⊆ Set.Icc 0 1 := fun x hx => ⟨hp.1.trans hx.1, hx.2.trans hp1_le1⟩
      obtain ⟨w, hw, heq⟩ := mvt_hasDerivAt_Ioo hp01 (fSh_real_continuousOn.mono hsub)
        (fun x hx => fSh_real_hasDerivAt (lt_of_le_of_lt hp.1 hx.1) (lt_of_lt_of_le hx.2 hp1_le1))
      unfold sh_twoPt
      rw [heq]
      have hw0 : 0 < w := lt_of_le_of_lt hp.1 hw.1
      set tw := Real.sqrt w
      have htw_pos : 0 < tw := Real.sqrt_pos.mpr hw0
      have htw_lt : tw < t0 := Real.sqrt_lt_sqrt hw0.le hw.2
      have htw_sq : tw ^ 2 = w := Real.sq_sqrt hw0.le
      have hd1_eq := (G_deriv_corner_zero htw_pos ((htw_lt.le.trans ht0_le).trans (by norm_num))).1
      rw [htw_sq] at hd1_eq
      have hder_eq : 1 - deriv G_kern w / (4 * cL_real) = tw * phi1_kern tw / (4 * cL_real) := by
        rw [hd1_eq]; have hcL_ne : cL_real ≠ 0 := cL_real_pos.ne'; field_simp [hcL_ne]; ring
      rw [hder_eq]
      have hphi_tw : phi1_kern tw ≤ phi1_hi := hphi1_bd tw ⟨htw_pos.le, htw_lt.le.trans ht0_le⟩
      have hnum_le : tw * phi1_kern tw ≤ t0 * phi1_hi := by
        calc tw * phi1_kern tw ≤ tw * phi1_hi := mul_le_mul_of_nonneg_left hphi_tw htw_pos.le
          _ ≤ t0 * phi1_hi := mul_le_mul_of_nonneg_right htw_lt.le hphi1_pos.le
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hnum_le four_cL_real_pos.le) hz.le
    have hsh2_hi : (sh_twoPt p0 p1) ^ 2 ≤
        (phi1_hi ^ 2 * (1 / 16) / (16 * cL_real ^ 2)) * t0 * z ^ 2 := by
      have hsq1 : (sh_twoPt p0 p1) ^ 2 ≤ ((t0 * phi1_hi / (4 * cL_real)) * z) ^ 2 :=
        pow_le_pow_left₀ hsh_nn hsh_hi 2
      have ht0_sq_le : t0 ^ 2 ≤ t0 * (1 / 16) := by nlinarith
      calc (sh_twoPt p0 p1) ^ 2 ≤ ((t0 * phi1_hi / (4 * cL_real)) * z) ^ 2 := hsq1
        _ = (phi1_hi ^ 2 / (16 * cL_real ^ 2) * z ^ 2) * t0 ^ 2 := by ring
        _ ≤ (phi1_hi ^ 2 / (16 * cL_real ^ 2) * z ^ 2) * (t0 * (1 / 16)) :=
          mul_le_mul_of_nonneg_left ht0_sq_le (by positivity)
        _ = (phi1_hi ^ 2 * (1 / 16) / (16 * cL_real ^ 2)) * t0 * z ^ 2 := by ring
    -- 4. Upper bound on `(s_real d)^2` from `KOde_real d ≥ 1`
    have hs_pos : 0 < s_real d := s_real_pos hd.1 hd2
    have hs2_le : (s_real d) ^ 2 ≤ 4 * d * (1 - d) := by
      have hk := KOde_ge_one hd.1.le hd16
      rw [KOde_real_eq hd.1 hd2, le_div_iff₀ (pow_pos hs_pos 2), one_mul] at hk
      exact hk
    -- 5. Connect `checkReg1` certified comparison
    set num_val := (2 * w0_lo * (b.alR * cL_real ^ 2)) * (4 * cL_real - (1 / 16) * psi_hi)
    set lb00_val := (num_val / phi1_hi ^ 2) / (1 / 16)
    have hmem_num : Bmem (B.mul (B.mul (B.mul B.two fastCD0.w0Lo) (B.mul b.al.toB (B.sq cL)))
        (B.sub fourL (B.mul t1Corner fastCD0.psiHi))) num_val :=
      Bmem_mul (Bmem_mul (Bmem_mul Bmem_two (Bmem_lbOf _))
        (Bmem_mul (Bmem_RatPair_toB b.al) (Bmem_sq Bmem_cL)))
        (Bmem_sub (Bmem_mul Bmem_four Bmem_cL)
          (Bmem_mul (by simpa [t1Corner] using Bmem_ofRat 1 16) (Bmem_ubOf _)))
    have hmem_lb00 : Bmem (B.div (B.div
        (B.mul (B.mul (B.mul B.two fastCD0.w0Lo) (B.mul b.al.toB (B.sq cL)))
          (B.sub fourL (B.mul t1Corner fastCD0.psiHi)))
        (B.sq fastCD0.phi1Hi)) t1Corner) lb00_val :=
      Bmem_div (Bmem_div hmem_num (Bmem_sq (Bmem_ubOf _)))
        (by simpa [t1Corner] using Bmem_ofRat 1 16)
    have hmu_lt : b.muR < lb00_val := by
      unfold checkReg1 at h1
      exact B.lt_sound h1 (Bmem_RatPair_toB b.mu) hmem_lb00
    -- 6. Combine bounds
    have hd1_pos : 0 < 1 - d := by linarith
    have hprod_lo : ((1 / 2) * d * (1 - d) * z ^ 2 * (w0_lo / t0)) *
        (b.alR * t0 ^ 2 * (4 * cL_real - (1 / 16) * psi_hi)) ≤
        D_twoPt p0 p1 d * (Spair_twoPt b.alR p0 p1 + b.lamR * D_twoPt p0 p1 d) :=
      mul_le_mul hD_lo hSp_lo (by positivity) hD_nn
    have hprod_eq : lb00_val * (4 * d * (1 - d)) *
        ((phi1_hi ^ 2 * (1 / 16) / (16 * cL_real ^ 2)) * t0 * z ^ 2) =
        ((1 / 2) * d * (1 - d) * z ^ 2 * (w0_lo / t0)) *
        (b.alR * t0 ^ 2 * (4 * cL_real - (1 / 16) * psi_hi)) := by
      dsimp [lb00_val, num_val]
      have hcL_ne : cL_real ≠ 0 := cL_real_pos.ne'
      have hp_ne : phi1_hi ≠ 0 := hphi1_pos.ne'
      have ht_ne : t0 ≠ 0 := ht0_pos.ne'
      field_simp [hcL_ne, hp_ne, ht_ne]
      ring
    calc b.muR * (s_real d) ^ 2 * (sh_twoPt p0 p1) ^ 2
        ≤ lb00_val * (s_real d) ^ 2 * (sh_twoPt p0 p1) ^ 2 := by
          gcongr
      _ ≤ lb00_val * (4 * d * (1 - d)) *
          ((phi1_hi ^ 2 * (1 / 16) / (16 * cL_real ^ 2)) * t0 * z ^ 2) := by
          have hlb_pos : 0 ≤ lb00_val := le_trans hb.mu_pos.le hmu_lt.le
          have h4d_nn : 0 ≤ 4 * d * (1 - d) := mul_nonneg (mul_nonneg (by norm_num) hd.1.le) hd1_pos.le
          exact mul_le_mul (mul_le_mul_of_nonneg_left hs2_le hlb_pos) hsh2_hi
            (sq_nonneg _) (mul_nonneg hlb_pos h4d_nn)
      _ = ((1 / 2) * d * (1 - d) * z ^ 2 * (w0_lo / t0)) *
          (b.alR * t0 ^ 2 * (4 * cL_real - (1 / 16) * psi_hi)) := hprod_eq
      _ ≤ D_twoPt p0 p1 d * (Spair_twoPt b.alR p0 p1 + b.lamR * D_twoPt p0 p1 d) := hprod_lo

end YuHalf.Check2


theorem solution :
    (∀ {b : BandSpec} (hb : b.Valid)
    (h1 : checkReg1 b.al.toB b.mu.toB = true)
    {p0 p1 d : ℝ} (hd : 0 < d ∧ d ≤ b.dHiR)
    (hp : 0 ≤ p0 ∧ p0 ≤ p1 ∧ p1 ≤ 1 / 256), TwoPtIneqAux b.alR b.muR b.lamR p0 p1 d) := @YuHalf.Check2.checkReg1_sound_aux

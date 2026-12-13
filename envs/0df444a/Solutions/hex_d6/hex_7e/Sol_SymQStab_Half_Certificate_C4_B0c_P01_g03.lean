-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0c_P01_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:32:18.365412+00:00
-- url     : https://prove2.me/submissions/398e17b5-695b-49cb-b743-4b9958a8908e

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-
Modified from the Google Research Lean release v1.0.0 for Prove2Me.
Split the upstream replay at complete witness trees. Imports use registered Prove2Me modules.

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
import Definitions.hex_a5.hex_b7.Def_YuHalf_Cert_Data_C4_B0c_Base
import Definitions.hex_c3.hex_6d.Def_YuHalf_Cert_Check4Fast

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast
open YuHalf.Cert.Data

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast

private theorem c4_B0c_sub_28_p0 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 55622275 55622275) (.lf 62421719 65544866)) (.spT (.lf 55334364 55334364) (.lf 62208676 65301388))) (.spC (.spT (.lf 55068793 55068793) (.lf 61936419 64998756)) (.spT (.lf 54823541 54823541) (.lf 61725032 64757170)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_28_p1 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 54596821 54596821) (.lf 61514315 64546599)) (.spT (.lf 54387046 54387046) (.lf 61394287 64366557))) (.spC (.spT (.lf 54192797 54192797) (.lf 61214829 64157121)) (.spT (.lf 54012811 54012811) (.lf 61035664 63977956)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_28_p2 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 53845951 53845951) (.lf 60890611 63802951)) (.spT (.lf 53691197 53691197) (.lf 60771800 63684140))) (.spC (.spT (.lf 53547627 53547627) (.lf 60653293 63535944)) (.spT (.lf 53414411 53414411) (.lf 60564489 63417539)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_28_p3 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 53290794 53290794) (.lf 60475741 63328863)) (.spT (.lf 53176092 53176092) (.lf 60387240 63210862))) (.spC (.spT (.lf 53069682 53069682) (.lf 60298883 63122548)) (.spT (.lf 52970995 52970995) (.lf 60210598 63004834)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_28_p4 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 52879513 52879513) (.lf 60157154 62952603)) (.spT (.lf 52794760 52794760) (.lf 60098435 62864525))) (.spC (.spT (.lf 52716300 52716300) (.lf 60039774 62805864)) (.spT (.lf 52643734 52643734) (.lf 59981170 62747260)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_28_p5 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 52576692 52576692) (.lf 59951996 62688813)) (.spT (.lf 52514835 52514835) (.lf 59922737 62630295))) (.spC (.spT (.lf 52457850 52457850) (.lf 59864247 62571819)) (.spT (.lf 52405446 52405446) (.lf 59835017 62542589)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_28_p6 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 52357356 52357356) (.lf 59835131 62513458)) (.spT (.lf 52313331 52313331) (.lf 59805929 62484256))) (.spC (.spT (.lf 52273140 52273140) (.lf 59776741 62455068)) (.spT (.lf 52236568 52236568) (.lf 59776741 62425880)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_28_p7 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 52203416 52203416) (.lf 69933841 69933841)) (.spT (.lf 52173497 52173497) (.lf 69937496 69937496))) (.spC (.spT (.lf 52146639 52146639) (.lf 69944008 69944008)) (.spT (.lf 52122680 52122680) (.lf 69953219 69953219)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_28 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 55622275 55622275) (.lf 62421719 65544866)) (.spT (.lf 55334364 55334364) (.lf 62208676 65301388))) (.spC (.spT (.lf 55068793 55068793) (.lf 61936419 64998756)) (.spT (.lf 54823541 54823541) (.lf 61725032 64757170)))) (.spC (.spC (.spT (.lf 54596821 54596821) (.lf 61514315 64546599)) (.spT (.lf 54387046 54387046) (.lf 61394287 64366557))) (.spC (.spT (.lf 54192797 54192797) (.lf 61214829 64157121)) (.spT (.lf 54012811 54012811) (.lf 61035664 63977956))))) (.spC (.spC (.spC (.spT (.lf 53845951 53845951) (.lf 60890611 63802951)) (.spT (.lf 53691197 53691197) (.lf 60771800 63684140))) (.spC (.spT (.lf 53547627 53547627) (.lf 60653293 63535944)) (.spT (.lf 53414411 53414411) (.lf 60564489 63417539)))) (.spC (.spC (.spT (.lf 53290794 53290794) (.lf 60475741 63328863)) (.spT (.lf 53176092 53176092) (.lf 60387240 63210862))) (.spC (.spT (.lf 53069682 53069682) (.lf 60298883 63122548)) (.spT (.lf 52970995 52970995) (.lf 60210598 63004834)))))) (.spC (.spC (.spC (.spC (.spT (.lf 52879513 52879513) (.lf 60157154 62952603)) (.spT (.lf 52794760 52794760) (.lf 60098435 62864525))) (.spC (.spT (.lf 52716300 52716300) (.lf 60039774 62805864)) (.spT (.lf 52643734 52643734) (.lf 59981170 62747260)))) (.spC (.spC (.spT (.lf 52576692 52576692) (.lf 59951996 62688813)) (.spT (.lf 52514835 52514835) (.lf 59922737 62630295))) (.spC (.spT (.lf 52457850 52457850) (.lf 59864247 62571819)) (.spT (.lf 52405446 52405446) (.lf 59835017 62542589))))) (.spC (.spC (.spC (.spT (.lf 52357356 52357356) (.lf 59835131 62513458)) (.spT (.lf 52313331 52313331) (.lf 59805929 62484256))) (.spC (.spT (.lf 52273140 52273140) (.lf 59776741 62455068)) (.spT (.lf 52236568 52236568) (.lf 59776741 62425880)))) (.spC (.spC (.spT (.lf 52203416 52203416) (.lf 69933841 69933841)) (.spT (.lf 52173497 52173497) (.lf 69937496 69937496))) (.spC (.spT (.lf 52146639 52146639) (.lf 69944008 69944008)) (.spT (.lf 52122680 52122680) (.lf 69953219 69953219))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩) (by decide +kernel) c4_B0c_sub_28_p0 c4_B0c_sub_28_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩) (by decide +kernel) c4_B0c_sub_28_p2 c4_B0c_sub_28_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩) (by decide +kernel) c4_B0c_sub_28_p4 c4_B0c_sub_28_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩) (by decide +kernel) c4_B0c_sub_28_p6 c4_B0c_sub_28_p7)))

private theorem c4_B0c_sub_29_p0 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 94532467 99937658) (.lf 94532467 99937658)) (.lf 110503705 117635517)) (.spT (.spC (.lf 94394127 99640132) (.lf 94394127 99640132)) (.lf 110341993 117312092))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_29_p1 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 93825574 99450591) (.lf 93825574 99450591)) (.lf 110180490 117096685)) (.spT (.spC (.lf 93733947 99306426) (.lf 93733947 99306426)) (.lf 110072892 116935288))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_29_p2 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 93734215 99253102) (.lf 93734215 99253102)) (.lf 110073207 116882014)) (.spT (.spC (.lf 93734215 98769381) (.lf 93734215 98769381)) (.lf 110073207 116828267))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_29_p3 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 93734193 98715639) (.lf 93734193 98715639)) (.lf 110073181 116774520)) (.spT (.spC (.lf 93825775 98751768) (.lf 93825775 98751768)) (.lf 110180727 116828293))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_29_p4 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 93869288 98741259) (.lf 93869288 98741259)) (.lf 130817057 130817057)) (.spT (.spC (.lf 94006859 98822456) (.lf 94006859 98822456)) (.lf 130983492 130983492))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_29_p5 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 94098752 98912610) (.lf 94098752 98912610)) (.lf 131168793 131168793)) (.spT (.spC (.lf 94190645 99002818) (.lf 94190645 99002818)) (.lf 131370265 131370265))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_29_p6 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 93942419 99075888) (.lf 93942419 99075888)) (.lf 131585633 131585633)) (.spT (.spC (.lf 93988289 99027979) (.lf 93988289 99027979)) (.lf 131812970 131812970))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_29_p7 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 87664266 87664266) (.lf 94033890 99071647)) (.spT (.lf 87701494 87701494) (.lf 94125900 99163657))) (.lf 132050632 132050632)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_29_p8 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 87741377 87741377) (.lf 94150606 99177617)) (.spT (.lf 87783757 87783757) (.lf 94242370 99223499))) (.lf 132297211 132297211)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_29 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 94532467 99937658) (.lf 94532467 99937658)) (.lf 110503705 117635517)) (.spT (.spC (.lf 94394127 99640132) (.lf 94394127 99640132)) (.lf 110341993 117312092))) (.spC (.spT (.spC (.lf 93825574 99450591) (.lf 93825574 99450591)) (.lf 110180490 117096685)) (.spT (.spC (.lf 93733947 99306426) (.lf 93733947 99306426)) (.lf 110072892 116935288)))) (.spC (.spC (.spT (.spC (.lf 93734215 99253102) (.lf 93734215 99253102)) (.lf 110073207 116882014)) (.spT (.spC (.lf 93734215 98769381) (.lf 93734215 98769381)) (.lf 110073207 116828267))) (.spC (.spT (.spC (.lf 93734193 98715639) (.lf 93734193 98715639)) (.lf 110073181 116774520)) (.spT (.spC (.lf 93825775 98751768) (.lf 93825775 98751768)) (.lf 110180727 116828293))))) (.spC (.spC (.spC (.spT (.spC (.lf 93869288 98741259) (.lf 93869288 98741259)) (.lf 130817057 130817057)) (.spT (.spC (.lf 94006859 98822456) (.lf 94006859 98822456)) (.lf 130983492 130983492))) (.spC (.spT (.spC (.lf 94098752 98912610) (.lf 94098752 98912610)) (.lf 131168793 131168793)) (.spT (.spC (.lf 94190645 99002818) (.lf 94190645 99002818)) (.lf 131370265 131370265)))) (.spC (.spC (.spT (.spC (.lf 93942419 99075888) (.lf 93942419 99075888)) (.lf 131585633 131585633)) (.spT (.spC (.lf 93988289 99027979) (.lf 93988289 99027979)) (.lf 131812970 131812970))) (.spC (.spT (.spC (.spT (.lf 87664266 87664266) (.lf 94033890 99071647)) (.spT (.lf 87701494 87701494) (.lf 94125900 99163657))) (.lf 132050632 132050632)) (.spT (.spC (.spT (.lf 87741377 87741377) (.lf 94150606 99177617)) (.spT (.lf 87783757 87783757) (.lf 94242370 99223499))) (.lf 132297211 132297211)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩) (by decide +kernel) c4_B0c_sub_29_p0 c4_B0c_sub_29_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩) (by decide +kernel) c4_B0c_sub_29_p2 c4_B0c_sub_29_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩) (by decide +kernel) c4_B0c_sub_29_p4 c4_B0c_sub_29_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩) (by decide +kernel) c4_B0c_sub_29_p6 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩) (by decide +kernel) c4_B0c_sub_29_p7 c4_B0c_sub_29_p8))))

private theorem c4_B0c_sub_30_p0 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 174878035 189020806) (.lf 174878035 189020806)) (.lf 247984692 247984692)) (.spT (.spC (.lf 173867052 187792399) (.lf 173867052 187792399)) (.lf 248850478 248850478))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_30_p1 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 174629999 188333803) (.lf 174629999 188333803)) (.lf 249929881 249929881)) (.spT (.spC (.lf 175399671 188879383) (.lf 175399671 188879383)) (.lf 251147011 251147011))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_30_p2 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 165475161 165475161) (.lf 176167942 189933043)) (.spT (.lf 165785353 165785353) (.lf 176512357 190277458))) (.lf 252453443 252453443)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_30_p3 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 166112640 166112640) (.lf 177030665 190703606)) (.spT (.lf 166454341 166454341) (.lf 177376766 191049707))) (.lf 253817290 253817290)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_30_p4 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 166808203 166808203) (.lf 177810423 191442149)) (.spT (.lf 167172328 167172328) (.lf 178245593 191877319))) (.lf 255217028 255217028)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_30_p5 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 167545107 167545107) (.lf 178681189 192290799)) (.spT (.lf 167925168 167925168) (.lf 179118490 192728100))) (.lf 256637849 256637849)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_30 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 174878035 189020806) (.lf 174878035 189020806)) (.lf 247984692 247984692)) (.spT (.spC (.lf 173867052 187792399) (.lf 173867052 187792399)) (.lf 248850478 248850478))) (.spC (.spT (.spC (.lf 174629999 188333803) (.lf 174629999 188333803)) (.lf 249929881 249929881)) (.spT (.spC (.lf 175399671 188879383) (.lf 175399671 188879383)) (.lf 251147011 251147011)))) (.spC (.spC (.spT (.spC (.spT (.lf 165475161 165475161) (.lf 176167942 189933043)) (.spT (.lf 165785353 165785353) (.lf 176512357 190277458))) (.lf 252453443 252453443)) (.spT (.spC (.spT (.lf 166112640 166112640) (.lf 177030665 190703606)) (.spT (.lf 166454341 166454341) (.lf 177376766 191049707))) (.lf 253817290 253817290))) (.spC (.spT (.spC (.spT (.lf 166808203 166808203) (.lf 177810423 191442149)) (.spT (.lf 167172328 167172328) (.lf 178245593 191877319))) (.lf 255217028 255217028)) (.spT (.spC (.spT (.lf 167545107 167545107) (.lf 178681189 192290799)) (.spT (.lf 167925168 167925168) (.lf 179118490 192728100))) (.lf 256637849 256637849))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩) (by decide +kernel) c4_B0c_sub_30_p0 c4_B0c_sub_30_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩) (by decide +kernel) c4_B0c_sub_30_p2 c4_B0c_sub_30_p3) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩) (by decide +kernel) c4_B0c_sub_30_p4 c4_B0c_sub_30_p5)))

private theorem c4_B0c_sub_31_p0 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 297801425 334678195) (.lf 328608469 371903373)) (.spT (.lf 299402508 335923552) (.lf 330375181 373348865))) (.spC (.lf 449232677 526350900) (.lf 449232677 526350900))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_31_p1 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 301310726 337456802) (.lf 332480801 375120643)) (.spT (.lf 303228963 339170876) (.lf 334597476 377074497))) (.lf 455416804 532019933)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_31_p2 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 305309365 340981037) (.lf 336893093 379144707)) (.spT (.lf 307254011 342718709) (.lf 339038908 381125460))) (.lf 461686652 538534199)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_31_p3 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 309208953 344686918) (.lf 341196086 383338037)) (.spT (.lf 311483663 346577934) (.lf 343706111 385513392))) (.lf 469628805 544754346)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_31 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 297801425 334678195) (.lf 328608469 371903373)) (.spT (.lf 299402508 335923552) (.lf 330375181 373348865))) (.spC (.lf 449232677 526350900) (.lf 449232677 526350900))) (.spT (.spC (.spT (.lf 301310726 337456802) (.lf 332480801 375120643)) (.spT (.lf 303228963 339170876) (.lf 334597476 377074497))) (.lf 455416804 532019933))) (.spC (.spT (.spC (.spT (.lf 305309365 340981037) (.lf 336893093 379144707)) (.spT (.lf 307254011 342718709) (.lf 339038908 381125460))) (.lf 461686652 538534199)) (.spT (.spC (.spT (.lf 309208953 344686918) (.lf 341196086 383338037)) (.spT (.lf 311483663 346577934) (.lf 343706111 385513392))) (.lf 469628805 544754346)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩) (by decide +kernel) c4_B0c_sub_31_p0 c4_B0c_sub_31_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩) (by decide +kernel) c4_B0c_sub_31_p2 c4_B0c_sub_31_p3))

private theorem c4_B0c_sub_32_p0 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 566949076 687016750) (.lf 622914006 769747517)) (.spT (.lf 573405831 694910469) (.lf 632723676 778944082))) (.spC (.lf 850593268 1125780313) (.lf 850593268 1125780313))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_32_p1 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 583404957 703944216) (.lf 642372770 788004716)) (.spT (.lf 592309710 712149685) (.lf 652177574 797493235))) (.spC (.lf 877596229 1154252823) (.lf 877596229 1154252823))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_32 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 566949076 687016750) (.lf 622914006 769747517)) (.spT (.lf 573405831 694910469) (.lf 632723676 778944082))) (.spC (.lf 850593268 1125780313) (.lf 850593268 1125780313))) (.spT (.spC (.spT (.lf 583404957 703944216) (.lf 642372770 788004716)) (.spT (.lf 592309710 712149685) (.lf 652177574 797493235))) (.spC (.lf 877596229 1154252823) (.lf 877596229 1154252823)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) c4_B0c_sub_32_p0 c4_B0c_sub_32_p1)

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 55622275 55622275) (.lf 62421719 65544866)) (.spT (.lf 55334364 55334364) (.lf 62208676 65301388))) (.spC (.spT (.lf 55068793 55068793) (.lf 61936419 64998756)) (.spT (.lf 54823541 54823541) (.lf 61725032 64757170)))) (.spC (.spC (.spT (.lf 54596821 54596821) (.lf 61514315 64546599)) (.spT (.lf 54387046 54387046) (.lf 61394287 64366557))) (.spC (.spT (.lf 54192797 54192797) (.lf 61214829 64157121)) (.spT (.lf 54012811 54012811) (.lf 61035664 63977956))))) (.spC (.spC (.spC (.spT (.lf 53845951 53845951) (.lf 60890611 63802951)) (.spT (.lf 53691197 53691197) (.lf 60771800 63684140))) (.spC (.spT (.lf 53547627 53547627) (.lf 60653293 63535944)) (.spT (.lf 53414411 53414411) (.lf 60564489 63417539)))) (.spC (.spC (.spT (.lf 53290794 53290794) (.lf 60475741 63328863)) (.spT (.lf 53176092 53176092) (.lf 60387240 63210862))) (.spC (.spT (.lf 53069682 53069682) (.lf 60298883 63122548)) (.spT (.lf 52970995 52970995) (.lf 60210598 63004834)))))) (.spC (.spC (.spC (.spC (.spT (.lf 52879513 52879513) (.lf 60157154 62952603)) (.spT (.lf 52794760 52794760) (.lf 60098435 62864525))) (.spC (.spT (.lf 52716300 52716300) (.lf 60039774 62805864)) (.spT (.lf 52643734 52643734) (.lf 59981170 62747260)))) (.spC (.spC (.spT (.lf 52576692 52576692) (.lf 59951996 62688813)) (.spT (.lf 52514835 52514835) (.lf 59922737 62630295))) (.spC (.spT (.lf 52457850 52457850) (.lf 59864247 62571819)) (.spT (.lf 52405446 52405446) (.lf 59835017 62542589))))) (.spC (.spC (.spC (.spT (.lf 52357356 52357356) (.lf 59835131 62513458)) (.spT (.lf 52313331 52313331) (.lf 59805929 62484256))) (.spC (.spT (.lf 52273140 52273140) (.lf 59776741 62455068)) (.spT (.lf 52236568 52236568) (.lf 59776741 62425880)))) (.spC (.spC (.spT (.lf 52203416 52203416) (.lf 69933841 69933841)) (.spT (.lf 52173497 52173497) (.lf 69937496 69937496))) (.spC (.spT (.lf 52146639 52146639) (.lf 69944008 69944008)) (.spT (.lf 52122680 52122680) (.lf 69953219 69953219))))))) = true) ∧
    (evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 94532467 99937658) (.lf 94532467 99937658)) (.lf 110503705 117635517)) (.spT (.spC (.lf 94394127 99640132) (.lf 94394127 99640132)) (.lf 110341993 117312092))) (.spC (.spT (.spC (.lf 93825574 99450591) (.lf 93825574 99450591)) (.lf 110180490 117096685)) (.spT (.spC (.lf 93733947 99306426) (.lf 93733947 99306426)) (.lf 110072892 116935288)))) (.spC (.spC (.spT (.spC (.lf 93734215 99253102) (.lf 93734215 99253102)) (.lf 110073207 116882014)) (.spT (.spC (.lf 93734215 98769381) (.lf 93734215 98769381)) (.lf 110073207 116828267))) (.spC (.spT (.spC (.lf 93734193 98715639) (.lf 93734193 98715639)) (.lf 110073181 116774520)) (.spT (.spC (.lf 93825775 98751768) (.lf 93825775 98751768)) (.lf 110180727 116828293))))) (.spC (.spC (.spC (.spT (.spC (.lf 93869288 98741259) (.lf 93869288 98741259)) (.lf 130817057 130817057)) (.spT (.spC (.lf 94006859 98822456) (.lf 94006859 98822456)) (.lf 130983492 130983492))) (.spC (.spT (.spC (.lf 94098752 98912610) (.lf 94098752 98912610)) (.lf 131168793 131168793)) (.spT (.spC (.lf 94190645 99002818) (.lf 94190645 99002818)) (.lf 131370265 131370265)))) (.spC (.spC (.spT (.spC (.lf 93942419 99075888) (.lf 93942419 99075888)) (.lf 131585633 131585633)) (.spT (.spC (.lf 93988289 99027979) (.lf 93988289 99027979)) (.lf 131812970 131812970))) (.spC (.spT (.spC (.spT (.lf 87664266 87664266) (.lf 94033890 99071647)) (.spT (.lf 87701494 87701494) (.lf 94125900 99163657))) (.lf 132050632 132050632)) (.spT (.spC (.spT (.lf 87741377 87741377) (.lf 94150606 99177617)) (.spT (.lf 87783757 87783757) (.lf 94242370 99223499))) (.lf 132297211 132297211)))))) = true) ∧
    (evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 174878035 189020806) (.lf 174878035 189020806)) (.lf 247984692 247984692)) (.spT (.spC (.lf 173867052 187792399) (.lf 173867052 187792399)) (.lf 248850478 248850478))) (.spC (.spT (.spC (.lf 174629999 188333803) (.lf 174629999 188333803)) (.lf 249929881 249929881)) (.spT (.spC (.lf 175399671 188879383) (.lf 175399671 188879383)) (.lf 251147011 251147011)))) (.spC (.spC (.spT (.spC (.spT (.lf 165475161 165475161) (.lf 176167942 189933043)) (.spT (.lf 165785353 165785353) (.lf 176512357 190277458))) (.lf 252453443 252453443)) (.spT (.spC (.spT (.lf 166112640 166112640) (.lf 177030665 190703606)) (.spT (.lf 166454341 166454341) (.lf 177376766 191049707))) (.lf 253817290 253817290))) (.spC (.spT (.spC (.spT (.lf 166808203 166808203) (.lf 177810423 191442149)) (.spT (.lf 167172328 167172328) (.lf 178245593 191877319))) (.lf 255217028 255217028)) (.spT (.spC (.spT (.lf 167545107 167545107) (.lf 178681189 192290799)) (.spT (.lf 167925168 167925168) (.lf 179118490 192728100))) (.lf 256637849 256637849))))) = true) ∧
    (evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 297801425 334678195) (.lf 328608469 371903373)) (.spT (.lf 299402508 335923552) (.lf 330375181 373348865))) (.spC (.lf 449232677 526350900) (.lf 449232677 526350900))) (.spT (.spC (.spT (.lf 301310726 337456802) (.lf 332480801 375120643)) (.spT (.lf 303228963 339170876) (.lf 334597476 377074497))) (.lf 455416804 532019933))) (.spC (.spT (.spC (.spT (.lf 305309365 340981037) (.lf 336893093 379144707)) (.spT (.lf 307254011 342718709) (.lf 339038908 381125460))) (.lf 461686652 538534199)) (.spT (.spC (.spT (.lf 309208953 344686918) (.lf 341196086 383338037)) (.spT (.lf 311483663 346577934) (.lf 343706111 385513392))) (.lf 469628805 544754346)))) = true) ∧
    (evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 566949076 687016750) (.lf 622914006 769747517)) (.spT (.lf 573405831 694910469) (.lf 632723676 778944082))) (.spC (.lf 850593268 1125780313) (.lf 850593268 1125780313))) (.spT (.spC (.spT (.lf 583404957 703944216) (.lf 642372770 788004716)) (.spT (.lf 592309710 712149685) (.lf 652177574 797493235))) (.spC (.lf 877596229 1154252823) (.lf 877596229 1154252823)))) = true) :=
  ⟨c4_B0c_sub_28, c4_B0c_sub_29, c4_B0c_sub_30, c4_B0c_sub_31, c4_B0c_sub_32⟩

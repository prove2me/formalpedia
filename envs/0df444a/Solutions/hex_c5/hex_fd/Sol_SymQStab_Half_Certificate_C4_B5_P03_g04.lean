-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B5_P03_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:43:57.938987+00:00
-- url     : https://prove2.me/submissions/317b7217-2d4f-4287-ad3d-63098f0788b5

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
import Definitions.hex_35.hex_95.Def_YuHalf_Cert_Data_C4_B5_Base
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

private theorem c4_B5_sub_81_p0 :
    evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 112661092 136403321) (.lf 132299265 160692639)) (.spT (.lf 113323156 136455709) (.lf 133076733 160627850))) (.spC (.spT (.lf 113838422 136419558) (.lf 133989131 160757428)) (.spT (.lf 114619666 136713070) (.lf 134908665 160954471)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_81_p1 :
    evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 115779884 136780042) (.lf 135961698 161210660)) (.spT (.lf 116209190 136976341) (.lf 137094712 161610547))) (.spC (.spT (.lf 117175602 137172679) (.lf 138234811 162011746)) (.spT (.lf 118210519 137495925) (.lf 139455727 162554376)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_81 :
    evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 112661092 136403321) (.lf 132299265 160692639)) (.spT (.lf 113323156 136455709) (.lf 133076733 160627850))) (.spC (.spT (.lf 113838422 136419558) (.lf 133989131 160757428)) (.spT (.lf 114619666 136713070) (.lf 134908665 160954471)))) (.spC (.spC (.spT (.lf 115779884 136780042) (.lf 135961698 161210660)) (.spT (.lf 116209190 136976341) (.lf 137094712 161610547))) (.spC (.spT (.lf 117175602 137172679) (.lf 138234811 162011746)) (.spT (.lf 118210519 137495925) (.lf 139455727 162554376))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) c4_B5_sub_81_p0 c4_B5_sub_81_p1)

private theorem c4_B5_sub_82_p0 :
    evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 211198462 257495825) (.lf 211198462 257495825)) (.lf 250309289 305406587)) (.spT (.spC (.lf 214728820 257925583) (.lf 214728820 257925583)) (.lf 254493417 306637213))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_82_p1 :
    evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 218326061 259118100) (.lf 218326061 259118100)) (.lf 299187565 357162674)) (.spT (.spC (.lf 222412953 261269594) (.lf 222412953 261269594)) (.lf 263600537 310179850))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_82 :
    evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 211198462 257495825) (.lf 211198462 257495825)) (.lf 250309289 305406587)) (.spT (.spC (.lf 214728820 257925583) (.lf 214728820 257925583)) (.lf 254493417 306637213))) (.spC (.spT (.spC (.lf 218326061 259118100) (.lf 218326061 259118100)) (.lf 299187565 357162674)) (.spT (.spC (.lf 222412953 261269594) (.lf 222412953 261269594)) (.lf 263600537 310179850)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) c4_B5_sub_82_p0 c4_B5_sub_82_p1)

theorem c4_B5_sub_83 :
    evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 403796593 497965821) (.lf 407778808 499558707)) (.lf 558807997 692120922)) (.spT (.spC (.spT (.lf 378950971 454381389) (.lf 419055933 503489506)) (.lf 424024976 506388115)) (.lf 581071263 700732895))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_84 :
    evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 707925318 883821557) (.lf 779479060 978211600)) (.spT (.lf 734546440 894066049) (.lf 810534002 990633577))) (.spC (.lf 1079593165 1357139276) (.lf 1079593165 1357139276))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_85 :
    evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1351563772 1728080681) (.lf 1605703968 2080411408)) (.spT (.lf 1945747752 2585961369) (.lf 2052155832 2745573489))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_bot_s1_3 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 4)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 4)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B5_sub_87_p0 :
    evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16797827 19349329) (.lf 19458117 22465668)) (.spT (.lf 18864178 18864178) (.lf 19439096 22427627))) (.lf 30136267 34849998)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_87_p1 :
    evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩ ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18835089 18835089) (.lf 19419200 22398197)) (.spT (.lf 18806294 18806294) (.lf 19409714 22360250))) (.lf 30136267 34801548)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_87_p2 :
    evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩ ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18777791 18777791) (.lf 19380218 22333107)) (.spT (.lf 18749576 18749576) (.lf 19370764 22295292))) (.lf 30203644 34783337)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_87_p3 :
    evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩ ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18721646 18721646) (.lf 19351857 22259802)) (.spT (.lf 16622385 19133660) (.lf 19342412 22231468))) (.lf 30174163 34765124)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_87_p4 :
    evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16614297 19032220) (.lf 19333000 22204040)) (.spT (.lf 16598072 18997558) (.lf 19314120 22166281))) (.lf 30207812 34665518)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_87_p5 :
    evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩ ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16580845 18972928) (.lf 19294074 22138362)) (.spT (.lf 16564669 18938369) (.lf 19275251 22100715))) (.lf 30193062 34650367)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_87_p6 :
    evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩ ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16563481 18920269) (.lf 19273869 22082388)) (.spT (.lf 16547353 18885813) (.lf 19255102 22044853))) (.lf 30226626 34599043)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_87_p7 :
    evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16539273 18860893) (.lf 19245700 22018391)) (.spT (.lf 16523153 18835834) (.lf 19226942 21990254))) (.lf 30211867 34547693)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_87_p8 :
    evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16507061 18803228) (.lf 19208216 21954576)) (.spT (.lf 16424009 18776642) (.lf 19198842 21926452))) (.lf 30197173 34496532)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_87_p9 :
    evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩ ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16415989 18751758) (.lf 19189467 21900029)) (.spT (.lf 16399958 18726722) (.lf 19170727 21871920))) (.lf 30182428 34445232)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_87_p10 :
    evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩ ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16391943 18701468) (.lf 19161358 21845129)) (.spT (.lf 16383927 18674896) (.lf 19151988 21817019))) (.lf 30182428 34409071)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_87_p11 :
    evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16299973 18648895) (.lf 19141252 21789257)) (.spT (.lf 16284063 18623935) (.lf 19122569 21761231))) (.lf 30215889 34406012)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_87_p12 :
    evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16276107 18599014) (.lf 19113227 21734778)) (.spT (.lf 16342781 18581872) (.lf 19103890 21716104))) (.lf 30201128 34354707)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_87_p13 :
    evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩ ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16258903 18545977) (.lf 19093024 21678426)) (.spT (.lf 16317550 18521092) (.lf 19074397 21650485))) (.lf 30249296 34366749)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_87_p14 :
    evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩ ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16235114 18421729) (.lf 19065088 21624068)) (.spT (.lf 16227186 18404674) (.lf 19055778 21605450))) (.lf 30234533 34315508)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_87_p15 :
    evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16219259 18453839) (.lf 19046469 21578651)) (.spT (.lf 16211332 18427439) (.lf 19037160 21550723))) (.lf 30234533 34279400)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_87 :
    evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16797827 19349329) (.lf 19458117 22465668)) (.spT (.lf 18864178 18864178) (.lf 19439096 22427627))) (.lf 30136267 34849998)) (.spT (.spC (.spT (.lf 18835089 18835089) (.lf 19419200 22398197)) (.spT (.lf 18806294 18806294) (.lf 19409714 22360250))) (.lf 30136267 34801548))) (.spC (.spT (.spC (.spT (.lf 18777791 18777791) (.lf 19380218 22333107)) (.spT (.lf 18749576 18749576) (.lf 19370764 22295292))) (.lf 30203644 34783337)) (.spT (.spC (.spT (.lf 18721646 18721646) (.lf 19351857 22259802)) (.spT (.lf 16622385 19133660) (.lf 19342412 22231468))) (.lf 30174163 34765124)))) (.spC (.spC (.spT (.spC (.spT (.lf 16614297 19032220) (.lf 19333000 22204040)) (.spT (.lf 16598072 18997558) (.lf 19314120 22166281))) (.lf 30207812 34665518)) (.spT (.spC (.spT (.lf 16580845 18972928) (.lf 19294074 22138362)) (.spT (.lf 16564669 18938369) (.lf 19275251 22100715))) (.lf 30193062 34650367))) (.spC (.spT (.spC (.spT (.lf 16563481 18920269) (.lf 19273869 22082388)) (.spT (.lf 16547353 18885813) (.lf 19255102 22044853))) (.lf 30226626 34599043)) (.spT (.spC (.spT (.lf 16539273 18860893) (.lf 19245700 22018391)) (.spT (.lf 16523153 18835834) (.lf 19226942 21990254))) (.lf 30211867 34547693))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16507061 18803228) (.lf 19208216 21954576)) (.spT (.lf 16424009 18776642) (.lf 19198842 21926452))) (.lf 30197173 34496532)) (.spT (.spC (.spT (.lf 16415989 18751758) (.lf 19189467 21900029)) (.spT (.lf 16399958 18726722) (.lf 19170727 21871920))) (.lf 30182428 34445232))) (.spC (.spT (.spC (.spT (.lf 16391943 18701468) (.lf 19161358 21845129)) (.spT (.lf 16383927 18674896) (.lf 19151988 21817019))) (.lf 30182428 34409071)) (.spT (.spC (.spT (.lf 16299973 18648895) (.lf 19141252 21789257)) (.spT (.lf 16284063 18623935) (.lf 19122569 21761231))) (.lf 30215889 34406012)))) (.spC (.spC (.spT (.spC (.spT (.lf 16276107 18599014) (.lf 19113227 21734778)) (.spT (.lf 16342781 18581872) (.lf 19103890 21716104))) (.lf 30201128 34354707)) (.spT (.spC (.spT (.lf 16258903 18545977) (.lf 19093024 21678426)) (.spT (.lf 16317550 18521092) (.lf 19074397 21650485))) (.lf 30249296 34366749))) (.spC (.spT (.spC (.spT (.lf 16235114 18421729) (.lf 19065088 21624068)) (.spT (.lf 16227186 18404674) (.lf 19055778 21605450))) (.lf 30234533 34315508)) (.spT (.spC (.spT (.lf 16219259 18453839) (.lf 19046469 21578651)) (.spT (.lf 16211332 18427439) (.lf 19037160 21550723))) (.lf 30234533 34279400)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩) (by decide +kernel) c4_B5_sub_87_p0 c4_B5_sub_87_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩) (by decide +kernel) c4_B5_sub_87_p2 c4_B5_sub_87_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩) (by decide +kernel) c4_B5_sub_87_p4 c4_B5_sub_87_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩) (by decide +kernel) c4_B5_sub_87_p6 c4_B5_sub_87_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩) (by decide +kernel) c4_B5_sub_87_p8 c4_B5_sub_87_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩) (by decide +kernel) c4_B5_sub_87_p10 c4_B5_sub_87_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩) (by decide +kernel) c4_B5_sub_87_p12 c4_B5_sub_87_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩) (by decide +kernel) c4_B5_sub_87_p14 c4_B5_sub_87_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 112661092 136403321) (.lf 132299265 160692639)) (.spT (.lf 113323156 136455709) (.lf 133076733 160627850))) (.spC (.spT (.lf 113838422 136419558) (.lf 133989131 160757428)) (.spT (.lf 114619666 136713070) (.lf 134908665 160954471)))) (.spC (.spC (.spT (.lf 115779884 136780042) (.lf 135961698 161210660)) (.spT (.lf 116209190 136976341) (.lf 137094712 161610547))) (.spC (.spT (.lf 117175602 137172679) (.lf 138234811 162011746)) (.spT (.lf 118210519 137495925) (.lf 139455727 162554376))))) = true) ∧
    (evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 211198462 257495825) (.lf 211198462 257495825)) (.lf 250309289 305406587)) (.spT (.spC (.lf 214728820 257925583) (.lf 214728820 257925583)) (.lf 254493417 306637213))) (.spC (.spT (.spC (.lf 218326061 259118100) (.lf 218326061 259118100)) (.lf 299187565 357162674)) (.spT (.spC (.lf 222412953 261269594) (.lf 222412953 261269594)) (.lf 263600537 310179850)))) = true) ∧
    (evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 403796593 497965821) (.lf 407778808 499558707)) (.lf 558807997 692120922)) (.spT (.spC (.spT (.lf 378950971 454381389) (.lf 419055933 503489506)) (.lf 424024976 506388115)) (.lf 581071263 700732895))) = true) ∧
    (evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 707925318 883821557) (.lf 779479060 978211600)) (.spT (.lf 734546440 894066049) (.lf 810534002 990633577))) (.spC (.lf 1079593165 1357139276) (.lf 1079593165 1357139276))) = true) ∧
    (evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1351563772 1728080681) (.lf 1605703968 2080411408)) (.spT (.lf 1945747752 2585961369) (.lf 2052155832 2745573489))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 4)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 4)) (B.ofRat 1 16)))) = true) ∧
    (evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16797827 19349329) (.lf 19458117 22465668)) (.spT (.lf 18864178 18864178) (.lf 19439096 22427627))) (.lf 30136267 34849998)) (.spT (.spC (.spT (.lf 18835089 18835089) (.lf 19419200 22398197)) (.spT (.lf 18806294 18806294) (.lf 19409714 22360250))) (.lf 30136267 34801548))) (.spC (.spT (.spC (.spT (.lf 18777791 18777791) (.lf 19380218 22333107)) (.spT (.lf 18749576 18749576) (.lf 19370764 22295292))) (.lf 30203644 34783337)) (.spT (.spC (.spT (.lf 18721646 18721646) (.lf 19351857 22259802)) (.spT (.lf 16622385 19133660) (.lf 19342412 22231468))) (.lf 30174163 34765124)))) (.spC (.spC (.spT (.spC (.spT (.lf 16614297 19032220) (.lf 19333000 22204040)) (.spT (.lf 16598072 18997558) (.lf 19314120 22166281))) (.lf 30207812 34665518)) (.spT (.spC (.spT (.lf 16580845 18972928) (.lf 19294074 22138362)) (.spT (.lf 16564669 18938369) (.lf 19275251 22100715))) (.lf 30193062 34650367))) (.spC (.spT (.spC (.spT (.lf 16563481 18920269) (.lf 19273869 22082388)) (.spT (.lf 16547353 18885813) (.lf 19255102 22044853))) (.lf 30226626 34599043)) (.spT (.spC (.spT (.lf 16539273 18860893) (.lf 19245700 22018391)) (.spT (.lf 16523153 18835834) (.lf 19226942 21990254))) (.lf 30211867 34547693))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16507061 18803228) (.lf 19208216 21954576)) (.spT (.lf 16424009 18776642) (.lf 19198842 21926452))) (.lf 30197173 34496532)) (.spT (.spC (.spT (.lf 16415989 18751758) (.lf 19189467 21900029)) (.spT (.lf 16399958 18726722) (.lf 19170727 21871920))) (.lf 30182428 34445232))) (.spC (.spT (.spC (.spT (.lf 16391943 18701468) (.lf 19161358 21845129)) (.spT (.lf 16383927 18674896) (.lf 19151988 21817019))) (.lf 30182428 34409071)) (.spT (.spC (.spT (.lf 16299973 18648895) (.lf 19141252 21789257)) (.spT (.lf 16284063 18623935) (.lf 19122569 21761231))) (.lf 30215889 34406012)))) (.spC (.spC (.spT (.spC (.spT (.lf 16276107 18599014) (.lf 19113227 21734778)) (.spT (.lf 16342781 18581872) (.lf 19103890 21716104))) (.lf 30201128 34354707)) (.spT (.spC (.spT (.lf 16258903 18545977) (.lf 19093024 21678426)) (.spT (.lf 16317550 18521092) (.lf 19074397 21650485))) (.lf 30249296 34366749))) (.spC (.spT (.spC (.spT (.lf 16235114 18421729) (.lf 19065088 21624068)) (.spT (.lf 16227186 18404674) (.lf 19055778 21605450))) (.lf 30234533 34315508)) (.spT (.spC (.spT (.lf 16219259 18453839) (.lf 19046469 21578651)) (.spT (.lf 16211332 18427439) (.lf 19037160 21550723))) (.lf 30234533 34279400)))))) = true) :=
  ⟨c4_B5_sub_81, c4_B5_sub_82, c4_B5_sub_83, c4_B5_sub_84, c4_B5_sub_85, c4_B5_bot_s1_3, c4_B5_sub_87⟩

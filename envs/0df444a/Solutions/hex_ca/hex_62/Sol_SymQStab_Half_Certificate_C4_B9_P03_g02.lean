-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B9_P03_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:39:01.242769+00:00
-- url     : https://prove2.me/submissions/084b70b3-e858-4f45-b1b5-ece465ee17b6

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
import Definitions.hex_f0.hex_c6.Def_YuHalf_Cert_Data_C4_B9_Base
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

private theorem c4_B9_sub_94_p0 :
    evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 68690918 81488305) (.lf 79931250 94602025)) (.spT (.lf 68489871 80902833) (.lf 79697305 93978172))) (.spC (.spT (.lf 68289282 80163284) (.lf 79463891 93200329)) (.spT (.lf 68089605 79659253) (.lf 79231541 92658178)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_94_p1 :
    evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 67857615 79046777) (.lf 78961588 92001413)) (.spT (.lf 67692189 78500872) (.lf 78769093 91423927))) (.spC (.spT (.lf 67800792 78230640) (.lf 78538474 90809067)) (.spT (.lf 67635424 77724959) (.lf 78346916 90272707)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_94_p2 :
    evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 67166766 77186514) (.lf 78157691 89703956)) (.spT (.lf 67188063 76867658) (.lf 78005188 89208322))) (.spC (.spT (.lf 67143451 76371034) (.lf 77777029 88675603)) (.spT (.lf 66860699 76014999) (.lf 77625120 88143924)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_94_p3 :
    evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 66731444 75587146) (.lf 77475056 87692623)) (.spT (.lf 66601237 75081668) (.lf 77323885 87163525))) (.spC (.spT (.lf 66471220 74651963) (.lf 77172935 86710234)) (.spT (.lf 66556888 74362135) (.lf 77097571 86258049)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_94 :
    evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 68690918 81488305) (.lf 79931250 94602025)) (.spT (.lf 68489871 80902833) (.lf 79697305 93978172))) (.spC (.spT (.lf 68289282 80163284) (.lf 79463891 93200329)) (.spT (.lf 68089605 79659253) (.lf 79231541 92658178)))) (.spC (.spC (.spT (.lf 67857615 79046777) (.lf 78961588 92001413)) (.spT (.lf 67692189 78500872) (.lf 78769093 91423927))) (.spC (.spT (.lf 67800792 78230640) (.lf 78538474 90809067)) (.spT (.lf 67635424 77724959) (.lf 78346916 90272707))))) (.spC (.spC (.spC (.spT (.lf 67166766 77186514) (.lf 78157691 89703956)) (.spT (.lf 67188063 76867658) (.lf 78005188 89208322))) (.spC (.spT (.lf 67143451 76371034) (.lf 77777029 88675603)) (.spT (.lf 66860699 76014999) (.lf 77625120 88143924)))) (.spC (.spC (.spT (.lf 66731444 75587146) (.lf 77475056 87692623)) (.spT (.lf 66601237 75081668) (.lf 77323885 87163525))) (.spC (.spT (.lf 66471220 74651963) (.lf 77172935 86710234)) (.spT (.lf 66556888 74362135) (.lf 77097571 86258049)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) c4_B9_sub_94_p0 c4_B9_sub_94_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) c4_B9_sub_94_p2 c4_B9_sub_94_p3))

private theorem c4_B9_sub_95_p0 :
    evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 124042423 146219760) (.lf 145664497 172393849)) (.spT (.lf 122751355 144524955) (.lf 144812658 169980305))) (.spC (.spT (.lf 122600070 142425042) (.lf 143970724 167732396)) (.spT (.lf 122002603 140443537) (.lf 143269112 165627561)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_95_p1 :
    evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 120853847 139037680) (.lf 142574124 163542608)) (.spT (.lf 120819683 137213422) (.lf 141879995 161599046))) (.spC (.spT (.lf 119796362 135508670) (.lf 141326584 159799177)) (.spT (.lf 119996180 133925209) (.lf 140912945 158144622)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_95 :
    evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 124042423 146219760) (.lf 145664497 172393849)) (.spT (.lf 122751355 144524955) (.lf 144812658 169980305))) (.spC (.spT (.lf 122600070 142425042) (.lf 143970724 167732396)) (.spT (.lf 122002603 140443537) (.lf 143269112 165627561)))) (.spC (.spC (.spT (.lf 120853847 139037680) (.lf 142574124 163542608)) (.spT (.lf 120819683 137213422) (.lf 141879995 161599046))) (.spC (.spT (.lf 119796362 135508670) (.lf 141326584 159799177)) (.spT (.lf 119996180 133925209) (.lf 140912945 158144622))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) c4_B9_sub_95_p0 c4_B9_sub_95_p1)

theorem c4_B9_sub_96 :
    evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 231881091 274210106) (.lf 275459672 325858795)) (.spT (.lf 229488498 266839773) (.lf 271986369 316774770))) (.spC (.spT (.lf 227708598 260885064) (.lf 269876857 309378562)) (.spT (.lf 225936547 254436766) (.lf 267776648 302552883)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_97 :
    evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 442301976 521873080) (.lf 441006170 515825982)) (.lf 608936675 721423274)) (.spT (.spC (.lf 436623735 497110854) (.spT (.lf 392523978 444518267) (.lf 434065393 491994170))) (.lf 598336230 687123035))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_98 :
    evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 771203493 917993342) (.lf 850983165 1014393779)) (.spT (.lf 759246850 872473061) (.lf 837789628 965742610))) (.spC (.lf 1150549593 1357397187) (.lf 1150549593 1357397187))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_99 :
    evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1438011690 1708575208) (.lf 1708407050 2040424059)) (.spT (.lf 1961180131 2359140384) (.lf 2205310438 2660234429))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_bot_s2_1 :
    (let xBot := (B.mul (SValPt (B.ofRat 3 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 3 8)) (B.ofRat 3 8)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B9_sub_101_p0 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16615234 18537420) (.lf 19290248 21513845)) (.spT (.lf 16615234 18518582) (.lf 19290248 21495007))) (.lf 29921533 33425136)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_101_p1 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩ ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16606130 18491458) (.lf 19279680 21466252)) (.spT (.lf 16606130 18472685) (.lf 19279680 21447479))) (.lf 29940385 33347190)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_101_p2 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩ ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16598018 18435678) (.lf 19270261 21409019)) (.spT (.lf 16619457 18419810) (.lf 19251497 21390255))) (.lf 29973793 33284153)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_101_p3 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩ ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16573760 18389616) (.lf 19242097 21358611)) (.spT (.lf 16611342 18399066) (.lf 19242097 21330479))) (.lf 29959158 33209192)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_101_p4 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16603227 18371537) (.lf 19232697 21301518)) (.spT (.lf 16603227 18352792) (.lf 19232697 21282773))) (.lf 29848546 33050334)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_101_p5 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩ ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16603195 18326356) (.lf 19232660 21256331)) (.spT (.lf 16587028 18310482) (.lf 19213933 21237604))) (.lf 29819425 32972711)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_101_p6 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩ ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16586997 18284460) (.lf 19213897 21211577)) (.spT (.lf 16586997 18256397) (.lf 19213897 21183514))) (.lf 29886122 32907172)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_101_p7 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16549470 18233947) (.lf 19213897 21161064)) (.spT (.lf 16570846 18208734) (.lf 19195188 21133001))) (.lf 29886122 32847304)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_101_p8 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16570723 18188744) (.lf 19195046 21112989)) (.spT (.lf 16562652 18162119) (.lf 19185696 21084940))) (.lf 29871344 32784101)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_101_p9 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩ ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16554569 18143976) (.lf 19176333 21065371)) (.spT (.lf 16525164 18114517) (.lf 19185678 21037335))) (.lf 29856765 32721441)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_101_p10 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩ ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16546493 18088524) (.lf 19166978 21008493)) (.spT (.lf 16546493 18069843) (.lf 19166978 20989812))) (.lf 29746553 32658878)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_101_p11 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩ ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16538418 18051709) (.lf 19157624 20970253)) (.spT (.lf 16538418 18033036) (.lf 19157624 20951581))) (.lf 29827637 32596279)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_101_p12 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16463587 18004482) (.lf 19157629 20923027)) (.spT (.lf 16463587 17985819) (.lf 19157629 20904364))) (.lf 29813115 32534062)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_101_p13 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩ ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16522298 17959784) (.lf 19138952 20875484)) (.spT (.lf 16455552 17939709) (.lf 19148279 20856830))) (.lf 29703057 32376016)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_101_p14 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩ ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16457291 17921957) (.lf 19150303 20839386)) (.spT (.lf 16515921 17962068) (.lf 19131565 20801910))) (.lf 29688553 32313514)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_101_p15 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16515921 17951813) (.lf 19131565 20791655)) (.spT (.lf 16515921 17933075) (.lf 19131565 20772917))) (.lf 29688553 32265783)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_101 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16615234 18537420) (.lf 19290248 21513845)) (.spT (.lf 16615234 18518582) (.lf 19290248 21495007))) (.lf 29921533 33425136)) (.spT (.spC (.spT (.lf 16606130 18491458) (.lf 19279680 21466252)) (.spT (.lf 16606130 18472685) (.lf 19279680 21447479))) (.lf 29940385 33347190))) (.spC (.spT (.spC (.spT (.lf 16598018 18435678) (.lf 19270261 21409019)) (.spT (.lf 16619457 18419810) (.lf 19251497 21390255))) (.lf 29973793 33284153)) (.spT (.spC (.spT (.lf 16573760 18389616) (.lf 19242097 21358611)) (.spT (.lf 16611342 18399066) (.lf 19242097 21330479))) (.lf 29959158 33209192)))) (.spC (.spC (.spT (.spC (.spT (.lf 16603227 18371537) (.lf 19232697 21301518)) (.spT (.lf 16603227 18352792) (.lf 19232697 21282773))) (.lf 29848546 33050334)) (.spT (.spC (.spT (.lf 16603195 18326356) (.lf 19232660 21256331)) (.spT (.lf 16587028 18310482) (.lf 19213933 21237604))) (.lf 29819425 32972711))) (.spC (.spT (.spC (.spT (.lf 16586997 18284460) (.lf 19213897 21211577)) (.spT (.lf 16586997 18256397) (.lf 19213897 21183514))) (.lf 29886122 32907172)) (.spT (.spC (.spT (.lf 16549470 18233947) (.lf 19213897 21161064)) (.spT (.lf 16570846 18208734) (.lf 19195188 21133001))) (.lf 29886122 32847304))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16570723 18188744) (.lf 19195046 21112989)) (.spT (.lf 16562652 18162119) (.lf 19185696 21084940))) (.lf 29871344 32784101)) (.spT (.spC (.spT (.lf 16554569 18143976) (.lf 19176333 21065371)) (.spT (.lf 16525164 18114517) (.lf 19185678 21037335))) (.lf 29856765 32721441))) (.spC (.spT (.spC (.spT (.lf 16546493 18088524) (.lf 19166978 21008493)) (.spT (.lf 16546493 18069843) (.lf 19166978 20989812))) (.lf 29746553 32658878)) (.spT (.spC (.spT (.lf 16538418 18051709) (.lf 19157624 20970253)) (.spT (.lf 16538418 18033036) (.lf 19157624 20951581))) (.lf 29827637 32596279)))) (.spC (.spC (.spT (.spC (.spT (.lf 16463587 18004482) (.lf 19157629 20923027)) (.spT (.lf 16463587 17985819) (.lf 19157629 20904364))) (.lf 29813115 32534062)) (.spT (.spC (.spT (.lf 16522298 17959784) (.lf 19138952 20875484)) (.spT (.lf 16455552 17939709) (.lf 19148279 20856830))) (.lf 29703057 32376016))) (.spC (.spT (.spC (.spT (.lf 16457291 17921957) (.lf 19150303 20839386)) (.spT (.lf 16515921 17962068) (.lf 19131565 20801910))) (.lf 29688553 32313514)) (.spT (.spC (.spT (.lf 16515921 17951813) (.lf 19131565 20791655)) (.spT (.lf 16515921 17933075) (.lf 19131565 20772917))) (.lf 29688553 32265783)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩) (by decide +kernel) c4_B9_sub_101_p0 c4_B9_sub_101_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩) (by decide +kernel) c4_B9_sub_101_p2 c4_B9_sub_101_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩) (by decide +kernel) c4_B9_sub_101_p4 c4_B9_sub_101_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩) (by decide +kernel) c4_B9_sub_101_p6 c4_B9_sub_101_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩) (by decide +kernel) c4_B9_sub_101_p8 c4_B9_sub_101_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩) (by decide +kernel) c4_B9_sub_101_p10 c4_B9_sub_101_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩) (by decide +kernel) c4_B9_sub_101_p12 c4_B9_sub_101_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩) (by decide +kernel) c4_B9_sub_101_p14 c4_B9_sub_101_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 68690918 81488305) (.lf 79931250 94602025)) (.spT (.lf 68489871 80902833) (.lf 79697305 93978172))) (.spC (.spT (.lf 68289282 80163284) (.lf 79463891 93200329)) (.spT (.lf 68089605 79659253) (.lf 79231541 92658178)))) (.spC (.spC (.spT (.lf 67857615 79046777) (.lf 78961588 92001413)) (.spT (.lf 67692189 78500872) (.lf 78769093 91423927))) (.spC (.spT (.lf 67800792 78230640) (.lf 78538474 90809067)) (.spT (.lf 67635424 77724959) (.lf 78346916 90272707))))) (.spC (.spC (.spC (.spT (.lf 67166766 77186514) (.lf 78157691 89703956)) (.spT (.lf 67188063 76867658) (.lf 78005188 89208322))) (.spC (.spT (.lf 67143451 76371034) (.lf 77777029 88675603)) (.spT (.lf 66860699 76014999) (.lf 77625120 88143924)))) (.spC (.spC (.spT (.lf 66731444 75587146) (.lf 77475056 87692623)) (.spT (.lf 66601237 75081668) (.lf 77323885 87163525))) (.spC (.spT (.lf 66471220 74651963) (.lf 77172935 86710234)) (.spT (.lf 66556888 74362135) (.lf 77097571 86258049)))))) = true) ∧
    (evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 124042423 146219760) (.lf 145664497 172393849)) (.spT (.lf 122751355 144524955) (.lf 144812658 169980305))) (.spC (.spT (.lf 122600070 142425042) (.lf 143970724 167732396)) (.spT (.lf 122002603 140443537) (.lf 143269112 165627561)))) (.spC (.spC (.spT (.lf 120853847 139037680) (.lf 142574124 163542608)) (.spT (.lf 120819683 137213422) (.lf 141879995 161599046))) (.spC (.spT (.lf 119796362 135508670) (.lf 141326584 159799177)) (.spT (.lf 119996180 133925209) (.lf 140912945 158144622))))) = true) ∧
    (evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 231881091 274210106) (.lf 275459672 325858795)) (.spT (.lf 229488498 266839773) (.lf 271986369 316774770))) (.spC (.spT (.lf 227708598 260885064) (.lf 269876857 309378562)) (.spT (.lf 225936547 254436766) (.lf 267776648 302552883)))) = true) ∧
    (evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 442301976 521873080) (.lf 441006170 515825982)) (.lf 608936675 721423274)) (.spT (.spC (.lf 436623735 497110854) (.spT (.lf 392523978 444518267) (.lf 434065393 491994170))) (.lf 598336230 687123035))) = true) ∧
    (evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 771203493 917993342) (.lf 850983165 1014393779)) (.spT (.lf 759246850 872473061) (.lf 837789628 965742610))) (.spC (.lf 1150549593 1357397187) (.lf 1150549593 1357397187))) = true) ∧
    (evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1438011690 1708575208) (.lf 1708407050 2040424059)) (.spT (.lf 1961180131 2359140384) (.lf 2205310438 2660234429))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 3 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 3 8)) (B.ofRat 3 8)))) = true) ∧
    (evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16615234 18537420) (.lf 19290248 21513845)) (.spT (.lf 16615234 18518582) (.lf 19290248 21495007))) (.lf 29921533 33425136)) (.spT (.spC (.spT (.lf 16606130 18491458) (.lf 19279680 21466252)) (.spT (.lf 16606130 18472685) (.lf 19279680 21447479))) (.lf 29940385 33347190))) (.spC (.spT (.spC (.spT (.lf 16598018 18435678) (.lf 19270261 21409019)) (.spT (.lf 16619457 18419810) (.lf 19251497 21390255))) (.lf 29973793 33284153)) (.spT (.spC (.spT (.lf 16573760 18389616) (.lf 19242097 21358611)) (.spT (.lf 16611342 18399066) (.lf 19242097 21330479))) (.lf 29959158 33209192)))) (.spC (.spC (.spT (.spC (.spT (.lf 16603227 18371537) (.lf 19232697 21301518)) (.spT (.lf 16603227 18352792) (.lf 19232697 21282773))) (.lf 29848546 33050334)) (.spT (.spC (.spT (.lf 16603195 18326356) (.lf 19232660 21256331)) (.spT (.lf 16587028 18310482) (.lf 19213933 21237604))) (.lf 29819425 32972711))) (.spC (.spT (.spC (.spT (.lf 16586997 18284460) (.lf 19213897 21211577)) (.spT (.lf 16586997 18256397) (.lf 19213897 21183514))) (.lf 29886122 32907172)) (.spT (.spC (.spT (.lf 16549470 18233947) (.lf 19213897 21161064)) (.spT (.lf 16570846 18208734) (.lf 19195188 21133001))) (.lf 29886122 32847304))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16570723 18188744) (.lf 19195046 21112989)) (.spT (.lf 16562652 18162119) (.lf 19185696 21084940))) (.lf 29871344 32784101)) (.spT (.spC (.spT (.lf 16554569 18143976) (.lf 19176333 21065371)) (.spT (.lf 16525164 18114517) (.lf 19185678 21037335))) (.lf 29856765 32721441))) (.spC (.spT (.spC (.spT (.lf 16546493 18088524) (.lf 19166978 21008493)) (.spT (.lf 16546493 18069843) (.lf 19166978 20989812))) (.lf 29746553 32658878)) (.spT (.spC (.spT (.lf 16538418 18051709) (.lf 19157624 20970253)) (.spT (.lf 16538418 18033036) (.lf 19157624 20951581))) (.lf 29827637 32596279)))) (.spC (.spC (.spT (.spC (.spT (.lf 16463587 18004482) (.lf 19157629 20923027)) (.spT (.lf 16463587 17985819) (.lf 19157629 20904364))) (.lf 29813115 32534062)) (.spT (.spC (.spT (.lf 16522298 17959784) (.lf 19138952 20875484)) (.spT (.lf 16455552 17939709) (.lf 19148279 20856830))) (.lf 29703057 32376016))) (.spC (.spT (.spC (.spT (.lf 16457291 17921957) (.lf 19150303 20839386)) (.spT (.lf 16515921 17962068) (.lf 19131565 20801910))) (.lf 29688553 32313514)) (.spT (.spC (.spT (.lf 16515921 17951813) (.lf 19131565 20791655)) (.spT (.lf 16515921 17933075) (.lf 19131565 20772917))) (.lf 29688553 32265783)))))) = true) :=
  ⟨c4_B9_sub_94, c4_B9_sub_95, c4_B9_sub_96, c4_B9_sub_97, c4_B9_sub_98, c4_B9_sub_99, c4_B9_bot_s2_1, c4_B9_sub_101⟩

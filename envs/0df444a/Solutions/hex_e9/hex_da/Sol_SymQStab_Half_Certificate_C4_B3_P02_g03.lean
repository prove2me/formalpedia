-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B3_P02_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:33:05.799204+00:00
-- url     : https://prove2.me/submissions/57d74456-dcf4-4da5-a2d9-817bbc012a18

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
import Definitions.hex_4b.hex_86.Def_YuHalf_Cert_Data_C4_B3_Base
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

theorem c4_B3_sub_54 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 649041714 910004234) (.lf 714643780 1016084170)) (.lf 730334561 1027495647)) (.spC (.lf 984946610 1476416891) (.lf 984946610 1476416891))) (.spT (.spC (.lf 766346549 1063355178) (.lf 776969175 1073219044)) (.lf 1052667914 1538684449))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_55 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1221004174 1940834501) (.lf 1335799438 2186078930)) (.lf 1384472292 2226639641)) (.spC (.lf 1816728347 3254030844) (.lf 1816728347 3254030844))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_bot_s1_0 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 16)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B3_sub_57_p0 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212695547511952301830812205056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 17894238 17894238) (.lf 18926956 22412647)) (.spT (.lf 17845351 17845351) (.lf 18880680 22347861))) (.lf 29569366 35093801)) (.spT (.spT (.lf 17772709 17772709) (.lf 18786492 22300747)) (.lf 29454198 34950948))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_57_p1 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423212695547511952301830812205056, 0, true⟩ ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17677116 17677116) (.lf 18731400 22150450)) (.spT (.lf 17582939 17582939) (.lf 18640294 22041123))) (.lf 29347312 34790015)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_57_p2 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17490146 17490146) (.lf 18548969 21929023)) (.spT (.lf 17398707 17398707) (.lf 18449535 21820550))) (.lf 29118141 34506044)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_57_p3 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩ ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17308593 17308593) (.lf 18347987 21713792)) (.spT (.lf 17219775 17219775) (.lf 18258833 21606807))) (.lf 28863710 34219551)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_57_p4 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17132225 17132225) (.lf 18187790 21539592)) (.spT (.lf 17045917 17045917) (.lf 18081738 21415866))) (.lf 28703110 34027573)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_57_p5 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩ ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16960824 16960824) (.lf 18011175 21341186)) (.spT (.lf 16876922 16876922) (.lf 17914718 21235960))) (.lf 28479740 33796378)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_57_p6 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16794185 16794185) (.lf 17819035 21126429)) (.spT (.lf 15114807 17936862) (.lf 17749498 21056891))) (.lf 28230901 33606163)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_57_p7 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15048567 17865675) (.lf 17671712 20972030)) (.spT (.lf 14960392 17763073) (.lf 17568167 20851228))) (.lf 28024836 33392223)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_57_p8 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14917275 17739722) (.lf 17517534 20818976)) (.spT (.lf 14844791 17652541) (.lf 17432415 20716833))) (.lf 27785676 33122375)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_57_p9 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩ ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14786747 17593049) (.lf 17364253 20645359)) (.spT (.lf 14700443 17492625) (.lf 17262905 20527120))) (.lf 27569340 32886748)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_57_p10 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14627777 17397140) (.lf 17217062 20490831)) (.spT (.lf 14530513 17293734) (.lf 17141988 20407415))) (.lf 27542941 32841847)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_57_p11 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14499713 17260360) (.lf 17066329 20326966)) (.spT (.lf 14403300 17157858) (.lf 16991912 20244280))) (.lf 27301807 32569850)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_57_p12 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14339963 17092088) (.lf 16917192 20164937)) (.spT (.lf 14289441 17028054) (.lf 16818836 20050188))) (.lf 27063224 32300834)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_57_p13 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩ ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14219804 16950238) (.lf 16736873 19957645)) (.spT (.lf 14145672 16877539) (.lf 16687982 19908755))) (.lf 26905114 32136719)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_57_p14 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14083514 16814213) (.lf 16614652 19832108)) (.spT (.lf 14014947 16731838) (.lf 16533763 19735041))) (.lf 26708640 31922245)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_57_p15 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13934712 16624312) (.lf 16477073 19681581)) (.spT (.lf 13898896 16606983) (.lf 16396854 19585318))) (.lf 26571299 31755426)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_57 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17894238 17894238) (.lf 18926956 22412647)) (.spT (.lf 17845351 17845351) (.lf 18880680 22347861))) (.lf 29569366 35093801)) (.spT (.spT (.lf 17772709 17772709) (.lf 18786492 22300747)) (.lf 29454198 34950948))) (.spT (.spC (.spT (.lf 17677116 17677116) (.lf 18731400 22150450)) (.spT (.lf 17582939 17582939) (.lf 18640294 22041123))) (.lf 29347312 34790015))) (.spC (.spT (.spC (.spT (.lf 17490146 17490146) (.lf 18548969 21929023)) (.spT (.lf 17398707 17398707) (.lf 18449535 21820550))) (.lf 29118141 34506044)) (.spT (.spC (.spT (.lf 17308593 17308593) (.lf 18347987 21713792)) (.spT (.lf 17219775 17219775) (.lf 18258833 21606807))) (.lf 28863710 34219551)))) (.spC (.spC (.spT (.spC (.spT (.lf 17132225 17132225) (.lf 18187790 21539592)) (.spT (.lf 17045917 17045917) (.lf 18081738 21415866))) (.lf 28703110 34027573)) (.spT (.spC (.spT (.lf 16960824 16960824) (.lf 18011175 21341186)) (.spT (.lf 16876922 16876922) (.lf 17914718 21235960))) (.lf 28479740 33796378))) (.spC (.spT (.spC (.spT (.lf 16794185 16794185) (.lf 17819035 21126429)) (.spT (.lf 15114807 17936862) (.lf 17749498 21056891))) (.lf 28230901 33606163)) (.spT (.spC (.spT (.lf 15048567 17865675) (.lf 17671712 20972030)) (.spT (.lf 14960392 17763073) (.lf 17568167 20851228))) (.lf 28024836 33392223))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14917275 17739722) (.lf 17517534 20818976)) (.spT (.lf 14844791 17652541) (.lf 17432415 20716833))) (.lf 27785676 33122375)) (.spT (.spC (.spT (.lf 14786747 17593049) (.lf 17364253 20645359)) (.spT (.lf 14700443 17492625) (.lf 17262905 20527120))) (.lf 27569340 32886748))) (.spC (.spT (.spC (.spT (.lf 14627777 17397140) (.lf 17217062 20490831)) (.spT (.lf 14530513 17293734) (.lf 17141988 20407415))) (.lf 27542941 32841847)) (.spT (.spC (.spT (.lf 14499713 17260360) (.lf 17066329 20326966)) (.spT (.lf 14403300 17157858) (.lf 16991912 20244280))) (.lf 27301807 32569850)))) (.spC (.spC (.spT (.spC (.spT (.lf 14339963 17092088) (.lf 16917192 20164937)) (.spT (.lf 14289441 17028054) (.lf 16818836 20050188))) (.lf 27063224 32300834)) (.spT (.spC (.spT (.lf 14219804 16950238) (.lf 16736873 19957645)) (.spT (.lf 14145672 16877539) (.lf 16687982 19908755))) (.lf 26905114 32136719))) (.spC (.spT (.spC (.spT (.lf 14083514 16814213) (.lf 16614652 19832108)) (.spT (.lf 14014947 16731838) (.lf 16533763 19735041))) (.lf 26708640 31922245)) (.spT (.spC (.spT (.lf 13934712 16624312) (.lf 16477073 19681581)) (.spT (.lf 13898896 16606983) (.lf 16396854 19585318))) (.lf 26571299 31755426)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212695547511952301830812205056, 0, true⟩) (by decide +kernel) c4_B3_sub_57_p0 c4_B3_sub_57_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩) (by decide +kernel) c4_B3_sub_57_p2 c4_B3_sub_57_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩) (by decide +kernel) c4_B3_sub_57_p4 c4_B3_sub_57_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩) (by decide +kernel) c4_B3_sub_57_p6 c4_B3_sub_57_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩) (by decide +kernel) c4_B3_sub_57_p8 c4_B3_sub_57_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩) (by decide +kernel) c4_B3_sub_57_p10 c4_B3_sub_57_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩) (by decide +kernel) c4_B3_sub_57_p12 c4_B3_sub_57_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩) (by decide +kernel) c4_B3_sub_57_p14 c4_B3_sub_57_p15))))

private theorem c4_B3_sub_58_p0 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13836110 16540763) (.lf 16322785 19505644)) (.spT (.lf 13757001 16431519) (.lf 16266939 19449798))) (.lf 26342051 31525572)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_58_p1 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩ ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13696771 16360047) (.lf 16195721 19365112)) (.spT (.lf 13634126 16299133) (.lf 16140283 19309674))) (.lf 26232526 31387976)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_58_p2 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13578904 16252283) (.lf 16093516 19269818)) (.spT (.lf 13512536 16172642) (.lf 16014858 19175428))) (.lf 26136433 31285295)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_58_p3 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13456955 16116215) (.lf 15948984 19106650)) (.spT (.lf 13402039 16047229) (.lf 15902304 19059970))) (.lf 25902027 31024640)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_58_p4 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13355326 15990743) (.lf 15828534 18974050)) (.spT (.lf 13285183 15921980) (.lf 15781934 18911917))) (.lf 25807000 30922722)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_58_p5 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩ ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13240154 15850347) (.lf 15728443 18830150)) (.spT (.lf 13170886 15782513) (.lf 15682543 18784250))) (.lf 25681357 30751879)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_58_p6 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13132386 15726304) (.lf 15636702 18719267)) (.spT (.lf 13124513 15689436) (.lf 15591069 18643213))) (.lf 25531562 30556248)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_58_p7 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13042963 15604912) (.lf 15530226 18577495)) (.spT (.lf 13004826 15553057) (.lf 15484816 18516948))) (.lf 25407139 30387064)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_58_p8 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12967418 15496530) (.lf 15440274 18451895)) (.spT (.lf 12929464 15444925) (.lf 15395083 18391640))) (.lf 25284623 30219581)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_58_p9 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩ ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12891634 15388611) (.lf 15350039 18326705)) (.spT (.lf 12853866 15337258) (.lf 15305068 18266744))) (.lf 25161404 30052034)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_58_p10 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12816464 15284822) (.lf 15260534 18205784)) (.spT (.lf 12778879 15233718) (.lf 15215781 18146114))) (.lf 25039142 29885749)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_58_p11 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12682275 15125287) (.lf 15171320 18088436)) (.spT (.lf 12645011 15074557) (.lf 15126742 18028999))) (.lf 24941523 29745154)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_58_p12 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12642378 15028269) (.lf 15088340 17975210)) (.spT (.lf 12576208 14978305) (.lf 15044436 17916671))) (.lf 24820392 29580499)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_58_p13 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩ ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12545415 14928946) (.lf 15007600 17860118)) (.spT (.lf 12502806 14873366) (.lf 14956628 17794583))) (.lf 24777224 29493860)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_58_p14 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12476262 14827252) (.lf 14924874 17742266)) (.spT (.lf 12439693 14784758) (.lf 14881128 17691229))) (.lf 24680626 29432236)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_58_p15 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12405508 14738603) (.lf 14840234 17637086)) (.spT (.lf 12375309 14687859) (.lf 14804108 17579286))) (.lf 24584405 29293485)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_58 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13836110 16540763) (.lf 16322785 19505644)) (.spT (.lf 13757001 16431519) (.lf 16266939 19449798))) (.lf 26342051 31525572)) (.spT (.spC (.spT (.lf 13696771 16360047) (.lf 16195721 19365112)) (.spT (.lf 13634126 16299133) (.lf 16140283 19309674))) (.lf 26232526 31387976))) (.spC (.spT (.spC (.spT (.lf 13578904 16252283) (.lf 16093516 19269818)) (.spT (.lf 13512536 16172642) (.lf 16014858 19175428))) (.lf 26136433 31285295)) (.spT (.spC (.spT (.lf 13456955 16116215) (.lf 15948984 19106650)) (.spT (.lf 13402039 16047229) (.lf 15902304 19059970))) (.lf 25902027 31024640)))) (.spC (.spC (.spT (.spC (.spT (.lf 13355326 15990743) (.lf 15828534 18974050)) (.spT (.lf 13285183 15921980) (.lf 15781934 18911917))) (.lf 25807000 30922722)) (.spT (.spC (.spT (.lf 13240154 15850347) (.lf 15728443 18830150)) (.spT (.lf 13170886 15782513) (.lf 15682543 18784250))) (.lf 25681357 30751879))) (.spC (.spT (.spC (.spT (.lf 13132386 15726304) (.lf 15636702 18719267)) (.spT (.lf 13124513 15689436) (.lf 15591069 18643213))) (.lf 25531562 30556248)) (.spT (.spC (.spT (.lf 13042963 15604912) (.lf 15530226 18577495)) (.spT (.lf 13004826 15553057) (.lf 15484816 18516948))) (.lf 25407139 30387064))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12967418 15496530) (.lf 15440274 18451895)) (.spT (.lf 12929464 15444925) (.lf 15395083 18391640))) (.lf 25284623 30219581)) (.spT (.spC (.spT (.lf 12891634 15388611) (.lf 15350039 18326705)) (.spT (.lf 12853866 15337258) (.lf 15305068 18266744))) (.lf 25161404 30052034))) (.spC (.spT (.spC (.spT (.lf 12816464 15284822) (.lf 15260534 18205784)) (.spT (.lf 12778879 15233718) (.lf 15215781 18146114))) (.lf 25039142 29885749)) (.spT (.spC (.spT (.lf 12682275 15125287) (.lf 15171320 18088436)) (.spT (.lf 12645011 15074557) (.lf 15126742 18028999))) (.lf 24941523 29745154)))) (.spC (.spC (.spT (.spC (.spT (.lf 12642378 15028269) (.lf 15088340 17975210)) (.spT (.lf 12576208 14978305) (.lf 15044436 17916671))) (.lf 24820392 29580499)) (.spT (.spC (.spT (.lf 12545415 14928946) (.lf 15007600 17860118)) (.spT (.lf 12502806 14873366) (.lf 14956628 17794583))) (.lf 24777224 29493860))) (.spC (.spT (.spC (.spT (.lf 12476262 14827252) (.lf 14924874 17742266)) (.spT (.lf 12439693 14784758) (.lf 14881128 17691229))) (.lf 24680626 29432236)) (.spT (.spC (.spT (.lf 12405508 14738603) (.lf 14840234 17637086)) (.spT (.lf 12375309 14687859) (.lf 14804108 17579286))) (.lf 24584405 29293485)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩) (by decide +kernel) c4_B3_sub_58_p0 c4_B3_sub_58_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩) (by decide +kernel) c4_B3_sub_58_p2 c4_B3_sub_58_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩) (by decide +kernel) c4_B3_sub_58_p4 c4_B3_sub_58_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩) (by decide +kernel) c4_B3_sub_58_p6 c4_B3_sub_58_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩) (by decide +kernel) c4_B3_sub_58_p8 c4_B3_sub_58_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩) (by decide +kernel) c4_B3_sub_58_p10 c4_B3_sub_58_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩) (by decide +kernel) c4_B3_sub_58_p12 c4_B3_sub_58_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩) (by decide +kernel) c4_B3_sub_58_p14 c4_B3_sub_58_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 649041714 910004234) (.lf 714643780 1016084170)) (.lf 730334561 1027495647)) (.spC (.lf 984946610 1476416891) (.lf 984946610 1476416891))) (.spT (.spC (.lf 766346549 1063355178) (.lf 776969175 1073219044)) (.lf 1052667914 1538684449))) = true) ∧
    (evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1221004174 1940834501) (.lf 1335799438 2186078930)) (.lf 1384472292 2226639641)) (.spC (.lf 1816728347 3254030844) (.lf 1816728347 3254030844))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 16)) (B.ofRat 1 16)))) = true) ∧
    (evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17894238 17894238) (.lf 18926956 22412647)) (.spT (.lf 17845351 17845351) (.lf 18880680 22347861))) (.lf 29569366 35093801)) (.spT (.spT (.lf 17772709 17772709) (.lf 18786492 22300747)) (.lf 29454198 34950948))) (.spT (.spC (.spT (.lf 17677116 17677116) (.lf 18731400 22150450)) (.spT (.lf 17582939 17582939) (.lf 18640294 22041123))) (.lf 29347312 34790015))) (.spC (.spT (.spC (.spT (.lf 17490146 17490146) (.lf 18548969 21929023)) (.spT (.lf 17398707 17398707) (.lf 18449535 21820550))) (.lf 29118141 34506044)) (.spT (.spC (.spT (.lf 17308593 17308593) (.lf 18347987 21713792)) (.spT (.lf 17219775 17219775) (.lf 18258833 21606807))) (.lf 28863710 34219551)))) (.spC (.spC (.spT (.spC (.spT (.lf 17132225 17132225) (.lf 18187790 21539592)) (.spT (.lf 17045917 17045917) (.lf 18081738 21415866))) (.lf 28703110 34027573)) (.spT (.spC (.spT (.lf 16960824 16960824) (.lf 18011175 21341186)) (.spT (.lf 16876922 16876922) (.lf 17914718 21235960))) (.lf 28479740 33796378))) (.spC (.spT (.spC (.spT (.lf 16794185 16794185) (.lf 17819035 21126429)) (.spT (.lf 15114807 17936862) (.lf 17749498 21056891))) (.lf 28230901 33606163)) (.spT (.spC (.spT (.lf 15048567 17865675) (.lf 17671712 20972030)) (.spT (.lf 14960392 17763073) (.lf 17568167 20851228))) (.lf 28024836 33392223))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14917275 17739722) (.lf 17517534 20818976)) (.spT (.lf 14844791 17652541) (.lf 17432415 20716833))) (.lf 27785676 33122375)) (.spT (.spC (.spT (.lf 14786747 17593049) (.lf 17364253 20645359)) (.spT (.lf 14700443 17492625) (.lf 17262905 20527120))) (.lf 27569340 32886748))) (.spC (.spT (.spC (.spT (.lf 14627777 17397140) (.lf 17217062 20490831)) (.spT (.lf 14530513 17293734) (.lf 17141988 20407415))) (.lf 27542941 32841847)) (.spT (.spC (.spT (.lf 14499713 17260360) (.lf 17066329 20326966)) (.spT (.lf 14403300 17157858) (.lf 16991912 20244280))) (.lf 27301807 32569850)))) (.spC (.spC (.spT (.spC (.spT (.lf 14339963 17092088) (.lf 16917192 20164937)) (.spT (.lf 14289441 17028054) (.lf 16818836 20050188))) (.lf 27063224 32300834)) (.spT (.spC (.spT (.lf 14219804 16950238) (.lf 16736873 19957645)) (.spT (.lf 14145672 16877539) (.lf 16687982 19908755))) (.lf 26905114 32136719))) (.spC (.spT (.spC (.spT (.lf 14083514 16814213) (.lf 16614652 19832108)) (.spT (.lf 14014947 16731838) (.lf 16533763 19735041))) (.lf 26708640 31922245)) (.spT (.spC (.spT (.lf 13934712 16624312) (.lf 16477073 19681581)) (.spT (.lf 13898896 16606983) (.lf 16396854 19585318))) (.lf 26571299 31755426)))))) = true) ∧
    (evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13836110 16540763) (.lf 16322785 19505644)) (.spT (.lf 13757001 16431519) (.lf 16266939 19449798))) (.lf 26342051 31525572)) (.spT (.spC (.spT (.lf 13696771 16360047) (.lf 16195721 19365112)) (.spT (.lf 13634126 16299133) (.lf 16140283 19309674))) (.lf 26232526 31387976))) (.spC (.spT (.spC (.spT (.lf 13578904 16252283) (.lf 16093516 19269818)) (.spT (.lf 13512536 16172642) (.lf 16014858 19175428))) (.lf 26136433 31285295)) (.spT (.spC (.spT (.lf 13456955 16116215) (.lf 15948984 19106650)) (.spT (.lf 13402039 16047229) (.lf 15902304 19059970))) (.lf 25902027 31024640)))) (.spC (.spC (.spT (.spC (.spT (.lf 13355326 15990743) (.lf 15828534 18974050)) (.spT (.lf 13285183 15921980) (.lf 15781934 18911917))) (.lf 25807000 30922722)) (.spT (.spC (.spT (.lf 13240154 15850347) (.lf 15728443 18830150)) (.spT (.lf 13170886 15782513) (.lf 15682543 18784250))) (.lf 25681357 30751879))) (.spC (.spT (.spC (.spT (.lf 13132386 15726304) (.lf 15636702 18719267)) (.spT (.lf 13124513 15689436) (.lf 15591069 18643213))) (.lf 25531562 30556248)) (.spT (.spC (.spT (.lf 13042963 15604912) (.lf 15530226 18577495)) (.spT (.lf 13004826 15553057) (.lf 15484816 18516948))) (.lf 25407139 30387064))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12967418 15496530) (.lf 15440274 18451895)) (.spT (.lf 12929464 15444925) (.lf 15395083 18391640))) (.lf 25284623 30219581)) (.spT (.spC (.spT (.lf 12891634 15388611) (.lf 15350039 18326705)) (.spT (.lf 12853866 15337258) (.lf 15305068 18266744))) (.lf 25161404 30052034))) (.spC (.spT (.spC (.spT (.lf 12816464 15284822) (.lf 15260534 18205784)) (.spT (.lf 12778879 15233718) (.lf 15215781 18146114))) (.lf 25039142 29885749)) (.spT (.spC (.spT (.lf 12682275 15125287) (.lf 15171320 18088436)) (.spT (.lf 12645011 15074557) (.lf 15126742 18028999))) (.lf 24941523 29745154)))) (.spC (.spC (.spT (.spC (.spT (.lf 12642378 15028269) (.lf 15088340 17975210)) (.spT (.lf 12576208 14978305) (.lf 15044436 17916671))) (.lf 24820392 29580499)) (.spT (.spC (.spT (.lf 12545415 14928946) (.lf 15007600 17860118)) (.spT (.lf 12502806 14873366) (.lf 14956628 17794583))) (.lf 24777224 29493860))) (.spC (.spT (.spC (.spT (.lf 12476262 14827252) (.lf 14924874 17742266)) (.spT (.lf 12439693 14784758) (.lf 14881128 17691229))) (.lf 24680626 29432236)) (.spT (.spC (.spT (.lf 12405508 14738603) (.lf 14840234 17637086)) (.spT (.lf 12375309 14687859) (.lf 14804108 17579286))) (.lf 24584405 29293485)))))) = true) :=
  ⟨c4_B3_sub_54, c4_B3_sub_55, c4_B3_bot_s1_0, c4_B3_sub_57, c4_B3_sub_58⟩

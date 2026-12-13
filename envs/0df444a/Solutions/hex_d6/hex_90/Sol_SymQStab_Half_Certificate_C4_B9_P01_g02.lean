-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B9_P01_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:16:06.896715+00:00
-- url     : https://prove2.me/submissions/76b4de3a-ac68-413a-aba8-03d801ac37eb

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

theorem c4_B9_sub_44 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 629138744 1191084637) (.lf 629138744 1191084637)) (.lf 745645918 1429924345)) (.spT (.lf 683064922 1225870351) (.lf 809558426 1472532683))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_45 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1235996553 2403624270) (.lf 1235996553 2403624270)) (.lf 1634886349 3313767186)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_bot_s1_0 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 16)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B9_sub_47_p0 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212695547511952301830812205056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 16261480 26523748) (.lf 16261480 26523748)) (.lf 20919291 34123334)) (.spT (.spT (.lf 13920227 22699995) (.lf 16198083 26369873)) (.lf 20837734 33939831))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_47_p1 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423212695547511952301830812205056, 0, true⟩ ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13823156 22490044) (.lf 16158575 26277210)) (.spT (.lf 13769317 22363191) (.lf 16095640 26135607))) (.lf 20726189 33696510)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_47_p2 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13708870 22237076) (.lf 16024980 25992931)) (.spT (.lf 13642063 22099190) (.lf 15946886 25836742))) (.lf 20574865 33373680)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_47_p3 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩ ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13537772 21988293) (.lf 15897567 25714285)) (.spT (.lf 13533853 21867470) (.lf 15820394 25575375))) (.lf 20434696 33063305)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_47_p4 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13474692 21759359) (.lf 15751238 25451055)) (.spT (.lf 13428815 21626367) (.lf 15697611 25305494))) (.lf 20285995 32746597)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_47_p5 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩ ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13376385 21520831) (.lf 15636322 25185594)) (.spT (.lf 13250479 21340864) (.lf 15560195 25048567))) (.lf 20157603 32460183)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_47_p6 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13179238 21244012) (.lf 15476537 24931780)) (.spT (.lf 13089409 21103381) (.lf 15371049 24766014))) (.lf 19951615 32147101)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_47_p7 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13031989 21042640) (.lf 15303620 24689205)) (.spT (.lf 12955779 20885208) (.lf 15214125 24569879))) (.lf 19747929 31865819)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_47_p8 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12879336 20770274) (.lf 15124358 24433205)) (.spT (.lf 12829026 20747658) (.lf 15065279 24396280))) (.lf 19554726 31606071)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_47_p9 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩ ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12728994 20615628) (.lf 14947809 24177411)) (.spT (.lf 12704133 20593504) (.lf 14918614 24206606))) (.lf 19326460 31244651)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_47_p10 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12630556 20489027) (.lf 14832213 24081203)) (.spT (.lf 12556404 20379499) (.lf 14745136 23950587))) (.lf 19214531 31209103)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_47_p11 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12445386 20268911) (.lf 14682114 23882088)) (.spT (.lf 12405817 20147539) (.lf 14568299 23675798))) (.lf 19027982 30938608)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_47_p12 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12344189 20058270) (.lf 14495929 23569003)) (.spT (.lf 12296157 19923869) (.lf 14439524 23533750))) (.lf 18859787 30704158)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_47_p13 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩ ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12168268 19811442) (.lf 14355191 23400240)) (.spT (.lf 12158940 19725911) (.lf 14278388 23295508))) (.lf 18676682 30466122)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_47_p14 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12105911 19637086) (.lf 14216116 23191115)) (.spT (.lf 12015145 19550487) (.lf 14174549 23094124))) (.lf 18531794 30229894)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_47_p15 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11974180 19459249) (.lf 14126222 22990804)) (.spT (.lf 11933273 19374795) (.lf 14077962 22894285))) (.lf 18441571 29995314)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_47 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.lf 16261480 26523748) (.lf 16261480 26523748)) (.lf 20919291 34123334)) (.spT (.spT (.lf 13920227 22699995) (.lf 16198083 26369873)) (.lf 20837734 33939831))) (.spT (.spC (.spT (.lf 13823156 22490044) (.lf 16158575 26277210)) (.spT (.lf 13769317 22363191) (.lf 16095640 26135607))) (.lf 20726189 33696510))) (.spC (.spT (.spC (.spT (.lf 13708870 22237076) (.lf 16024980 25992931)) (.spT (.lf 13642063 22099190) (.lf 15946886 25836742))) (.lf 20574865 33373680)) (.spT (.spC (.spT (.lf 13537772 21988293) (.lf 15897567 25714285)) (.spT (.lf 13533853 21867470) (.lf 15820394 25575375))) (.lf 20434696 33063305)))) (.spC (.spC (.spT (.spC (.spT (.lf 13474692 21759359) (.lf 15751238 25451055)) (.spT (.lf 13428815 21626367) (.lf 15697611 25305494))) (.lf 20285995 32746597)) (.spT (.spC (.spT (.lf 13376385 21520831) (.lf 15636322 25185594)) (.spT (.lf 13250479 21340864) (.lf 15560195 25048567))) (.lf 20157603 32460183))) (.spC (.spT (.spC (.spT (.lf 13179238 21244012) (.lf 15476537 24931780)) (.spT (.lf 13089409 21103381) (.lf 15371049 24766014))) (.lf 19951615 32147101)) (.spT (.spC (.spT (.lf 13031989 21042640) (.lf 15303620 24689205)) (.spT (.lf 12955779 20885208) (.lf 15214125 24569879))) (.lf 19747929 31865819))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12879336 20770274) (.lf 15124358 24433205)) (.spT (.lf 12829026 20747658) (.lf 15065279 24396280))) (.lf 19554726 31606071)) (.spT (.spC (.spT (.lf 12728994 20615628) (.lf 14947809 24177411)) (.spT (.lf 12704133 20593504) (.lf 14918614 24206606))) (.lf 19326460 31244651))) (.spC (.spT (.spC (.spT (.lf 12630556 20489027) (.lf 14832213 24081203)) (.spT (.lf 12556404 20379499) (.lf 14745136 23950587))) (.lf 19214531 31209103)) (.spT (.spC (.spT (.lf 12445386 20268911) (.lf 14682114 23882088)) (.spT (.lf 12405817 20147539) (.lf 14568299 23675798))) (.lf 19027982 30938608)))) (.spC (.spC (.spT (.spC (.spT (.lf 12344189 20058270) (.lf 14495929 23569003)) (.spT (.lf 12296157 19923869) (.lf 14439524 23533750))) (.lf 18859787 30704158)) (.spT (.spC (.spT (.lf 12168268 19811442) (.lf 14355191 23400240)) (.spT (.lf 12158940 19725911) (.lf 14278388 23295508))) (.lf 18676682 30466122))) (.spC (.spT (.spC (.spT (.lf 12105911 19637086) (.lf 14216116 23191115)) (.spT (.lf 12015145 19550487) (.lf 14174549 23094124))) (.lf 18531794 30229894)) (.spT (.spC (.spT (.lf 11974180 19459249) (.lf 14126222 22990804)) (.spT (.lf 11933273 19374795) (.lf 14077962 22894285))) (.lf 18441571 29995314)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212695547511952301830812205056, 0, true⟩) (by decide +kernel) c4_B9_sub_47_p0 c4_B9_sub_47_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩) (by decide +kernel) c4_B9_sub_47_p2 c4_B9_sub_47_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩) (by decide +kernel) c4_B9_sub_47_p4 c4_B9_sub_47_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩) (by decide +kernel) c4_B9_sub_47_p6 c4_B9_sub_47_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩) (by decide +kernel) c4_B9_sub_47_p8 c4_B9_sub_47_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩) (by decide +kernel) c4_B9_sub_47_p10 c4_B9_sub_47_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩) (by decide +kernel) c4_B9_sub_47_p12 c4_B9_sub_47_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩) (by decide +kernel) c4_B9_sub_47_p14 c4_B9_sub_47_p15))))

private theorem c4_B9_sub_48_p0 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11897166 19281931) (.lf 14035366 22790773)) (.spT (.lf 11856482 19197938) (.lf 13987370 22694781))) (.lf 18340862 29784458)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_48_p1 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩ ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11767358 19062423) (.lf 13946498 22603526)) (.spT (.lf 11759941 19017869) (.lf 13905519 22494248))) (.lf 18269358 29569945)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_48_p2 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11698698 18896999) (.lf 13865124 22417440)) (.spT (.lf 11675804 18815705) (.lf 13837990 22329257))) (.lf 18144989 29356786)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_48_p3 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11630285 18739175) (.lf 13784041 22239029)) (.spT (.lf 11596078 18654872) (.lf 13743500 22144433))) (.lf 18074248 29144563)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_48_p4 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11564877 18573489) (.lf 13706520 22053661)) (.spT (.lf 11536656 18495020) (.lf 13673073 21966699))) (.lf 17985419 28932014)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_48_p5 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩ ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11499867 18420960) (.lf 13629472 21881568)) (.spT (.lf 11466307 18351510) (.lf 13589697 21802019))) (.lf 17915301 28756718)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_48_p6 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11379871 18269958) (.lf 13549986 21710384)) (.spT (.lf 11346629 18200845) (.lf 13510405 21631221))) (.lf 17828163 28565287)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_48_p7 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11313441 18128806) (.lf 13470888 21549149)) (.spT (.lf 11285874 18051798) (.lf 13438064 21463807))) (.lf 17741366 28374333)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_48_p8 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11254027 17979082) (.lf 13400143 21381462)) (.spT (.lf 11226564 17908906) (.lf 13367444 21302983))) (.lf 17674033 28187283)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_48_p9 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩ ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11193738 17793002) (.lf 13328358 21229219)) (.spT (.lf 11171854 17721548) (.lf 13302301 21151047))) (.lf 17605129 28015022)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_48_p10 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11139198 17694577) (.lf 13263417 21062242)) (.spT (.lf 11106500 17587915) (.lf 13224484 20997352))) (.lf 17536492 27860523)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_48_p11 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11059135 17530377) (.lf 13198781 20933188)) (.spT (.lf 11026671 17449964) (.lf 13160037 20842786))) (.lf 17451032 27672509)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_48_p12 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10976543 17378011) (.lf 13130817 20763299)) (.spT (.lf 10970019 17323919) (.lf 13092423 20699309))) (.lf 17383091 27502377)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_48_p13 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩ ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10923092 17264091) (.lf 13066877 20632895)) (.spT (.lf 10891122 17197462) (.lf 13028632 20556406))) (.lf 17315321 27332951)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_48_p14 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10862886 17137435) (.lf 12994854 20487670)) (.spT (.lf 10841690 17080582) (.lf 12969499 20424281))) (.lf 17264609 27180947)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_48_p15 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10813489 17014593) (.lf 12935762 20349594)) (.spT (.lf 10792430 16907677) (.lf 12910571 20286616))) (.lf 17197300 27029503)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_48 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11897166 19281931) (.lf 14035366 22790773)) (.spT (.lf 11856482 19197938) (.lf 13987370 22694781))) (.lf 18340862 29784458)) (.spT (.spC (.spT (.lf 11767358 19062423) (.lf 13946498 22603526)) (.spT (.lf 11759941 19017869) (.lf 13905519 22494248))) (.lf 18269358 29569945))) (.spC (.spT (.spC (.spT (.lf 11698698 18896999) (.lf 13865124 22417440)) (.spT (.lf 11675804 18815705) (.lf 13837990 22329257))) (.lf 18144989 29356786)) (.spT (.spC (.spT (.lf 11630285 18739175) (.lf 13784041 22239029)) (.spT (.lf 11596078 18654872) (.lf 13743500 22144433))) (.lf 18074248 29144563)))) (.spC (.spC (.spT (.spC (.spT (.lf 11564877 18573489) (.lf 13706520 22053661)) (.spT (.lf 11536656 18495020) (.lf 13673073 21966699))) (.lf 17985419 28932014)) (.spT (.spC (.spT (.lf 11499867 18420960) (.lf 13629472 21881568)) (.spT (.lf 11466307 18351510) (.lf 13589697 21802019))) (.lf 17915301 28756718))) (.spC (.spT (.spC (.spT (.lf 11379871 18269958) (.lf 13549986 21710384)) (.spT (.lf 11346629 18200845) (.lf 13510405 21631221))) (.lf 17828163 28565287)) (.spT (.spC (.spT (.lf 11313441 18128806) (.lf 13470888 21549149)) (.spT (.lf 11285874 18051798) (.lf 13438064 21463807))) (.lf 17741366 28374333))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11254027 17979082) (.lf 13400143 21381462)) (.spT (.lf 11226564 17908906) (.lf 13367444 21302983))) (.lf 17674033 28187283)) (.spT (.spC (.spT (.lf 11193738 17793002) (.lf 13328358 21229219)) (.spT (.lf 11171854 17721548) (.lf 13302301 21151047))) (.lf 17605129 28015022))) (.spC (.spT (.spC (.spT (.lf 11139198 17694577) (.lf 13263417 21062242)) (.spT (.lf 11106500 17587915) (.lf 13224484 20997352))) (.lf 17536492 27860523)) (.spT (.spC (.spT (.lf 11059135 17530377) (.lf 13198781 20933188)) (.spT (.lf 11026671 17449964) (.lf 13160037 20842786))) (.lf 17451032 27672509)))) (.spC (.spC (.spT (.spC (.spT (.lf 10976543 17378011) (.lf 13130817 20763299)) (.spT (.lf 10970019 17323919) (.lf 13092423 20699309))) (.lf 17383091 27502377)) (.spT (.spC (.spT (.lf 10923092 17264091) (.lf 13066877 20632895)) (.spT (.lf 10891122 17197462) (.lf 13028632 20556406))) (.lf 17315321 27332951))) (.spC (.spT (.spC (.spT (.lf 10862886 17137435) (.lf 12994854 20487670)) (.spT (.lf 10841690 17080582) (.lf 12969499 20424281))) (.lf 17264609 27180947)) (.spT (.spC (.spT (.lf 10813489 17014593) (.lf 12935762 20349594)) (.spT (.lf 10792430 16907677) (.lf 12910571 20286616))) (.lf 17197300 27029503)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩) (by decide +kernel) c4_B9_sub_48_p0 c4_B9_sub_48_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩) (by decide +kernel) c4_B9_sub_48_p2 c4_B9_sub_48_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩) (by decide +kernel) c4_B9_sub_48_p4 c4_B9_sub_48_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩) (by decide +kernel) c4_B9_sub_48_p6 c4_B9_sub_48_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩) (by decide +kernel) c4_B9_sub_48_p8 c4_B9_sub_48_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩) (by decide +kernel) c4_B9_sub_48_p10 c4_B9_sub_48_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩) (by decide +kernel) c4_B9_sub_48_p12 c4_B9_sub_48_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩) (by decide +kernel) c4_B9_sub_48_p14 c4_B9_sub_48_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 629138744 1191084637) (.lf 629138744 1191084637)) (.lf 745645918 1429924345)) (.spT (.lf 683064922 1225870351) (.lf 809558426 1472532683))) = true) ∧
    (evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1235996553 2403624270) (.lf 1235996553 2403624270)) (.lf 1634886349 3313767186)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 16)) (B.ofRat 1 16)))) = true) ∧
    (evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.lf 16261480 26523748) (.lf 16261480 26523748)) (.lf 20919291 34123334)) (.spT (.spT (.lf 13920227 22699995) (.lf 16198083 26369873)) (.lf 20837734 33939831))) (.spT (.spC (.spT (.lf 13823156 22490044) (.lf 16158575 26277210)) (.spT (.lf 13769317 22363191) (.lf 16095640 26135607))) (.lf 20726189 33696510))) (.spC (.spT (.spC (.spT (.lf 13708870 22237076) (.lf 16024980 25992931)) (.spT (.lf 13642063 22099190) (.lf 15946886 25836742))) (.lf 20574865 33373680)) (.spT (.spC (.spT (.lf 13537772 21988293) (.lf 15897567 25714285)) (.spT (.lf 13533853 21867470) (.lf 15820394 25575375))) (.lf 20434696 33063305)))) (.spC (.spC (.spT (.spC (.spT (.lf 13474692 21759359) (.lf 15751238 25451055)) (.spT (.lf 13428815 21626367) (.lf 15697611 25305494))) (.lf 20285995 32746597)) (.spT (.spC (.spT (.lf 13376385 21520831) (.lf 15636322 25185594)) (.spT (.lf 13250479 21340864) (.lf 15560195 25048567))) (.lf 20157603 32460183))) (.spC (.spT (.spC (.spT (.lf 13179238 21244012) (.lf 15476537 24931780)) (.spT (.lf 13089409 21103381) (.lf 15371049 24766014))) (.lf 19951615 32147101)) (.spT (.spC (.spT (.lf 13031989 21042640) (.lf 15303620 24689205)) (.spT (.lf 12955779 20885208) (.lf 15214125 24569879))) (.lf 19747929 31865819))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12879336 20770274) (.lf 15124358 24433205)) (.spT (.lf 12829026 20747658) (.lf 15065279 24396280))) (.lf 19554726 31606071)) (.spT (.spC (.spT (.lf 12728994 20615628) (.lf 14947809 24177411)) (.spT (.lf 12704133 20593504) (.lf 14918614 24206606))) (.lf 19326460 31244651))) (.spC (.spT (.spC (.spT (.lf 12630556 20489027) (.lf 14832213 24081203)) (.spT (.lf 12556404 20379499) (.lf 14745136 23950587))) (.lf 19214531 31209103)) (.spT (.spC (.spT (.lf 12445386 20268911) (.lf 14682114 23882088)) (.spT (.lf 12405817 20147539) (.lf 14568299 23675798))) (.lf 19027982 30938608)))) (.spC (.spC (.spT (.spC (.spT (.lf 12344189 20058270) (.lf 14495929 23569003)) (.spT (.lf 12296157 19923869) (.lf 14439524 23533750))) (.lf 18859787 30704158)) (.spT (.spC (.spT (.lf 12168268 19811442) (.lf 14355191 23400240)) (.spT (.lf 12158940 19725911) (.lf 14278388 23295508))) (.lf 18676682 30466122))) (.spC (.spT (.spC (.spT (.lf 12105911 19637086) (.lf 14216116 23191115)) (.spT (.lf 12015145 19550487) (.lf 14174549 23094124))) (.lf 18531794 30229894)) (.spT (.spC (.spT (.lf 11974180 19459249) (.lf 14126222 22990804)) (.spT (.lf 11933273 19374795) (.lf 14077962 22894285))) (.lf 18441571 29995314)))))) = true) ∧
    (evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11897166 19281931) (.lf 14035366 22790773)) (.spT (.lf 11856482 19197938) (.lf 13987370 22694781))) (.lf 18340862 29784458)) (.spT (.spC (.spT (.lf 11767358 19062423) (.lf 13946498 22603526)) (.spT (.lf 11759941 19017869) (.lf 13905519 22494248))) (.lf 18269358 29569945))) (.spC (.spT (.spC (.spT (.lf 11698698 18896999) (.lf 13865124 22417440)) (.spT (.lf 11675804 18815705) (.lf 13837990 22329257))) (.lf 18144989 29356786)) (.spT (.spC (.spT (.lf 11630285 18739175) (.lf 13784041 22239029)) (.spT (.lf 11596078 18654872) (.lf 13743500 22144433))) (.lf 18074248 29144563)))) (.spC (.spC (.spT (.spC (.spT (.lf 11564877 18573489) (.lf 13706520 22053661)) (.spT (.lf 11536656 18495020) (.lf 13673073 21966699))) (.lf 17985419 28932014)) (.spT (.spC (.spT (.lf 11499867 18420960) (.lf 13629472 21881568)) (.spT (.lf 11466307 18351510) (.lf 13589697 21802019))) (.lf 17915301 28756718))) (.spC (.spT (.spC (.spT (.lf 11379871 18269958) (.lf 13549986 21710384)) (.spT (.lf 11346629 18200845) (.lf 13510405 21631221))) (.lf 17828163 28565287)) (.spT (.spC (.spT (.lf 11313441 18128806) (.lf 13470888 21549149)) (.spT (.lf 11285874 18051798) (.lf 13438064 21463807))) (.lf 17741366 28374333))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11254027 17979082) (.lf 13400143 21381462)) (.spT (.lf 11226564 17908906) (.lf 13367444 21302983))) (.lf 17674033 28187283)) (.spT (.spC (.spT (.lf 11193738 17793002) (.lf 13328358 21229219)) (.spT (.lf 11171854 17721548) (.lf 13302301 21151047))) (.lf 17605129 28015022))) (.spC (.spT (.spC (.spT (.lf 11139198 17694577) (.lf 13263417 21062242)) (.spT (.lf 11106500 17587915) (.lf 13224484 20997352))) (.lf 17536492 27860523)) (.spT (.spC (.spT (.lf 11059135 17530377) (.lf 13198781 20933188)) (.spT (.lf 11026671 17449964) (.lf 13160037 20842786))) (.lf 17451032 27672509)))) (.spC (.spC (.spT (.spC (.spT (.lf 10976543 17378011) (.lf 13130817 20763299)) (.spT (.lf 10970019 17323919) (.lf 13092423 20699309))) (.lf 17383091 27502377)) (.spT (.spC (.spT (.lf 10923092 17264091) (.lf 13066877 20632895)) (.spT (.lf 10891122 17197462) (.lf 13028632 20556406))) (.lf 17315321 27332951))) (.spC (.spT (.spC (.spT (.lf 10862886 17137435) (.lf 12994854 20487670)) (.spT (.lf 10841690 17080582) (.lf 12969499 20424281))) (.lf 17264609 27180947)) (.spT (.spC (.spT (.lf 10813489 17014593) (.lf 12935762 20349594)) (.spT (.lf 10792430 16907677) (.lf 12910571 20286616))) (.lf 17197300 27029503)))))) = true) :=
  ⟨c4_B9_sub_44, c4_B9_sub_45, c4_B9_bot_s1_0, c4_B9_sub_47, c4_B9_sub_48⟩

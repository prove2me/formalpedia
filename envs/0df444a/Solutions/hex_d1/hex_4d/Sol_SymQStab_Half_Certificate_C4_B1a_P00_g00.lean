-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1a_P00_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:24:59.652693+00:00
-- url     : https://prove2.me/submissions/9201e8be-dee4-4f29-8e40-946bfcc65ecd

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
import Definitions.hex_eb.hex_86.Def_YuHalf_Cert_Data_C4_B1a_Base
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

theorem c4_B1a_bot_s0_0 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 512)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 512)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B1a_sub_1_p0 :
    evalC4Tree fn4_B1a_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207898529859721453265578098688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 16912263 18521307) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_1_p1 :
    evalC4Tree fn4_B1a_s0_0 ⟨6277101735386680763835789423207898529859721453265578098688, 0, true⟩ ⟨6277101735386680763835789423207937215485949121399168696320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 16207499 17745577) (.spC (.lf 15922602 17429024) (.spC (.lf 15767108 17273530) (.spC (.spT (.lf 12355583 12355583) (.lf 15736192 17227157)) (.spT (.lf 12281888 12281888) (.lf 15659505 17150470)))))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_1_p2 :
    evalC4Tree fn4_B1a_s0_0 ⟨6277101735386680763835789423207937215485949121399168696320, 0, true⟩ ⟨6277101735386680763835789423207946886892506038432566345728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 12209504 12209504) (.lf 15598305 17074857)) (.spT (.lf 12138394 12138394) (.lf 15522290 16998842))) (.spC (.spT (.lf 12068527 12068527) (.lf 15469360 16930709)) (.spT (.lf 11999870 11999870) (.lf 15394047 16855396)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_1_p3 :
    evalC4Tree fn4_B1a_s0_0 ⟨6277101735386680763835789423207946886892506038432566345728, 0, true⟩ ⟨6277101735386680763835789423207956558299062955465963995136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11932391 11932391) (.lf 15326242 16787517)) (.spT (.lf 11866061 11866061) (.lf 15266491 16712827))) (.spC (.spT (.lf 11800851 11800851) (.lf 15207088 16645970)) (.spT (.lf 11736731 11736731) (.lf 15147801 16579272)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_1_p4 :
    evalC4Tree fn4_B1a_s0_0 ⟨6277101735386680763835789423207956558299062955465963995136, 0, true⟩ ⟨6277101735386680763835789423207966229705619872499361644544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11673676 11673676) (.lf 15081944 16513450)) (.spT (.lf 11611659 11611659) (.lf 15030495 16447301))) (.spC (.spT (.lf 11550655 11550655) (.lf 14971856 16388631)) (.spT (.lf 11490638 11490638) (.lf 14913487 16322965)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_1_p5 :
    evalC4Tree fn4_B1a_s0_0 ⟨6277101735386680763835789423207966229705619872499361644544, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11431586 11431586) (.lf 14855567 16257876)) (.spT (.lf 11373474 11373474) (.lf 14797650 16199960))) (.spC (.spT (.lf 11316282 11316282) (.lf 14747185 16135072)) (.spT (.lf 11259986 11259986) (.lf 14689691 16077578)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_1_p6 :
    evalC4Tree fn4_B1a_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.lf 32577477 35850253) (.spC (.lf 31304919 34450439) (.spC (.lf 30815780 33900158) (.spC (.lf 30575032 33629316) (.lf 30575032 33629316))))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_1_p7 :
    evalC4Tree fn4_B1a_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.lf 55925824 61995962) (.spC (.lf 54615062 60575971) (.spC (.lf 54188382 60042620) (.spC (.lf 53923791 59778029) (.lf 53923791 59778029))))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_1_p8 :
    evalC4Tree fn4_B1a_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.lf 102168462 114866769) (.spC (.lf 100971176 113469935) (.spC (.lf 100478152 112878307) (.lf 100478152 112878307)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_1_p9 :
    evalC4Tree fn4_B1a_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.lf 192770727 223027129) (.spC (.lf 191641211 221521108) (.lf 191641211 221521108))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_1_p10 :
    evalC4Tree fn4_B1a_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.lf 367036475 449698785) (.lf 367036475 449698785)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_1_p11 :
    evalC4Tree fn4_B1a_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.lf 690305030 946726377) (.lf 690305030 946726377)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_1_p12 :
    evalC4Tree fn4_B1a_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.lf 1255866574 2142589199) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_1 :
    evalC4Tree fn4_B1a_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spT (.spT (.spT (.spT (.spT (.spC (.lf 16912263 18521307) (.spC (.spC (.lf 16207499 17745577) (.spC (.lf 15922602 17429024) (.spC (.lf 15767108 17273530) (.spC (.spT (.lf 12355583 12355583) (.lf 15736192 17227157)) (.spT (.lf 12281888 12281888) (.lf 15659505 17150470)))))) (.spC (.spC (.spC (.spC (.spT (.lf 12209504 12209504) (.lf 15598305 17074857)) (.spT (.lf 12138394 12138394) (.lf 15522290 16998842))) (.spC (.spT (.lf 12068527 12068527) (.lf 15469360 16930709)) (.spT (.lf 11999870 11999870) (.lf 15394047 16855396)))) (.spC (.spC (.spT (.lf 11932391 11932391) (.lf 15326242 16787517)) (.spT (.lf 11866061 11866061) (.lf 15266491 16712827))) (.spC (.spT (.lf 11800851 11800851) (.lf 15207088 16645970)) (.spT (.lf 11736731 11736731) (.lf 15147801 16579272))))) (.spC (.spC (.spC (.spT (.lf 11673676 11673676) (.lf 15081944 16513450)) (.spT (.lf 11611659 11611659) (.lf 15030495 16447301))) (.spC (.spT (.lf 11550655 11550655) (.lf 14971856 16388631)) (.spT (.lf 11490638 11490638) (.lf 14913487 16322965)))) (.spC (.spC (.spT (.lf 11431586 11431586) (.lf 14855567 16257876)) (.spT (.lf 11373474 11373474) (.lf 14797650 16199960))) (.spC (.spT (.lf 11316282 11316282) (.lf 14747185 16135072)) (.spT (.lf 11259986 11259986) (.lf 14689691 16077578)))))))) (.spC (.lf 32577477 35850253) (.spC (.lf 31304919 34450439) (.spC (.lf 30815780 33900158) (.spC (.lf 30575032 33629316) (.lf 30575032 33629316)))))) (.spC (.lf 55925824 61995962) (.spC (.lf 54615062 60575971) (.spC (.lf 54188382 60042620) (.spC (.lf 53923791 59778029) (.lf 53923791 59778029)))))) (.spC (.lf 102168462 114866769) (.spC (.lf 100971176 113469935) (.spC (.lf 100478152 112878307) (.lf 100478152 112878307))))) (.spC (.lf 192770727 223027129) (.spC (.lf 191641211 221521108) (.lf 191641211 221521108)))) (.spC (.lf 367036475 449698785) (.lf 367036475 449698785))) (.spC (.lf 690305030 946726377) (.lf 690305030 946726377))) (.lf 1255866574 2142589199)) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207898529859721453265578098688, 0, true⟩) (by decide +kernel) c4_B1a_sub_1_p0 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207937215485949121399168696320, 0, true⟩) (by decide +kernel) c4_B1a_sub_1_p1 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207956558299062955465963995136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207946886892506038432566345728, 0, true⟩) (by decide +kernel) c4_B1a_sub_1_p2 c4_B1a_sub_1_p3) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207966229705619872499361644544, 0, true⟩) (by decide +kernel) c4_B1a_sub_1_p4 c4_B1a_sub_1_p5)))) c4_B1a_sub_1_p6) c4_B1a_sub_1_p7) c4_B1a_sub_1_p8) c4_B1a_sub_1_p9) c4_B1a_sub_1_p10) c4_B1a_sub_1_p11) c4_B1a_sub_1_p12)

theorem c4_B1a_bot_s0_1 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 256)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 256)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B1a_sub_3_p0 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207985572518733706566156943360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spC (.lf 17443772 19099749) (.lf 17443772 19099749)) (.lf 17384353 19031842)) (.spC (.lf 25203153 27682429) (.lf 25203153 27682429))) (.spT (.lf 18001445 18001445) (.lf 21086615 23129284))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_3_p1 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423207985572518733706566156943360, 0, true⟩ ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 17794020 17794020) (.lf 20902990 22904711)) (.spT (.lf 17593218 17593218) (.lf 20720165 22701572))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_3_p2 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩ ⟨6277101735386680763835789423208004915331847540632952242176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 17398726 17398726) (.lf 20538043 22499367)) (.spT (.lf 16382158 18005423) (.lf 20358410 22299775))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_3_p3 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208004915331847540632952242176, 0, true⟩ ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 16254230 17761815) (.lf 20199432 22101536)) (.spT (.spC (.lf 16112203 17623235) (.lf 16112203 17623235)) (.lf 20022932 21925036))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_3_p4 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423208024258144961374699747540992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 15896146 17391485) (.lf 15896146 17391485)) (.lf 19850797 21733847)) (.spT (.spC (.lf 15780172 17249375) (.lf 15780172 17249375)) (.lf 19705971 21560056))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_3_p5 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208024258144961374699747540992, 0, true⟩ ⟨6277101735386680763835789423208033929551518291733145190400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 15657396 17110507) (.spT (.lf 14248846 14248846) (.lf 15580944 17034055))) (.lf 19552651 21387650)) (.spT (.spC (.lf 15459765 16896829) (.spT (.lf 14091688 14091688) (.lf 15444668 16866634))) (.lf 19400490 21216469))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_3_p6 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208033929551518291733145190400, 0, true⟩ ⟨6277101735386680763835789423208038765254796750249844015104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14014743 14014743) (.lf 15362400 16785076)) (.spT (.lf 13938858 13938858) (.lf 15287461 16702644))) (.lf 19259498 21065830)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_3_p7 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208038765254796750249844015104, 0, true⟩ ⟨6277101735386680763835789423208043600958075208766542839808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13864011 13864011) (.lf 15213135 16626840)) (.spT (.lf 13790180 13790180) (.lf 15153593 16552412))) (.lf 19128353 20915951)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_3_p8 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208043600958075208766542839808, 0, true⟩ ⟨6277101735386680763835789423208048436661353667283241664512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13717345 13717345) (.lf 15087235 16470414)) (.spT (.lf 13645486 13645486) (.lf 15020739 16396529))) (.lf 18988632 20757749)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_3_p9 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208048436661353667283241664512, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13574583 13574583) (.lf 14953854 16322627)) (.spT (.lf 13504617 13504617) (.lf 14888458 16249965))) (.lf 18859332 20609977)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_3 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spC (.lf 17443772 19099749) (.lf 17443772 19099749)) (.lf 17384353 19031842)) (.spC (.lf 25203153 27682429) (.lf 25203153 27682429))) (.spT (.lf 18001445 18001445) (.lf 21086615 23129284))) (.spC (.spT (.lf 17794020 17794020) (.lf 20902990 22904711)) (.spT (.lf 17593218 17593218) (.lf 20720165 22701572)))) (.spC (.spC (.spT (.lf 17398726 17398726) (.lf 20538043 22499367)) (.spT (.lf 16382158 18005423) (.lf 20358410 22299775))) (.spC (.spT (.lf 16254230 17761815) (.lf 20199432 22101536)) (.spT (.spC (.lf 16112203 17623235) (.lf 16112203 17623235)) (.lf 20022932 21925036))))) (.spC (.spC (.spC (.spT (.spC (.lf 15896146 17391485) (.lf 15896146 17391485)) (.lf 19850797 21733847)) (.spT (.spC (.lf 15780172 17249375) (.lf 15780172 17249375)) (.lf 19705971 21560056))) (.spC (.spT (.spC (.lf 15657396 17110507) (.spT (.lf 14248846 14248846) (.lf 15580944 17034055))) (.lf 19552651 21387650)) (.spT (.spC (.lf 15459765 16896829) (.spT (.lf 14091688 14091688) (.lf 15444668 16866634))) (.lf 19400490 21216469)))) (.spC (.spC (.spT (.spC (.spT (.lf 14014743 14014743) (.lf 15362400 16785076)) (.spT (.lf 13938858 13938858) (.lf 15287461 16702644))) (.lf 19259498 21065830)) (.spT (.spC (.spT (.lf 13864011 13864011) (.lf 15213135 16626840)) (.spT (.lf 13790180 13790180) (.lf 15153593 16552412))) (.lf 19128353 20915951))) (.spC (.spT (.spC (.spT (.lf 13717345 13717345) (.lf 15087235 16470414)) (.spT (.lf 13645486 13645486) (.lf 15020739 16396529))) (.lf 18988632 20757749)) (.spT (.spC (.spT (.lf 13574583 13574583) (.lf 14953854 16322627)) (.spT (.lf 13504617 13504617) (.lf 14888458 16249965))) (.lf 18859332 20609977)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207985572518733706566156943360, 0, true⟩) (by decide +kernel) c4_B1a_sub_3_p0 c4_B1a_sub_3_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208004915331847540632952242176, 0, true⟩) (by decide +kernel) c4_B1a_sub_3_p2 c4_B1a_sub_3_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208033929551518291733145190400, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208024258144961374699747540992, 0, true⟩) (by decide +kernel) c4_B1a_sub_3_p4 c4_B1a_sub_3_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208043600958075208766542839808, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208038765254796750249844015104, 0, true⟩) (by decide +kernel) c4_B1a_sub_3_p6 c4_B1a_sub_3_p7) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208048436661353667283241664512, 0, true⟩) (by decide +kernel) c4_B1a_sub_3_p8 c4_B1a_sub_3_p9))))

private theorem c4_B1a_sub_4_p0 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208058108067910584316639313920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13435569 13435569) (.lf 14820763 16172612)) (.spT (.lf 13367422 13367422) (.lf 14763039 16114888))) (.lf 18727883 20460942)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_4_p1 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208058108067910584316639313920, 0, true⟩ ⟨6277101735386680763835789423208062943771189042833338138624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13300158 13300158) (.lf 14705462 16050795)) (.spT (.lf 13233759 13233759) (.lf 14633798 15964798))) (.lf 18600296 20324242)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_4_p2 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208062943771189042833338138624, 0, true⟩ ⟨6277101735386680763835789423208067779474467501350036963328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13168210 13168210) (.lf 14569796 15894184)) (.spT (.lf 13103494 13103494) (.lf 14512828 15837215))) (.lf 18482742 20197593)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_4_p3 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208067779474467501350036963328, 0, true⟩ ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13039594 13039594) (.lf 14448157 15763224)) (.spT (.lf 12976496 12976496) (.lf 14391829 15692814))) (.lf 18365763 20053618)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_4_p4 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩ ⟨6277101735386680763835789423208077450881024418383434612736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12914185 12914185) (.lf 14329022 15629416)) (.spT (.lf 12852645 12852645) (.lf 14273049 15566447))) (.lf 18249898 19929049)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_4_p5 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208077450881024418383434612736, 0, true⟩ ⟨6277101735386680763835789423208082286584302876900133437440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12791864 12791864) (.lf 14215962 15509140)) (.spT (.lf 12731825 12731825) (.lf 14160593 15439928))) (.lf 18143278 19804658)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_4_p6 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208082286584302876900133437440, 0, true⟩ ⟨6277101735386680763835789423208087122287581335416832262144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12672517 12672517) (.lf 14098564 15378316)) (.spT (.lf 12613925 12613925) (.lf 14057300 15316420))) (.lf 18028556 19681060)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_4_p7 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208087122287581335416832262144, 0, true⟩ ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12556037 12556037) (.lf 13993820 15256157)) (.spT (.lf 12498840 12498840) (.lf 13939369 15194900))) (.lf 17932053 19558238)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_4_p8 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423208096793694138252450229911552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12442322 12442322) (.lf 13884699 15137434)) (.spT (.lf 12386471 12386471) (.lf 13837381 15083355))) (.lf 17809548 19437164)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_4_p9 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208096793694138252450229911552, 0, true⟩ ⟨6277101735386680763835789423208101629397416710966928736256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12331275 12331275) (.lf 13783401 15025370)) (.spT (.lf 12276721 12276721) (.lf 13736313 14964828))) (.lf 17722756 19333014)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_4_p10 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208101629397416710966928736256, 0, true⟩ ⟨6277101735386680763835789423208106465100695169483627560960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12222801 12222801) (.lf 13680592 14909506)) (.spT (.lf 12169501 12169501) (.lf 13634015 14856274))) (.lf 17619214 19212215)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_4_p11 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208106465100695169483627560960, 0, true⟩ ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12116812 12116812) (.lf 13580880 14794410)) (.spT (.lf 12064723 12064723) (.lf 13534529 14741437))) (.lf 17533434 19109279)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_4_p12 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩ ⟨6277101735386680763835789423208116136507252086517025210368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12013224 12013224) (.lf 13482188 14689146)) (.spT (.lf 11962305 11962305) (.lf 13442690 14636481))) (.lf 17431516 19007526)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_4_p13 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208116136507252086517025210368, 0, true⟩ ⟨6277101735386680763835789423208120972210530545033724035072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11911956 11911956) (.lf 13390333 14586357)) (.spT (.lf 11862167 11862167) (.lf 13337976 14534000))) (.lf 17329677 18905687)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_4_p14 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208120972210530545033724035072, 0, true⟩ ⟨6277101735386680763835789423208125807913809003550422859776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11812930 11812930) (.lf 13296759 14477626)) (.spT (.lf 11764234 11764234) (.lf 13251400 14432267))) (.lf 17245355 18804490)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_4_p15 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208125807913809003550422859776, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11716072 11716072) (.lf 13206192 14382827)) (.spT (.lf 11668434 11668434) (.lf 13167539 14337732))) (.lf 22086399 22086399)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_4 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13435569 13435569) (.lf 14820763 16172612)) (.spT (.lf 13367422 13367422) (.lf 14763039 16114888))) (.lf 18727883 20460942)) (.spT (.spC (.spT (.lf 13300158 13300158) (.lf 14705462 16050795)) (.spT (.lf 13233759 13233759) (.lf 14633798 15964798))) (.lf 18600296 20324242))) (.spC (.spT (.spC (.spT (.lf 13168210 13168210) (.lf 14569796 15894184)) (.spT (.lf 13103494 13103494) (.lf 14512828 15837215))) (.lf 18482742 20197593)) (.spT (.spC (.spT (.lf 13039594 13039594) (.lf 14448157 15763224)) (.spT (.lf 12976496 12976496) (.lf 14391829 15692814))) (.lf 18365763 20053618)))) (.spC (.spC (.spT (.spC (.spT (.lf 12914185 12914185) (.lf 14329022 15629416)) (.spT (.lf 12852645 12852645) (.lf 14273049 15566447))) (.lf 18249898 19929049)) (.spT (.spC (.spT (.lf 12791864 12791864) (.lf 14215962 15509140)) (.spT (.lf 12731825 12731825) (.lf 14160593 15439928))) (.lf 18143278 19804658))) (.spC (.spT (.spC (.spT (.lf 12672517 12672517) (.lf 14098564 15378316)) (.spT (.lf 12613925 12613925) (.lf 14057300 15316420))) (.lf 18028556 19681060)) (.spT (.spC (.spT (.lf 12556037 12556037) (.lf 13993820 15256157)) (.spT (.lf 12498840 12498840) (.lf 13939369 15194900))) (.lf 17932053 19558238))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12442322 12442322) (.lf 13884699 15137434)) (.spT (.lf 12386471 12386471) (.lf 13837381 15083355))) (.lf 17809548 19437164)) (.spT (.spC (.spT (.lf 12331275 12331275) (.lf 13783401 15025370)) (.spT (.lf 12276721 12276721) (.lf 13736313 14964828))) (.lf 17722756 19333014))) (.spC (.spT (.spC (.spT (.lf 12222801 12222801) (.lf 13680592 14909506)) (.spT (.lf 12169501 12169501) (.lf 13634015 14856274))) (.lf 17619214 19212215)) (.spT (.spC (.spT (.lf 12116812 12116812) (.lf 13580880 14794410)) (.spT (.lf 12064723 12064723) (.lf 13534529 14741437))) (.lf 17533434 19109279)))) (.spC (.spC (.spT (.spC (.spT (.lf 12013224 12013224) (.lf 13482188 14689146)) (.spT (.lf 11962305 11962305) (.lf 13442690 14636481))) (.lf 17431516 19007526)) (.spT (.spC (.spT (.lf 11911956 11911956) (.lf 13390333 14586357)) (.spT (.lf 11862167 11862167) (.lf 13337976 14534000))) (.lf 17329677 18905687))) (.spC (.spT (.spC (.spT (.lf 11812930 11812930) (.lf 13296759 14477626)) (.spT (.lf 11764234 11764234) (.lf 13251400 14432267))) (.lf 17245355 18804490)) (.spT (.spC (.spT (.lf 11716072 11716072) (.lf 13206192 14382827)) (.spT (.lf 11668434 11668434) (.lf 13167539 14337732))) (.lf 22086399 22086399)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208062943771189042833338138624, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208058108067910584316639313920, 0, true⟩) (by decide +kernel) c4_B1a_sub_4_p0 c4_B1a_sub_4_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208067779474467501350036963328, 0, true⟩) (by decide +kernel) c4_B1a_sub_4_p2 c4_B1a_sub_4_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208082286584302876900133437440, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208077450881024418383434612736, 0, true⟩) (by decide +kernel) c4_B1a_sub_4_p4 c4_B1a_sub_4_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208087122287581335416832262144, 0, true⟩) (by decide +kernel) c4_B1a_sub_4_p6 c4_B1a_sub_4_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208101629397416710966928736256, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208096793694138252450229911552, 0, true⟩) (by decide +kernel) c4_B1a_sub_4_p8 c4_B1a_sub_4_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208106465100695169483627560960, 0, true⟩) (by decide +kernel) c4_B1a_sub_4_p10 c4_B1a_sub_4_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208120972210530545033724035072, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208116136507252086517025210368, 0, true⟩) (by decide +kernel) c4_B1a_sub_4_p12 c4_B1a_sub_4_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208125807913809003550422859776, 0, true⟩) (by decide +kernel) c4_B1a_sub_4_p14 c4_B1a_sub_4_p15))))

end YuHalf.Cert.Data

theorem solution :
    ((let xBot := (B.mul (SValPt (B.ofRat 1 512)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 512)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B1a_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spT (.spT (.spT (.spT (.spT (.spC (.lf 16912263 18521307) (.spC (.spC (.lf 16207499 17745577) (.spC (.lf 15922602 17429024) (.spC (.lf 15767108 17273530) (.spC (.spT (.lf 12355583 12355583) (.lf 15736192 17227157)) (.spT (.lf 12281888 12281888) (.lf 15659505 17150470)))))) (.spC (.spC (.spC (.spC (.spT (.lf 12209504 12209504) (.lf 15598305 17074857)) (.spT (.lf 12138394 12138394) (.lf 15522290 16998842))) (.spC (.spT (.lf 12068527 12068527) (.lf 15469360 16930709)) (.spT (.lf 11999870 11999870) (.lf 15394047 16855396)))) (.spC (.spC (.spT (.lf 11932391 11932391) (.lf 15326242 16787517)) (.spT (.lf 11866061 11866061) (.lf 15266491 16712827))) (.spC (.spT (.lf 11800851 11800851) (.lf 15207088 16645970)) (.spT (.lf 11736731 11736731) (.lf 15147801 16579272))))) (.spC (.spC (.spC (.spT (.lf 11673676 11673676) (.lf 15081944 16513450)) (.spT (.lf 11611659 11611659) (.lf 15030495 16447301))) (.spC (.spT (.lf 11550655 11550655) (.lf 14971856 16388631)) (.spT (.lf 11490638 11490638) (.lf 14913487 16322965)))) (.spC (.spC (.spT (.lf 11431586 11431586) (.lf 14855567 16257876)) (.spT (.lf 11373474 11373474) (.lf 14797650 16199960))) (.spC (.spT (.lf 11316282 11316282) (.lf 14747185 16135072)) (.spT (.lf 11259986 11259986) (.lf 14689691 16077578)))))))) (.spC (.lf 32577477 35850253) (.spC (.lf 31304919 34450439) (.spC (.lf 30815780 33900158) (.spC (.lf 30575032 33629316) (.lf 30575032 33629316)))))) (.spC (.lf 55925824 61995962) (.spC (.lf 54615062 60575971) (.spC (.lf 54188382 60042620) (.spC (.lf 53923791 59778029) (.lf 53923791 59778029)))))) (.spC (.lf 102168462 114866769) (.spC (.lf 100971176 113469935) (.spC (.lf 100478152 112878307) (.lf 100478152 112878307))))) (.spC (.lf 192770727 223027129) (.spC (.lf 191641211 221521108) (.lf 191641211 221521108)))) (.spC (.lf 367036475 449698785) (.lf 367036475 449698785))) (.spC (.lf 690305030 946726377) (.lf 690305030 946726377))) (.lf 1255866574 2142589199)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 256)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 256)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spC (.lf 17443772 19099749) (.lf 17443772 19099749)) (.lf 17384353 19031842)) (.spC (.lf 25203153 27682429) (.lf 25203153 27682429))) (.spT (.lf 18001445 18001445) (.lf 21086615 23129284))) (.spC (.spT (.lf 17794020 17794020) (.lf 20902990 22904711)) (.spT (.lf 17593218 17593218) (.lf 20720165 22701572)))) (.spC (.spC (.spT (.lf 17398726 17398726) (.lf 20538043 22499367)) (.spT (.lf 16382158 18005423) (.lf 20358410 22299775))) (.spC (.spT (.lf 16254230 17761815) (.lf 20199432 22101536)) (.spT (.spC (.lf 16112203 17623235) (.lf 16112203 17623235)) (.lf 20022932 21925036))))) (.spC (.spC (.spC (.spT (.spC (.lf 15896146 17391485) (.lf 15896146 17391485)) (.lf 19850797 21733847)) (.spT (.spC (.lf 15780172 17249375) (.lf 15780172 17249375)) (.lf 19705971 21560056))) (.spC (.spT (.spC (.lf 15657396 17110507) (.spT (.lf 14248846 14248846) (.lf 15580944 17034055))) (.lf 19552651 21387650)) (.spT (.spC (.lf 15459765 16896829) (.spT (.lf 14091688 14091688) (.lf 15444668 16866634))) (.lf 19400490 21216469)))) (.spC (.spC (.spT (.spC (.spT (.lf 14014743 14014743) (.lf 15362400 16785076)) (.spT (.lf 13938858 13938858) (.lf 15287461 16702644))) (.lf 19259498 21065830)) (.spT (.spC (.spT (.lf 13864011 13864011) (.lf 15213135 16626840)) (.spT (.lf 13790180 13790180) (.lf 15153593 16552412))) (.lf 19128353 20915951))) (.spC (.spT (.spC (.spT (.lf 13717345 13717345) (.lf 15087235 16470414)) (.spT (.lf 13645486 13645486) (.lf 15020739 16396529))) (.lf 18988632 20757749)) (.spT (.spC (.spT (.lf 13574583 13574583) (.lf 14953854 16322627)) (.spT (.lf 13504617 13504617) (.lf 14888458 16249965))) (.lf 18859332 20609977)))))) = true) ∧
    (evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13435569 13435569) (.lf 14820763 16172612)) (.spT (.lf 13367422 13367422) (.lf 14763039 16114888))) (.lf 18727883 20460942)) (.spT (.spC (.spT (.lf 13300158 13300158) (.lf 14705462 16050795)) (.spT (.lf 13233759 13233759) (.lf 14633798 15964798))) (.lf 18600296 20324242))) (.spC (.spT (.spC (.spT (.lf 13168210 13168210) (.lf 14569796 15894184)) (.spT (.lf 13103494 13103494) (.lf 14512828 15837215))) (.lf 18482742 20197593)) (.spT (.spC (.spT (.lf 13039594 13039594) (.lf 14448157 15763224)) (.spT (.lf 12976496 12976496) (.lf 14391829 15692814))) (.lf 18365763 20053618)))) (.spC (.spC (.spT (.spC (.spT (.lf 12914185 12914185) (.lf 14329022 15629416)) (.spT (.lf 12852645 12852645) (.lf 14273049 15566447))) (.lf 18249898 19929049)) (.spT (.spC (.spT (.lf 12791864 12791864) (.lf 14215962 15509140)) (.spT (.lf 12731825 12731825) (.lf 14160593 15439928))) (.lf 18143278 19804658))) (.spC (.spT (.spC (.spT (.lf 12672517 12672517) (.lf 14098564 15378316)) (.spT (.lf 12613925 12613925) (.lf 14057300 15316420))) (.lf 18028556 19681060)) (.spT (.spC (.spT (.lf 12556037 12556037) (.lf 13993820 15256157)) (.spT (.lf 12498840 12498840) (.lf 13939369 15194900))) (.lf 17932053 19558238))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12442322 12442322) (.lf 13884699 15137434)) (.spT (.lf 12386471 12386471) (.lf 13837381 15083355))) (.lf 17809548 19437164)) (.spT (.spC (.spT (.lf 12331275 12331275) (.lf 13783401 15025370)) (.spT (.lf 12276721 12276721) (.lf 13736313 14964828))) (.lf 17722756 19333014))) (.spC (.spT (.spC (.spT (.lf 12222801 12222801) (.lf 13680592 14909506)) (.spT (.lf 12169501 12169501) (.lf 13634015 14856274))) (.lf 17619214 19212215)) (.spT (.spC (.spT (.lf 12116812 12116812) (.lf 13580880 14794410)) (.spT (.lf 12064723 12064723) (.lf 13534529 14741437))) (.lf 17533434 19109279)))) (.spC (.spC (.spT (.spC (.spT (.lf 12013224 12013224) (.lf 13482188 14689146)) (.spT (.lf 11962305 11962305) (.lf 13442690 14636481))) (.lf 17431516 19007526)) (.spT (.spC (.spT (.lf 11911956 11911956) (.lf 13390333 14586357)) (.spT (.lf 11862167 11862167) (.lf 13337976 14534000))) (.lf 17329677 18905687))) (.spC (.spT (.spC (.spT (.lf 11812930 11812930) (.lf 13296759 14477626)) (.spT (.lf 11764234 11764234) (.lf 13251400 14432267))) (.lf 17245355 18804490)) (.spT (.spC (.spT (.lf 11716072 11716072) (.lf 13206192 14382827)) (.spT (.lf 11668434 11668434) (.lf 13167539 14337732))) (.lf 22086399 22086399)))))) = true) :=
  ⟨c4_B1a_bot_s0_0, c4_B1a_sub_1, c4_B1a_bot_s0_1, c4_B1a_sub_3, c4_B1a_sub_4⟩

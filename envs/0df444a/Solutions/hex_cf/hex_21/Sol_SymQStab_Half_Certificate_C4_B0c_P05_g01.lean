-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0c_P05_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:43:17.850952+00:00
-- url     : https://prove2.me/submissions/e44d734c-8938-4b80-b359-aa068ca711c0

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

private theorem c4_B0c_sub_85_p0 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212637519072610799630426308608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15439663 15439663) (.lf 16608558 17033732)) (.spT (.lf 15417369 15417369) (.lf 16592363 17017537))) (.lf 22381117 22381117)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_85_p1 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423212637519072610799630426308608, 0, true⟩ ⟨6277101735386680763835789423212656861885724633697221607424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15395160 15395160) (.lf 16568128 16993486)) (.spT (.lf 15373033 15373033) (.lf 16543894 16969252))) (.lf 22329047 22329047)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_85_p2 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212656861885724633697221607424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27943206 27943206) (.lf 30325166 31143603)) (.spT (.lf 27885015 27885015) (.lf 30251346 31069784))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_85_p3 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423212656861885724633697221607424, 0, true⟩ ⟨6277101735386680763835789423212695547511952301830812205056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spC (.spT (.lf 15350989 15350989) (.lf 16519625 16948695)) (.spT (.lf 15329026 15329026) (.lf 16503500 16932571))) (.spT (.lf 15296236 15296236) (.lf 16463330 16892401))) (.lf 22251699 22251699)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_85_p4 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423212656861885724633697221607424, 0, true⟩ ⟨6277101735386680763835789423212695547511952301830812205056, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.lf 27798598 27798598) (.lf 30104030 30951146)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_85_p5 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423212695547511952301830812205056, 0, true⟩ ⟨6277101735386680763835789423212734233138179969964402802688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15252799 15252799) (.lf 16423057 16850788)) (.spT (.lf 15209681 15209681) (.lf 16375013 16802744))) (.lf 22149961 22149961)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_85_p6 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423212734233138179969964402802688, 0, true⟩ ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15166880 15166880) (.lf 16329723 16749868)) (.spT (.lf 15124393 15124393) (.lf 16289972 16710117))) (.lf 22049779 22049779)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_85_p7 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423212695547511952301830812205056, 0, true⟩ ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27684969 27684969) (.lf 30038637 30855146)) (.spT (.lf 27573125 27573125) (.lf 29936116 30752625))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_85_p8 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423212811604390635306231583997952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15082214 15082214) (.lf 16250227 16677246)) (.spT (.lf 15040343 15040343) (.lf 16202758 16621865))) (.lf 21951122 21951122)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_85_p9 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423212811604390635306231583997952, 0, true⟩ ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14998773 14998773) (.lf 16163166 16582633)) (.spT (.lf 14957504 14957504) (.lf 16123782 16543249))) (.lf 21853954 21853954)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_85_p10 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27463027 27463027) (.lf 29804905 30620073)) (.spT (.lf 27354636 27354636) (.lf 29688707 30503874))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_85_p11 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩ ⟨6277101735386680763835789423212888975643090642498765193216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14916531 14916531) (.lf 16073942 16496547)) (.spT (.lf 14875851 14875851) (.lf 16034737 16457342))) (.lf 21758243 21758243)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_85_p12 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423212888975643090642498765193216, 0, true⟩ ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14835461 14835461) (.lf 15995913 16416331)) (.spT (.lf 14795358 14795358) (.lf 15949096 16369514))) (.lf 21663959 21663959)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_85_p13 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩ ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27247915 27247915) (.lf 29587393 30389402)) (.spT (.lf 27142828 27142828) (.lf 29472155 30274164))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_85 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15439663 15439663) (.lf 16608558 17033732)) (.spT (.lf 15417369 15417369) (.lf 16592363 17017537))) (.lf 22381117 22381117)) (.spT (.spC (.spT (.lf 15395160 15395160) (.lf 16568128 16993486)) (.spT (.lf 15373033 15373033) (.lf 16543894 16969252))) (.lf 22329047 22329047))) (.spC (.spT (.lf 27943206 27943206) (.lf 30325166 31143603)) (.spT (.lf 27885015 27885015) (.lf 30251346 31069784)))) (.spT (.spT (.spC (.spC (.spT (.lf 15350989 15350989) (.lf 16519625 16948695)) (.spT (.lf 15329026 15329026) (.lf 16503500 16932571))) (.spT (.lf 15296236 15296236) (.lf 16463330 16892401))) (.lf 22251699 22251699)) (.spT (.lf 27798598 27798598) (.lf 30104030 30951146)))) (.spT (.spC (.spT (.spC (.spT (.lf 15252799 15252799) (.lf 16423057 16850788)) (.spT (.lf 15209681 15209681) (.lf 16375013 16802744))) (.lf 22149961 22149961)) (.spT (.spC (.spT (.lf 15166880 15166880) (.lf 16329723 16749868)) (.spT (.lf 15124393 15124393) (.lf 16289972 16710117))) (.lf 22049779 22049779))) (.spC (.spT (.lf 27684969 27684969) (.lf 30038637 30855146)) (.spT (.lf 27573125 27573125) (.lf 29936116 30752625))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15082214 15082214) (.lf 16250227 16677246)) (.spT (.lf 15040343 15040343) (.lf 16202758 16621865))) (.lf 21951122 21951122)) (.spT (.spC (.spT (.lf 14998773 14998773) (.lf 16163166 16582633)) (.spT (.lf 14957504 14957504) (.lf 16123782 16543249))) (.lf 21853954 21853954))) (.spC (.spT (.lf 27463027 27463027) (.lf 29804905 30620073)) (.spT (.lf 27354636 27354636) (.lf 29688707 30503874)))) (.spT (.spC (.spT (.spC (.spT (.lf 14916531 14916531) (.lf 16073942 16496547)) (.spT (.lf 14875851 14875851) (.lf 16034737 16457342))) (.lf 21758243 21758243)) (.spT (.spC (.spT (.lf 14835461 14835461) (.lf 15995913 16416331)) (.spT (.lf 14795358 14795358) (.lf 15949096 16369514))) (.lf 21663959 21663959))) (.spC (.spT (.lf 27247915 27247915) (.lf 29587393 30389402)) (.spT (.lf 27142828 27142828) (.lf 29472155 30274164)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212695547511952301830812205056, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212656861885724633697221607424, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212637519072610799630426308608, 0, true⟩) (by decide +kernel) c4_B0c_sub_85_p0 c4_B0c_sub_85_p1) c4_B0c_sub_85_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B0c_sub_85_p3 c4_B0c_sub_85_p4)) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212734233138179969964402802688, 0, true⟩) (by decide +kernel) c4_B0c_sub_85_p5 c4_B0c_sub_85_p6) c4_B0c_sub_85_p7)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212811604390635306231583997952, 0, true⟩) (by decide +kernel) c4_B0c_sub_85_p8 c4_B0c_sub_85_p9) c4_B0c_sub_85_p10) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212888975643090642498765193216, 0, true⟩) (by decide +kernel) c4_B0c_sub_85_p11 c4_B0c_sub_85_p12) c4_B0c_sub_85_p13)))

private theorem c4_B0c_sub_86_p0 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423212966346895545978765946388480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14755539 14755539) (.lf 15910839 16325209)) (.spT (.lf 14716000 14716000) (.lf 15872032 16286402))) (.lf 21571071 21571071)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_86_p1 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423212966346895545978765946388480, 0, true⟩ ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14676739 14676739) (.lf 15833466 16248149)) (.spT (.lf 14637754 14637754) (.lf 15787079 16209494))) (.lf 21479549 21479549)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_86_p2 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27039341 27039341) (.lf 29372720 30173517)) (.spT (.lf 26937418 26937418) (.lf 29258429 30059226))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_86_p3 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩ ⟨6277101735386680763835789423213043718148001315033127583744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14599040 14599040) (.lf 15748581 16161724)) (.spT (.lf 14560595 14560595) (.lf 15710114 16123257))) (.lf 21389364 21389364)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_86_p4 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213043718148001315033127583744, 0, true⟩ ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14522417 14522417) (.lf 15671909 16084128)) (.spT (.lf 14484502 14484502) (.lf 15633628 16045848))) (.lf 21300489 21300489)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_86_p5 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩ ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26837028 26837028) (.lf 29151928 29951401)) (.spT (.lf 26738138 26738138) (.lf 29066605 29866079))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_86_p6 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423213121089400456651300308779008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14446849 14446849) (.lf 15597991 16011724)) (.spT (.lf 14409453 14409453) (.lf 15559947 15973680))) (.lf 21212895 21212895)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_86_p7 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213121089400456651300308779008, 0, true⟩ ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14372313 14372313) (.lf 15514405 15922240)) (.spT (.lf 14335425 14335425) (.lf 15476547 15884381))) (.lf 21126558 21126558)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_86_p8 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26640717 26640717) (.lf 28953277 29751529)) (.spT (.lf 26544734 26544734) (.lf 28840399 29638650))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_86_p9 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩ ⟨6277101735386680763835789423213198460652911987567489974272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14298788 14298788) (.lf 15438902 15846980)) (.spT (.lf 14262399 14262399) (.lf 15408748 15816825))) (.lf 21041450 21041450)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_86_p10 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213198460652911987567489974272, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14226255 14226255) (.lf 15365867 15772966)) (.spT (.lf 14190354 14190354) (.lf 15328426 15735524))) (.lf 20957547 20957547)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_86_p11 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26450160 26450160) (.lf 28755960 29552999)) (.spT (.lf 26356966 26356966) (.lf 28657960 29454999))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_86 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14755539 14755539) (.lf 15910839 16325209)) (.spT (.lf 14716000 14716000) (.lf 15872032 16286402))) (.lf 21571071 21571071)) (.spT (.spC (.spT (.lf 14676739 14676739) (.lf 15833466 16248149)) (.spT (.lf 14637754 14637754) (.lf 15787079 16209494))) (.lf 21479549 21479549))) (.spC (.spT (.lf 27039341 27039341) (.lf 29372720 30173517)) (.spT (.lf 26937418 26937418) (.lf 29258429 30059226)))) (.spT (.spC (.spT (.spC (.spT (.lf 14599040 14599040) (.lf 15748581 16161724)) (.spT (.lf 14560595 14560595) (.lf 15710114 16123257))) (.lf 21389364 21389364)) (.spT (.spC (.spT (.lf 14522417 14522417) (.lf 15671909 16084128)) (.spT (.lf 14484502 14484502) (.lf 15633628 16045848))) (.lf 21300489 21300489))) (.spC (.spT (.lf 26837028 26837028) (.lf 29151928 29951401)) (.spT (.lf 26738138 26738138) (.lf 29066605 29866079))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14446849 14446849) (.lf 15597991 16011724)) (.spT (.lf 14409453 14409453) (.lf 15559947 15973680))) (.lf 21212895 21212895)) (.spT (.spC (.spT (.lf 14372313 14372313) (.lf 15514405 15922240)) (.spT (.lf 14335425 14335425) (.lf 15476547 15884381))) (.lf 21126558 21126558))) (.spC (.spT (.lf 26640717 26640717) (.lf 28953277 29751529)) (.spT (.lf 26544734 26544734) (.lf 28840399 29638650)))) (.spT (.spC (.spT (.spC (.spT (.lf 14298788 14298788) (.lf 15438902 15846980)) (.spT (.lf 14262399 14262399) (.lf 15408748 15816825))) (.lf 21041450 21041450)) (.spT (.spC (.spT (.lf 14226255 14226255) (.lf 15365867 15772966)) (.spT (.lf 14190354 14190354) (.lf 15328426 15735524))) (.lf 20957547 20957547))) (.spC (.spT (.lf 26450160 26450160) (.lf 28755960 29552999)) (.spT (.lf 26356966 26356966) (.lf 28657960 29454999)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212966346895545978765946388480, 0, true⟩) (by decide +kernel) c4_B0c_sub_86_p0 c4_B0c_sub_86_p1) c4_B0c_sub_86_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213043718148001315033127583744, 0, true⟩) (by decide +kernel) c4_B0c_sub_86_p3 c4_B0c_sub_86_p4) c4_B0c_sub_86_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213121089400456651300308779008, 0, true⟩) (by decide +kernel) c4_B0c_sub_86_p6 c4_B0c_sub_86_p7) c4_B0c_sub_86_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213198460652911987567489974272, 0, true⟩) (by decide +kernel) c4_B0c_sub_86_p9 c4_B0c_sub_86_p10) c4_B0c_sub_86_p11)))

private theorem c4_B0c_sub_87_p0 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213275831905367323834671169536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14154692 14154692) (.lf 15300843 15708569)) (.spT (.lf 14119269 14119269) (.lf 15263560 15671287))) (.lf 20874825 20874825)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_87_p1 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213275831905367323834671169536, 0, true⟩ ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14084082 14084082) (.lf 15218722 15634214)) (.spT (.lf 14049127 14049127) (.lf 15189027 15597095))) (.lf 20793261 20793261)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_87_p2 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26265125 26265125) (.lf 28557547 29356260)) (.spT (.lf 26174609 26174609) (.lf 28459986 29258699))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_87_p3 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩ ⟨6277101735386680763835789423213353203157822660101852364800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14014404 14014404) (.lf 15152147 15560205)) (.spT (.lf 13979909 13979909) (.lf 15115173 15523230))) (.lf 20712830 20712830)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_87_p4 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213353203157822660101852364800, 0, true⟩ ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13945640 13945640) (.lf 15078112 15480410)) (.spT (.lf 13911595 13911595) (.lf 15041282 15443580))) (.lf 20633510 20633510)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_87_p5 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩ ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26085391 26085391) (.lf 28369542 29167159)) (.spT (.lf 25997447 25997447) (.lf 28272953 29056772))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_87_p6 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423213430574410277996369033560064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13877772 13877772) (.lf 15012135 15415860)) (.spT (.lf 13844169 13844169) (.lf 14982800 15386525))) (.lf 20555281 20555281)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_87_p7 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213430574410277996369033560064, 0, true⟩ ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13810784 13810784) (.lf 14945970 15348728)) (.spT (.lf 13777614 13777614) (.lf 14909463 15312221))) (.lf 20478120 20478120)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_87_p8 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25910751 25910751) (.lf 28189809 28972514)) (.spT (.lf 25825278 25825278) (.lf 28080227 28862933))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_87_p9 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩ ⟨6277101735386680763835789423213507945662733332636214755328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13744657 13744657) (.lf 14867801 15271810)) (.spT (.lf 13711912 13711912) (.lf 14838847 15242856))) (.lf 20402007 20402007)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_87_p10 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213507945662733332636214755328, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13679376 13679376) (.lf 14809702 15212715)) (.spT (.lf 13647047 13647047) (.lf 14773669 15176682))) (.lf 20326921 20326921)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_87_p11 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25741006 25741006) (.lf 28011799 28793301)) (.spT (.lf 25657910 25657910) (.lf 27929653 28711155))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_87 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14154692 14154692) (.lf 15300843 15708569)) (.spT (.lf 14119269 14119269) (.lf 15263560 15671287))) (.lf 20874825 20874825)) (.spT (.spC (.spT (.lf 14084082 14084082) (.lf 15218722 15634214)) (.spT (.lf 14049127 14049127) (.lf 15189027 15597095))) (.lf 20793261 20793261))) (.spC (.spT (.lf 26265125 26265125) (.lf 28557547 29356260)) (.spT (.lf 26174609 26174609) (.lf 28459986 29258699)))) (.spT (.spC (.spT (.spC (.spT (.lf 14014404 14014404) (.lf 15152147 15560205)) (.spT (.lf 13979909 13979909) (.lf 15115173 15523230))) (.lf 20712830 20712830)) (.spT (.spC (.spT (.lf 13945640 13945640) (.lf 15078112 15480410)) (.spT (.lf 13911595 13911595) (.lf 15041282 15443580))) (.lf 20633510 20633510))) (.spC (.spT (.lf 26085391 26085391) (.lf 28369542 29167159)) (.spT (.lf 25997447 25997447) (.lf 28272953 29056772))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13877772 13877772) (.lf 15012135 15415860)) (.spT (.lf 13844169 13844169) (.lf 14982800 15386525))) (.lf 20555281 20555281)) (.spT (.spC (.spT (.lf 13810784 13810784) (.lf 14945970 15348728)) (.spT (.lf 13777614 13777614) (.lf 14909463 15312221))) (.lf 20478120 20478120))) (.spC (.spT (.lf 25910751 25910751) (.lf 28189809 28972514)) (.spT (.lf 25825278 25825278) (.lf 28080227 28862933)))) (.spT (.spC (.spT (.spC (.spT (.lf 13744657 13744657) (.lf 14867801 15271810)) (.spT (.lf 13711912 13711912) (.lf 14838847 15242856))) (.lf 20402007 20402007)) (.spT (.spC (.spT (.lf 13679376 13679376) (.lf 14809702 15212715)) (.spT (.lf 13647047 13647047) (.lf 14773669 15176682))) (.lf 20326921 20326921))) (.spC (.spT (.lf 25741006 25741006) (.lf 28011799 28793301)) (.spT (.lf 25657910 25657910) (.lf 27929653 28711155)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213275831905367323834671169536, 0, true⟩) (by decide +kernel) c4_B0c_sub_87_p0 c4_B0c_sub_87_p1) c4_B0c_sub_87_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213353203157822660101852364800, 0, true⟩) (by decide +kernel) c4_B0c_sub_87_p3 c4_B0c_sub_87_p4) c4_B0c_sub_87_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213430574410277996369033560064, 0, true⟩) (by decide +kernel) c4_B0c_sub_87_p6 c4_B0c_sub_87_p7) c4_B0c_sub_87_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213507945662733332636214755328, 0, true⟩) (by decide +kernel) c4_B0c_sub_87_p9 c4_B0c_sub_87_p10) c4_B0c_sub_87_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15439663 15439663) (.lf 16608558 17033732)) (.spT (.lf 15417369 15417369) (.lf 16592363 17017537))) (.lf 22381117 22381117)) (.spT (.spC (.spT (.lf 15395160 15395160) (.lf 16568128 16993486)) (.spT (.lf 15373033 15373033) (.lf 16543894 16969252))) (.lf 22329047 22329047))) (.spC (.spT (.lf 27943206 27943206) (.lf 30325166 31143603)) (.spT (.lf 27885015 27885015) (.lf 30251346 31069784)))) (.spT (.spT (.spC (.spC (.spT (.lf 15350989 15350989) (.lf 16519625 16948695)) (.spT (.lf 15329026 15329026) (.lf 16503500 16932571))) (.spT (.lf 15296236 15296236) (.lf 16463330 16892401))) (.lf 22251699 22251699)) (.spT (.lf 27798598 27798598) (.lf 30104030 30951146)))) (.spT (.spC (.spT (.spC (.spT (.lf 15252799 15252799) (.lf 16423057 16850788)) (.spT (.lf 15209681 15209681) (.lf 16375013 16802744))) (.lf 22149961 22149961)) (.spT (.spC (.spT (.lf 15166880 15166880) (.lf 16329723 16749868)) (.spT (.lf 15124393 15124393) (.lf 16289972 16710117))) (.lf 22049779 22049779))) (.spC (.spT (.lf 27684969 27684969) (.lf 30038637 30855146)) (.spT (.lf 27573125 27573125) (.lf 29936116 30752625))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15082214 15082214) (.lf 16250227 16677246)) (.spT (.lf 15040343 15040343) (.lf 16202758 16621865))) (.lf 21951122 21951122)) (.spT (.spC (.spT (.lf 14998773 14998773) (.lf 16163166 16582633)) (.spT (.lf 14957504 14957504) (.lf 16123782 16543249))) (.lf 21853954 21853954))) (.spC (.spT (.lf 27463027 27463027) (.lf 29804905 30620073)) (.spT (.lf 27354636 27354636) (.lf 29688707 30503874)))) (.spT (.spC (.spT (.spC (.spT (.lf 14916531 14916531) (.lf 16073942 16496547)) (.spT (.lf 14875851 14875851) (.lf 16034737 16457342))) (.lf 21758243 21758243)) (.spT (.spC (.spT (.lf 14835461 14835461) (.lf 15995913 16416331)) (.spT (.lf 14795358 14795358) (.lf 15949096 16369514))) (.lf 21663959 21663959))) (.spC (.spT (.lf 27247915 27247915) (.lf 29587393 30389402)) (.spT (.lf 27142828 27142828) (.lf 29472155 30274164)))))) = true) ∧
    (evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14755539 14755539) (.lf 15910839 16325209)) (.spT (.lf 14716000 14716000) (.lf 15872032 16286402))) (.lf 21571071 21571071)) (.spT (.spC (.spT (.lf 14676739 14676739) (.lf 15833466 16248149)) (.spT (.lf 14637754 14637754) (.lf 15787079 16209494))) (.lf 21479549 21479549))) (.spC (.spT (.lf 27039341 27039341) (.lf 29372720 30173517)) (.spT (.lf 26937418 26937418) (.lf 29258429 30059226)))) (.spT (.spC (.spT (.spC (.spT (.lf 14599040 14599040) (.lf 15748581 16161724)) (.spT (.lf 14560595 14560595) (.lf 15710114 16123257))) (.lf 21389364 21389364)) (.spT (.spC (.spT (.lf 14522417 14522417) (.lf 15671909 16084128)) (.spT (.lf 14484502 14484502) (.lf 15633628 16045848))) (.lf 21300489 21300489))) (.spC (.spT (.lf 26837028 26837028) (.lf 29151928 29951401)) (.spT (.lf 26738138 26738138) (.lf 29066605 29866079))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14446849 14446849) (.lf 15597991 16011724)) (.spT (.lf 14409453 14409453) (.lf 15559947 15973680))) (.lf 21212895 21212895)) (.spT (.spC (.spT (.lf 14372313 14372313) (.lf 15514405 15922240)) (.spT (.lf 14335425 14335425) (.lf 15476547 15884381))) (.lf 21126558 21126558))) (.spC (.spT (.lf 26640717 26640717) (.lf 28953277 29751529)) (.spT (.lf 26544734 26544734) (.lf 28840399 29638650)))) (.spT (.spC (.spT (.spC (.spT (.lf 14298788 14298788) (.lf 15438902 15846980)) (.spT (.lf 14262399 14262399) (.lf 15408748 15816825))) (.lf 21041450 21041450)) (.spT (.spC (.spT (.lf 14226255 14226255) (.lf 15365867 15772966)) (.spT (.lf 14190354 14190354) (.lf 15328426 15735524))) (.lf 20957547 20957547))) (.spC (.spT (.lf 26450160 26450160) (.lf 28755960 29552999)) (.spT (.lf 26356966 26356966) (.lf 28657960 29454999)))))) = true) ∧
    (evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14154692 14154692) (.lf 15300843 15708569)) (.spT (.lf 14119269 14119269) (.lf 15263560 15671287))) (.lf 20874825 20874825)) (.spT (.spC (.spT (.lf 14084082 14084082) (.lf 15218722 15634214)) (.spT (.lf 14049127 14049127) (.lf 15189027 15597095))) (.lf 20793261 20793261))) (.spC (.spT (.lf 26265125 26265125) (.lf 28557547 29356260)) (.spT (.lf 26174609 26174609) (.lf 28459986 29258699)))) (.spT (.spC (.spT (.spC (.spT (.lf 14014404 14014404) (.lf 15152147 15560205)) (.spT (.lf 13979909 13979909) (.lf 15115173 15523230))) (.lf 20712830 20712830)) (.spT (.spC (.spT (.lf 13945640 13945640) (.lf 15078112 15480410)) (.spT (.lf 13911595 13911595) (.lf 15041282 15443580))) (.lf 20633510 20633510))) (.spC (.spT (.lf 26085391 26085391) (.lf 28369542 29167159)) (.spT (.lf 25997447 25997447) (.lf 28272953 29056772))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13877772 13877772) (.lf 15012135 15415860)) (.spT (.lf 13844169 13844169) (.lf 14982800 15386525))) (.lf 20555281 20555281)) (.spT (.spC (.spT (.lf 13810784 13810784) (.lf 14945970 15348728)) (.spT (.lf 13777614 13777614) (.lf 14909463 15312221))) (.lf 20478120 20478120))) (.spC (.spT (.lf 25910751 25910751) (.lf 28189809 28972514)) (.spT (.lf 25825278 25825278) (.lf 28080227 28862933)))) (.spT (.spC (.spT (.spC (.spT (.lf 13744657 13744657) (.lf 14867801 15271810)) (.spT (.lf 13711912 13711912) (.lf 14838847 15242856))) (.lf 20402007 20402007)) (.spT (.spC (.spT (.lf 13679376 13679376) (.lf 14809702 15212715)) (.spT (.lf 13647047 13647047) (.lf 14773669 15176682))) (.lf 20326921 20326921))) (.spC (.spT (.lf 25741006 25741006) (.lf 28011799 28793301)) (.spT (.lf 25657910 25657910) (.lf 27929653 28711155)))))) = true) :=
  ⟨c4_B0c_sub_85, c4_B0c_sub_86, c4_B0c_sub_87⟩

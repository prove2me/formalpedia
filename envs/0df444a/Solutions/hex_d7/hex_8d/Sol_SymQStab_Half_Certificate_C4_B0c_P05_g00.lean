-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0c_P05_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:43:17.951255+00:00
-- url     : https://prove2.me/submissions/ee1191d7-7aec-44c1-8a35-694393e8c602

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

private theorem c4_B0c_sub_79_p0 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 102187979 102187979) (.lf 109338298 114659583)) (.spT (.lf 102286047 102286047) (.lf 109551850 114819746))) (.spC (.lf 146954686 155733445) (.lf 146954686 155733445))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_79_p1 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 102397487 102397487) (.lf 109712483 114964561)) (.spT (.lf 102520980 102520980) (.lf 109873352 115125430))) (.spC (.lf 148105507 156326523) (.lf 148105507 156326523))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_79_p2 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 102655359 102655359) (.lf 110087665 115280827)) (.spT (.lf 102799593 102799593) (.lf 110249163 115442325))) (.spC (.lf 148684651 156912193) (.lf 148684651 156912193))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_79_p3 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 102952762 102952762) (.lf 110464494 115695015)) (.spT (.lf 103114050 103114050) (.lf 110680879 115857304))) (.lf 149412784 157584354)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_79_p4 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 103282728 103282728) (.lf 110928360 116088809)) (.spT (.lf 103458139 103458139) (.lf 111144805 116305254))) (.lf 150143412 158770481)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_79_p5 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 103639699 103639699) (.lf 111438487 116516294)) (.spT (.lf 103826879 103826879) (.lf 111656993 116734801))) (.lf 150877968 159515031)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_79_p6 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 104019203 104019203) (.lf 111853355 116925039)) (.spT (.lf 104216241 104216241) (.lf 112126568 117143609))) (.lf 151617287 160134979)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_79_p7 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 104417604 104417604) (.lf 112345781 117409336)) (.spT (.lf 104622940 104622940) (.lf 112620599 117629190))) (.lf 152508280 161038094)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_79_p8 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 104831928 104831928) (.lf 112841202 117887884)) (.spT (.lf 105044278 105044278) (.lf 113117368 118108816))) (.lf 153255789 161730485)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_79_p9 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 105259723 105259723) (.lf 113337760 118332152)) (.spT (.lf 105478021 105478021) (.lf 113670780 118609668))) (.lf 154529401 162555757)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_79_p10 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 105698952 105698952) (.lf 113891933 118879953)) (.spT (.lf 105922313 105922313) (.lf 114226581 119158826))) (.lf 155284983 163319792)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_79_p11 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 106147920 106147920) (.lf 114449680 119430512)) (.spT (.lf 106375601 106375601) (.lf 114729919 119654704))) (.lf 156045439 164087981)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_79_p12 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 106605201 106605201) (.lf 115007166 119904798)) (.spT (.lf 106836577 106836577) (.lf 115289046 120186678))) (.lf 156959269 164880165)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_79_p13 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 107069598 107069598) (.lf 115601151 120518170)) (.spT (.lf 107304140 107304140) (.lf 115826715 120687342))) (.lf 158261840 166190545)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_79_p14 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 107540094 107540094) (.lf 116166615 120963414)) (.spT (.lf 107777355 107777355) (.lf 116393281 121246747))) (.lf 159035979 166435246)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_79_p15 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 108015828 108015828) (.lf 116678948 121553315)) (.spT (.lf 108255425 108255425) (.lf 116963948 121781315))) (.lf 159971484 167917517)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_79 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 102187979 102187979) (.lf 109338298 114659583)) (.spT (.lf 102286047 102286047) (.lf 109551850 114819746))) (.spC (.lf 146954686 155733445) (.lf 146954686 155733445))) (.spT (.spC (.spT (.lf 102397487 102397487) (.lf 109712483 114964561)) (.spT (.lf 102520980 102520980) (.lf 109873352 115125430))) (.spC (.lf 148105507 156326523) (.lf 148105507 156326523)))) (.spC (.spT (.spC (.spT (.lf 102655359 102655359) (.lf 110087665 115280827)) (.spT (.lf 102799593 102799593) (.lf 110249163 115442325))) (.spC (.lf 148684651 156912193) (.lf 148684651 156912193))) (.spT (.spC (.spT (.lf 102952762 102952762) (.lf 110464494 115695015)) (.spT (.lf 103114050 103114050) (.lf 110680879 115857304))) (.lf 149412784 157584354)))) (.spC (.spC (.spT (.spC (.spT (.lf 103282728 103282728) (.lf 110928360 116088809)) (.spT (.lf 103458139 103458139) (.lf 111144805 116305254))) (.lf 150143412 158770481)) (.spT (.spC (.spT (.lf 103639699 103639699) (.lf 111438487 116516294)) (.spT (.lf 103826879 103826879) (.lf 111656993 116734801))) (.lf 150877968 159515031))) (.spC (.spT (.spC (.spT (.lf 104019203 104019203) (.lf 111853355 116925039)) (.spT (.lf 104216241 104216241) (.lf 112126568 117143609))) (.lf 151617287 160134979)) (.spT (.spC (.spT (.lf 104417604 104417604) (.lf 112345781 117409336)) (.spT (.lf 104622940 104622940) (.lf 112620599 117629190))) (.lf 152508280 161038094))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 104831928 104831928) (.lf 112841202 117887884)) (.spT (.lf 105044278 105044278) (.lf 113117368 118108816))) (.lf 153255789 161730485)) (.spT (.spC (.spT (.lf 105259723 105259723) (.lf 113337760 118332152)) (.spT (.lf 105478021 105478021) (.lf 113670780 118609668))) (.lf 154529401 162555757))) (.spC (.spT (.spC (.spT (.lf 105698952 105698952) (.lf 113891933 118879953)) (.spT (.lf 105922313 105922313) (.lf 114226581 119158826))) (.lf 155284983 163319792)) (.spT (.spC (.spT (.lf 106147920 106147920) (.lf 114449680 119430512)) (.spT (.lf 106375601 106375601) (.lf 114729919 119654704))) (.lf 156045439 164087981)))) (.spC (.spC (.spT (.spC (.spT (.lf 106605201 106605201) (.lf 115007166 119904798)) (.spT (.lf 106836577 106836577) (.lf 115289046 120186678))) (.lf 156959269 164880165)) (.spT (.spC (.spT (.lf 107069598 107069598) (.lf 115601151 120518170)) (.spT (.lf 107304140 107304140) (.lf 115826715 120687342))) (.lf 158261840 166190545))) (.spC (.spT (.spC (.spT (.lf 107540094 107540094) (.lf 116166615 120963414)) (.spT (.lf 107777355 107777355) (.lf 116393281 121246747))) (.lf 159035979 166435246)) (.spT (.spC (.spT (.lf 108015828 108015828) (.lf 116678948 121553315)) (.spT (.lf 108255425 108255425) (.lf 116963948 121781315))) (.lf 159971484 167917517)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩) (by decide +kernel) c4_B0c_sub_79_p0 c4_B0c_sub_79_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩) (by decide +kernel) c4_B0c_sub_79_p2 c4_B0c_sub_79_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩) (by decide +kernel) c4_B0c_sub_79_p4 c4_B0c_sub_79_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩) (by decide +kernel) c4_B0c_sub_79_p6 c4_B0c_sub_79_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩) (by decide +kernel) c4_B0c_sub_79_p8 c4_B0c_sub_79_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩) (by decide +kernel) c4_B0c_sub_79_p10 c4_B0c_sub_79_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩) (by decide +kernel) c4_B0c_sub_79_p12 c4_B0c_sub_79_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩) (by decide +kernel) c4_B0c_sub_79_p14 c4_B0c_sub_79_p15))))

private theorem c4_B0c_sub_80_p0 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 190769743 190769743) (.lf 203365788 217685596)) (.spT (.lf 191873261 191873261) (.lf 204764177 218884215))) (.spC (.lf 279037164 303526826) (.lf 279037164 303526826))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_80_p1 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 193000253 193000253) (.lf 206221420 220153290)) (.spT (.lf 194144402 194144402) (.lf 207432113 221565766))) (.spC (.lf 283152756 307607195) (.lf 283152756 307607195))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_80_p2 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 195300876 195300876) (.lf 208854602 222803277)) (.spT (.lf 196465951 196465951) (.lf 210184234 224132909))) (.spC (.lf 287049122 311460604) (.lf 287049122 311460604))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_80_p3 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 197636739 197636739) (.lf 211522315 225407057)) (.spT (.lf 198810993 198810993) (.lf 212973938 226858681))) (.spC (.lf 291000634 315492215) (.lf 291000634 315492215))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_80_p4 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 199986956 199986956) (.lf 214246336 228031935)) (.spT (.lf 201163256 201163256) (.lf 215506609 229292208))) (.spC (.lf 294748191 319432814) (.lf 294748191 319432814))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_80_p5 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 202338821 202338821) (.lf 216769773 230607595)) (.spT (.lf 203512814 203512814) (.lf 218260331 232098153))) (.spC (.lf 298805688 323321902) (.lf 298805688 323321902))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_80_p6 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 204684587 204684587) (.lf 219535459 233187502)) (.spT (.lf 205853640 205853640) (.lf 220829381 234697078))) (.spC (.lf 302618040 327084717) (.lf 302618040 327084717))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_80_p7 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 207019596 207019596) (.lf 222123303 236033839)) (.spT (.lf 208182172 208182172) (.lf 223650673 237343014))) (.spC (.lf 306185247 330981328) (.lf 306185247 330981328))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_80 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 190769743 190769743) (.lf 203365788 217685596)) (.spT (.lf 191873261 191873261) (.lf 204764177 218884215))) (.spC (.lf 279037164 303526826) (.lf 279037164 303526826))) (.spT (.spC (.spT (.lf 193000253 193000253) (.lf 206221420 220153290)) (.spT (.lf 194144402 194144402) (.lf 207432113 221565766))) (.spC (.lf 283152756 307607195) (.lf 283152756 307607195)))) (.spC (.spT (.spC (.spT (.lf 195300876 195300876) (.lf 208854602 222803277)) (.spT (.lf 196465951 196465951) (.lf 210184234 224132909))) (.spC (.lf 287049122 311460604) (.lf 287049122 311460604))) (.spT (.spC (.spT (.lf 197636739 197636739) (.lf 211522315 225407057)) (.spT (.lf 198810993 198810993) (.lf 212973938 226858681))) (.spC (.lf 291000634 315492215) (.lf 291000634 315492215))))) (.spC (.spC (.spT (.spC (.spT (.lf 199986956 199986956) (.lf 214246336 228031935)) (.spT (.lf 201163256 201163256) (.lf 215506609 229292208))) (.spC (.lf 294748191 319432814) (.lf 294748191 319432814))) (.spT (.spC (.spT (.lf 202338821 202338821) (.lf 216769773 230607595)) (.spT (.lf 203512814 203512814) (.lf 218260331 232098153))) (.spC (.lf 298805688 323321902) (.lf 298805688 323321902)))) (.spC (.spT (.spC (.spT (.lf 204684587 204684587) (.lf 219535459 233187502)) (.spT (.lf 205853640 205853640) (.lf 220829381 234697078))) (.spC (.lf 302618040 327084717) (.lf 302618040 327084717))) (.spT (.spC (.spT (.lf 207019596 207019596) (.lf 222123303 236033839)) (.spT (.lf 208182172 208182172) (.lf 223650673 237343014))) (.spC (.lf 306185247 330981328) (.lf 306185247 330981328)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩) (by decide +kernel) c4_B0c_sub_80_p0 c4_B0c_sub_80_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩) (by decide +kernel) c4_B0c_sub_80_p2 c4_B0c_sub_80_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩) (by decide +kernel) c4_B0c_sub_80_p4 c4_B0c_sub_80_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩) (by decide +kernel) c4_B0c_sub_80_p6 c4_B0c_sub_80_p7)))

private theorem c4_B0c_sub_81_p0 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 351289364 388362737) (.lf 351289364 388362737)) (.lf 423969922 475427989)) (.spT (.lf 356991552 393763654) (.lf 430851873 482242164))) (.spC (.spT (.lf 494002909 562860799) (.lf 529141191 608333871)) (.lf 533307657 613541953))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_81_p1 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 362797211 399493783) (.lf 400327957 444061543)) (.spT (.lf 368332011 404921226) (.lf 406435322 450168909))) (.spC (.spT (.lf 511159059 580033198) (.lf 547517654 627085496)) (.lf 552917236 631945120))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_81_p2 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 373613978 410296327) (.lf 450913422 502894619)) (.spT (.lf 378762202 415344693) (.lf 457126796 509218946))) (.spC (.spT (.lf 526918354 597766745) (.lf 564397903 644065011)) (.lf 569402416 648513467))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_81_p3 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 384078924 420730302) (.lf 463543529 515922276)) (.spT (.lf 388974048 425530477) (.lf 469451437 521935682))) (.spC (.spT (.lf 542213341 613276341) (.lf 580780817 660918517)) (.lf 584778325 664916025))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_81 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.lf 351289364 388362737) (.lf 351289364 388362737)) (.lf 423969922 475427989)) (.spT (.lf 356991552 393763654) (.lf 430851873 482242164))) (.spC (.spT (.lf 494002909 562860799) (.lf 529141191 608333871)) (.lf 533307657 613541953))) (.spT (.spC (.spT (.lf 362797211 399493783) (.lf 400327957 444061543)) (.spT (.lf 368332011 404921226) (.lf 406435322 450168909))) (.spC (.spT (.lf 511159059 580033198) (.lf 547517654 627085496)) (.lf 552917236 631945120)))) (.spC (.spT (.spC (.spT (.lf 373613978 410296327) (.lf 450913422 502894619)) (.spT (.lf 378762202 415344693) (.lf 457126796 509218946))) (.spC (.spT (.lf 526918354 597766745) (.lf 564397903 644065011)) (.lf 569402416 648513467))) (.spT (.spC (.spT (.lf 384078924 420730302) (.lf 463543529 515922276)) (.spT (.lf 388974048 425530477) (.lf 469451437 521935682))) (.spC (.spT (.lf 542213341 613276341) (.lf 580780817 660918517)) (.lf 584778325 664916025))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) c4_B0c_sub_81_p0 c4_B0c_sub_81_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) c4_B0c_sub_81_p2 c4_B0c_sub_81_p3))

private theorem c4_B0c_sub_82_p0 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩
      (.spC (.spT (.spC (.lf 672440650 796249853) (.lf 672440650 796249853)) (.spC (.lf 806928780 987136231) (.lf 806928780 987136231))) (.spT (.spC (.lf 695812470 821633588) (.lf 695812470 821633588)) (.lf 834974964 1017658176))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_82_p1 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 939503388 1187402785) (.lf 1002136947 1285267721)) (.spT (.lf 971255988 1220953142) (.lf 1036006387 1322125641))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_82_p2 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 717660085 843095839) (.lf 861192102 1045275347)) (.spT (.lf 738266167 865274309) (.lf 885919400 1071671302))) (.spC (.spT (.lf 1001691138 1252885659) (.lf 1068470547 1357228486)) (.spT (.lf 1030509633 1281683451) (.lf 1099210276 1389028205)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_82 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.lf 672440650 796249853) (.lf 672440650 796249853)) (.spC (.lf 806928780 987136231) (.lf 806928780 987136231))) (.spT (.spC (.lf 695812470 821633588) (.lf 695812470 821633588)) (.lf 834974964 1017658176))) (.spC (.spT (.lf 939503388 1187402785) (.lf 1002136947 1285267721)) (.spT (.lf 971255988 1220953142) (.lf 1036006387 1322125641)))) (.spT (.spC (.spT (.lf 717660085 843095839) (.lf 861192102 1045275347)) (.spT (.lf 738266167 865274309) (.lf 885919400 1071671302))) (.spC (.spT (.lf 1001691138 1252885659) (.lf 1068470547 1357228486)) (.spT (.lf 1030509633 1281683451) (.lf 1099210276 1389028205))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩) (by decide +kernel) c4_B0c_sub_82_p0 c4_B0c_sub_82_p1) c4_B0c_sub_82_p2)

private theorem c4_B0c_sub_83_p0 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩
      (.spC (.spT (.spC (.lf 1270270937 1727341296) (.lf 1270270937 1727341296)) (.spC (.lf 1509125301 2194193008) (.lf 1509125301 2194193008))) (.spT (.spC (.lf 1348461176 1815983195) (.lf 1348461176 1815983195)) (.spC (.lf 1602017979 2288520872) (.lf 1602017979 2288520872)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_83_p1 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spC (.spT (.spC (.lf 1735723666 2691197616) (.lf 1735723666 2691197616)) (.spC (.lf 1955389940 3245764929) (.lf 1955389940 3245764929))) (.spT (.lf 1833510915 2787760351) (.lf 2061748788 3346943140))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_83 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 1270270937 1727341296) (.lf 1270270937 1727341296)) (.spC (.lf 1509125301 2194193008) (.lf 1509125301 2194193008))) (.spT (.spC (.lf 1348461176 1815983195) (.lf 1348461176 1815983195)) (.spC (.lf 1602017979 2288520872) (.lf 1602017979 2288520872)))) (.spC (.spT (.spC (.lf 1735723666 2691197616) (.lf 1735723666 2691197616)) (.spC (.lf 1955389940 3245764929) (.lf 1955389940 3245764929))) (.spT (.lf 1833510915 2787760351) (.lf 2061748788 3346943140)))) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩) (by decide +kernel) c4_B0c_sub_83_p0 c4_B0c_sub_83_p1)

theorem c4_B0c_bot_s1_0 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 16)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 102187979 102187979) (.lf 109338298 114659583)) (.spT (.lf 102286047 102286047) (.lf 109551850 114819746))) (.spC (.lf 146954686 155733445) (.lf 146954686 155733445))) (.spT (.spC (.spT (.lf 102397487 102397487) (.lf 109712483 114964561)) (.spT (.lf 102520980 102520980) (.lf 109873352 115125430))) (.spC (.lf 148105507 156326523) (.lf 148105507 156326523)))) (.spC (.spT (.spC (.spT (.lf 102655359 102655359) (.lf 110087665 115280827)) (.spT (.lf 102799593 102799593) (.lf 110249163 115442325))) (.spC (.lf 148684651 156912193) (.lf 148684651 156912193))) (.spT (.spC (.spT (.lf 102952762 102952762) (.lf 110464494 115695015)) (.spT (.lf 103114050 103114050) (.lf 110680879 115857304))) (.lf 149412784 157584354)))) (.spC (.spC (.spT (.spC (.spT (.lf 103282728 103282728) (.lf 110928360 116088809)) (.spT (.lf 103458139 103458139) (.lf 111144805 116305254))) (.lf 150143412 158770481)) (.spT (.spC (.spT (.lf 103639699 103639699) (.lf 111438487 116516294)) (.spT (.lf 103826879 103826879) (.lf 111656993 116734801))) (.lf 150877968 159515031))) (.spC (.spT (.spC (.spT (.lf 104019203 104019203) (.lf 111853355 116925039)) (.spT (.lf 104216241 104216241) (.lf 112126568 117143609))) (.lf 151617287 160134979)) (.spT (.spC (.spT (.lf 104417604 104417604) (.lf 112345781 117409336)) (.spT (.lf 104622940 104622940) (.lf 112620599 117629190))) (.lf 152508280 161038094))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 104831928 104831928) (.lf 112841202 117887884)) (.spT (.lf 105044278 105044278) (.lf 113117368 118108816))) (.lf 153255789 161730485)) (.spT (.spC (.spT (.lf 105259723 105259723) (.lf 113337760 118332152)) (.spT (.lf 105478021 105478021) (.lf 113670780 118609668))) (.lf 154529401 162555757))) (.spC (.spT (.spC (.spT (.lf 105698952 105698952) (.lf 113891933 118879953)) (.spT (.lf 105922313 105922313) (.lf 114226581 119158826))) (.lf 155284983 163319792)) (.spT (.spC (.spT (.lf 106147920 106147920) (.lf 114449680 119430512)) (.spT (.lf 106375601 106375601) (.lf 114729919 119654704))) (.lf 156045439 164087981)))) (.spC (.spC (.spT (.spC (.spT (.lf 106605201 106605201) (.lf 115007166 119904798)) (.spT (.lf 106836577 106836577) (.lf 115289046 120186678))) (.lf 156959269 164880165)) (.spT (.spC (.spT (.lf 107069598 107069598) (.lf 115601151 120518170)) (.spT (.lf 107304140 107304140) (.lf 115826715 120687342))) (.lf 158261840 166190545))) (.spC (.spT (.spC (.spT (.lf 107540094 107540094) (.lf 116166615 120963414)) (.spT (.lf 107777355 107777355) (.lf 116393281 121246747))) (.lf 159035979 166435246)) (.spT (.spC (.spT (.lf 108015828 108015828) (.lf 116678948 121553315)) (.spT (.lf 108255425 108255425) (.lf 116963948 121781315))) (.lf 159971484 167917517)))))) = true) ∧
    (evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 190769743 190769743) (.lf 203365788 217685596)) (.spT (.lf 191873261 191873261) (.lf 204764177 218884215))) (.spC (.lf 279037164 303526826) (.lf 279037164 303526826))) (.spT (.spC (.spT (.lf 193000253 193000253) (.lf 206221420 220153290)) (.spT (.lf 194144402 194144402) (.lf 207432113 221565766))) (.spC (.lf 283152756 307607195) (.lf 283152756 307607195)))) (.spC (.spT (.spC (.spT (.lf 195300876 195300876) (.lf 208854602 222803277)) (.spT (.lf 196465951 196465951) (.lf 210184234 224132909))) (.spC (.lf 287049122 311460604) (.lf 287049122 311460604))) (.spT (.spC (.spT (.lf 197636739 197636739) (.lf 211522315 225407057)) (.spT (.lf 198810993 198810993) (.lf 212973938 226858681))) (.spC (.lf 291000634 315492215) (.lf 291000634 315492215))))) (.spC (.spC (.spT (.spC (.spT (.lf 199986956 199986956) (.lf 214246336 228031935)) (.spT (.lf 201163256 201163256) (.lf 215506609 229292208))) (.spC (.lf 294748191 319432814) (.lf 294748191 319432814))) (.spT (.spC (.spT (.lf 202338821 202338821) (.lf 216769773 230607595)) (.spT (.lf 203512814 203512814) (.lf 218260331 232098153))) (.spC (.lf 298805688 323321902) (.lf 298805688 323321902)))) (.spC (.spT (.spC (.spT (.lf 204684587 204684587) (.lf 219535459 233187502)) (.spT (.lf 205853640 205853640) (.lf 220829381 234697078))) (.spC (.lf 302618040 327084717) (.lf 302618040 327084717))) (.spT (.spC (.spT (.lf 207019596 207019596) (.lf 222123303 236033839)) (.spT (.lf 208182172 208182172) (.lf 223650673 237343014))) (.spC (.lf 306185247 330981328) (.lf 306185247 330981328)))))) = true) ∧
    (evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.lf 351289364 388362737) (.lf 351289364 388362737)) (.lf 423969922 475427989)) (.spT (.lf 356991552 393763654) (.lf 430851873 482242164))) (.spC (.spT (.lf 494002909 562860799) (.lf 529141191 608333871)) (.lf 533307657 613541953))) (.spT (.spC (.spT (.lf 362797211 399493783) (.lf 400327957 444061543)) (.spT (.lf 368332011 404921226) (.lf 406435322 450168909))) (.spC (.spT (.lf 511159059 580033198) (.lf 547517654 627085496)) (.lf 552917236 631945120)))) (.spC (.spT (.spC (.spT (.lf 373613978 410296327) (.lf 450913422 502894619)) (.spT (.lf 378762202 415344693) (.lf 457126796 509218946))) (.spC (.spT (.lf 526918354 597766745) (.lf 564397903 644065011)) (.lf 569402416 648513467))) (.spT (.spC (.spT (.lf 384078924 420730302) (.lf 463543529 515922276)) (.spT (.lf 388974048 425530477) (.lf 469451437 521935682))) (.spC (.spT (.lf 542213341 613276341) (.lf 580780817 660918517)) (.lf 584778325 664916025))))) = true) ∧
    (evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.lf 672440650 796249853) (.lf 672440650 796249853)) (.spC (.lf 806928780 987136231) (.lf 806928780 987136231))) (.spT (.spC (.lf 695812470 821633588) (.lf 695812470 821633588)) (.lf 834974964 1017658176))) (.spC (.spT (.lf 939503388 1187402785) (.lf 1002136947 1285267721)) (.spT (.lf 971255988 1220953142) (.lf 1036006387 1322125641)))) (.spT (.spC (.spT (.lf 717660085 843095839) (.lf 861192102 1045275347)) (.spT (.lf 738266167 865274309) (.lf 885919400 1071671302))) (.spC (.spT (.lf 1001691138 1252885659) (.lf 1068470547 1357228486)) (.spT (.lf 1030509633 1281683451) (.lf 1099210276 1389028205))))) = true) ∧
    (evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 1270270937 1727341296) (.lf 1270270937 1727341296)) (.spC (.lf 1509125301 2194193008) (.lf 1509125301 2194193008))) (.spT (.spC (.lf 1348461176 1815983195) (.lf 1348461176 1815983195)) (.spC (.lf 1602017979 2288520872) (.lf 1602017979 2288520872)))) (.spC (.spT (.spC (.lf 1735723666 2691197616) (.lf 1735723666 2691197616)) (.spC (.lf 1955389940 3245764929) (.lf 1955389940 3245764929))) (.spT (.lf 1833510915 2787760351) (.lf 2061748788 3346943140)))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 16)) (B.ofRat 1 16)))) = true) :=
  ⟨c4_B0c_sub_79, c4_B0c_sub_80, c4_B0c_sub_81, c4_B0c_sub_82, c4_B0c_sub_83, c4_B0c_bot_s1_0⟩

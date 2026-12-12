-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0b_P10_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:21:55.199055+00:00
-- url     : https://prove2.me/submissions/9a1f2499-10b2-4009-b108-c55635636a5d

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
import Definitions.hex_f7.hex_7c.Def_YuHalf_Cert_Data_C4_B0b_Base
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

private theorem c4_B0b_sub_156_p0 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423225693917924448794717253009408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13798281 13798281) (.lf 16402958 16402958)) (.spT (.lf 13783752 13783752) (.lf 16389681 16389681))) (.spC (.spT (.lf 19007634 19007634) (.lf 20192766 20425557)) (.spT (.lf 18995610 18995610) (.lf 20182896 20415687)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_156_p1 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423225693917924448794717253009408, 0, true⟩ ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13769295 13769295) (.lf 16376480 16376480)) (.spT (.lf 13754908 13754908) (.lf 16363353 16363353))) (.spC (.spT (.lf 18983665 18983665) (.lf 20163177 20399392)) (.spT (.lf 18971799 18971799) (.lf 20153327 20389542)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_156_p2 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25514868 25514868) (.lf 30725472 30725472)) (.spT (.lf 25497258 25497258) (.lf 30712888 30712888))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_156_p3 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩ ⟨6277101735386680763835789423225848660429359467251615399936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13740593 13740593) (.lf 16350302 16350302)) (.spT (.lf 13726347 13726347) (.lf 16337324 16337324))) (.spC (.spT (.lf 18960011 18960011) (.lf 20143491 20373862)) (.spT (.lf 18948300 18948300) (.lf 20133655 20364027)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_156_p4 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423225848660429359467251615399936, 0, true⟩ ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13712172 13712172) (.lf 16324420 16324420)) (.spT (.lf 13698066 13698066) (.lf 16311589 16311589))) (.spC (.spT (.lf 18936668 18936668) (.lf 20123819 20349440)) (.spT (.lf 18925112 18925112) (.lf 20113984 20339605)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_156_p5 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩ ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25480002 25480002) (.lf 30700686 30700686)) (.spT (.lf 25463094 25463094) (.lf 30688864 30688864))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_156_p6 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423226003402934270139785977790464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13684029 13684029) (.lf 16298831 16298831)) (.spT (.lf 13670061 13670061) (.lf 16286146 16286146))) (.spC (.spT (.lf 18913633 18913633) (.lf 20099443 20333355)) (.spT (.lf 18902231 18902231) (.lf 20089638 20323550)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_156_p7 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423226003402934270139785977790464, 0, true⟩ ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13656161 13656161) (.lf 16273532 16273532)) (.spT (.lf 13642329 13642329) (.lf 16260990 16260990))) (.spC (.spT (.lf 18890904 18890904) (.lf 20084481 20308462)) (.spT (.lf 18879652 18879652) (.lf 20074679 20298660)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_156_p8 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25446531 25446531) (.lf 30677417 30677417)) (.spT (.lf 25430309 25430309) (.lf 30666342 30666342))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_156_p9 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩ ⟨6277101735386680763835789423226158145439180812320340180992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13628564 13628564) (.lf 16248520 16248520)) (.spT (.lf 13614867 13614867) (.lf 16236120 16236120))) (.spC (.spT (.lf 18868476 18868476) (.lf 20061385 20284430)) (.spT (.lf 18857374 18857374) (.lf 20051599 20274644)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_156_p10 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423226158145439180812320340180992, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13601236 13601236) (.lf 16223791 16223791)) (.spT (.lf 13587672 13587672) (.lf 16211532 16211532))) (.spC (.spT (.lf 18846346 18846346) (.lf 20036730 20264785)) (.spT (.lf 18835392 18835392) (.lf 20026942 20254997)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_156_p11 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25414426 25414426) (.lf 30655635 30655635)) (.spT (.lf 25398877 25398877) (.lf 30645292 30645292))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_156 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13798281 13798281) (.lf 16402958 16402958)) (.spT (.lf 13783752 13783752) (.lf 16389681 16389681))) (.spC (.spT (.lf 19007634 19007634) (.lf 20192766 20425557)) (.spT (.lf 18995610 18995610) (.lf 20182896 20415687)))) (.spT (.spC (.spT (.lf 13769295 13769295) (.lf 16376480 16376480)) (.spT (.lf 13754908 13754908) (.lf 16363353 16363353))) (.spC (.spT (.lf 18983665 18983665) (.lf 20163177 20399392)) (.spT (.lf 18971799 18971799) (.lf 20153327 20389542))))) (.spC (.spT (.lf 25514868 25514868) (.lf 30725472 30725472)) (.spT (.lf 25497258 25497258) (.lf 30712888 30712888)))) (.spT (.spC (.spT (.spC (.spT (.lf 13740593 13740593) (.lf 16350302 16350302)) (.spT (.lf 13726347 13726347) (.lf 16337324 16337324))) (.spC (.spT (.lf 18960011 18960011) (.lf 20143491 20373862)) (.spT (.lf 18948300 18948300) (.lf 20133655 20364027)))) (.spT (.spC (.spT (.lf 13712172 13712172) (.lf 16324420 16324420)) (.spT (.lf 13698066 13698066) (.lf 16311589 16311589))) (.spC (.spT (.lf 18936668 18936668) (.lf 20123819 20349440)) (.spT (.lf 18925112 18925112) (.lf 20113984 20339605))))) (.spC (.spT (.lf 25480002 25480002) (.lf 30700686 30700686)) (.spT (.lf 25463094 25463094) (.lf 30688864 30688864))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13684029 13684029) (.lf 16298831 16298831)) (.spT (.lf 13670061 13670061) (.lf 16286146 16286146))) (.spC (.spT (.lf 18913633 18913633) (.lf 20099443 20333355)) (.spT (.lf 18902231 18902231) (.lf 20089638 20323550)))) (.spT (.spC (.spT (.lf 13656161 13656161) (.lf 16273532 16273532)) (.spT (.lf 13642329 13642329) (.lf 16260990 16260990))) (.spC (.spT (.lf 18890904 18890904) (.lf 20084481 20308462)) (.spT (.lf 18879652 18879652) (.lf 20074679 20298660))))) (.spC (.spT (.lf 25446531 25446531) (.lf 30677417 30677417)) (.spT (.lf 25430309 25430309) (.lf 30666342 30666342)))) (.spT (.spC (.spT (.spC (.spT (.lf 13628564 13628564) (.lf 16248520 16248520)) (.spT (.lf 13614867 13614867) (.lf 16236120 16236120))) (.spC (.spT (.lf 18868476 18868476) (.lf 20061385 20284430)) (.spT (.lf 18857374 18857374) (.lf 20051599 20274644)))) (.spT (.spC (.spT (.lf 13601236 13601236) (.lf 16223791 16223791)) (.spT (.lf 13587672 13587672) (.lf 16211532 16211532))) (.spC (.spT (.lf 18846346 18846346) (.lf 20036730 20264785)) (.spT (.lf 18835392 18835392) (.lf 20026942 20254997))))) (.spC (.spT (.lf 25414426 25414426) (.lf 30655635 30655635)) (.spT (.lf 25398877 25398877) (.lf 30645292 30645292)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225693917924448794717253009408, 0, true⟩) (by decide +kernel) c4_B0b_sub_156_p0 c4_B0b_sub_156_p1) c4_B0b_sub_156_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225848660429359467251615399936, 0, true⟩) (by decide +kernel) c4_B0b_sub_156_p3 c4_B0b_sub_156_p4) c4_B0b_sub_156_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226003402934270139785977790464, 0, true⟩) (by decide +kernel) c4_B0b_sub_156_p6 c4_B0b_sub_156_p7) c4_B0b_sub_156_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226158145439180812320340180992, 0, true⟩) (by decide +kernel) c4_B0b_sub_156_p9 c4_B0b_sub_156_p10) c4_B0b_sub_156_p11)))

private theorem c4_B0b_sub_157_p0 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226312887944091484854702571520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13574173 13574173) (.lf 16199342 16199342)) (.spT (.lf 13560741 13560741) (.lf 16187222 16187222))) (.spC (.spT (.lf 18824511 18824511) (.lf 20021979 20248021)) (.spT (.lf 18813704 18813704) (.lf 20012188 20238230)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_157_p1 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423226312887944091484854702571520, 0, true⟩ ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13547373 13547373) (.lf 16175171 16175171)) (.spT (.lf 13534071 13534071) (.lf 16163188 16163188))) (.spC (.spT (.lf 18802968 18802968) (.lf 19997817 20219943)) (.spT (.lf 18792306 18792306) (.lf 19988053 20210178)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_157_p2 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25383660 25383660) (.lf 30635309 30635309)) (.spT (.lf 25368770 25368770) (.lf 30625684 30625684))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_157_p3 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩ ⟨6277101735386680763835789423226467630449002157389064962048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13520833 13520833) (.lf 16151274 16151274)) (.spT (.lf 13507659 13507659) (.lf 16139427 16139427))) (.spC (.spT (.lf 18781714 18781714) (.lf 19978312 20200509)) (.spT (.lf 18771195 18771195) (.lf 19968557 20190754)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_157_p4 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423226467630449002157389064962048, 0, true⟩ ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13494549 13494549) (.lf 16127648 16127648)) (.spT (.lf 13481503 13481503) (.lf 16115935 16115935))) (.spC (.spT (.lf 18760746 18760746) (.lf 19963387 20180937)) (.spT (.lf 18750368 18750368) (.lf 19953630 20171180)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_157_p5 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩ ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25354205 25354205) (.lf 30616413 30616413)) (.spT (.lf 25339961 25339961) (.lf 30607492 30607492))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_157_p6 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423226622372953912829923427352576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13468519 13468519) (.lf 16104290 16104290)) (.spT (.lf 13455599 13455599) (.lf 16092711 16092711))) (.spC (.spT (.lf 18740061 18740061) (.lf 19939273 20160168)) (.spT (.lf 18729823 18729823) (.lf 19929542 20150437)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_157_p7 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423226622372953912829923427352576, 0, true⟩ ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13442740 13442740) (.lf 16081198 16081198)) (.spT (.lf 13429944 13429944) (.lf 16069750 16069750))) (.spC (.spT (.lf 18719655 18719655) (.lf 19929485 20140616)) (.spT (.lf 18709556 18709556) (.lf 19919763 20130894)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_157_p8 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25326036 25326036) (.lf 30598918 30598918)) (.spT (.lf 25312425 25312425) (.lf 30590688 30590688))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_157_p9 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩ ⟨6277101735386680763835789423226777115458823502457789743104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13417210 13417210) (.lf 16058368 16058368)) (.spT (.lf 13404537 13404537) (.lf 16047051 16047051))) (.spC (.spT (.lf 18699526 18699526) (.lf 19910599 20122280)) (.spT (.lf 18689565 18689565) (.lf 19900877 20112558)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_157_p10 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423226777115458823502457789743104, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13391925 13391925) (.lf 16035798 16035798)) (.spT (.lf 13379374 13379374) (.lf 16024610 16024610))) (.spC (.spT (.lf 18679672 18679672) (.lf 19891193 20104143)) (.spT (.lf 18669846 18669846) (.lf 19881480 20094431)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_157_p11 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25299127 25299127) (.lf 30582798 30582798)) (.spT (.lf 25286137 25286137) (.lf 30575246 30575246))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_157 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13574173 13574173) (.lf 16199342 16199342)) (.spT (.lf 13560741 13560741) (.lf 16187222 16187222))) (.spC (.spT (.lf 18824511 18824511) (.lf 20021979 20248021)) (.spT (.lf 18813704 18813704) (.lf 20012188 20238230)))) (.spT (.spC (.spT (.lf 13547373 13547373) (.lf 16175171 16175171)) (.spT (.lf 13534071 13534071) (.lf 16163188 16163188))) (.spC (.spT (.lf 18802968 18802968) (.lf 19997817 20219943)) (.spT (.lf 18792306 18792306) (.lf 19988053 20210178))))) (.spC (.spT (.lf 25383660 25383660) (.lf 30635309 30635309)) (.spT (.lf 25368770 25368770) (.lf 30625684 30625684)))) (.spT (.spC (.spT (.spC (.spT (.lf 13520833 13520833) (.lf 16151274 16151274)) (.spT (.lf 13507659 13507659) (.lf 16139427 16139427))) (.spC (.spT (.lf 18781714 18781714) (.lf 19978312 20200509)) (.spT (.lf 18771195 18771195) (.lf 19968557 20190754)))) (.spT (.spC (.spT (.lf 13494549 13494549) (.lf 16127648 16127648)) (.spT (.lf 13481503 13481503) (.lf 16115935 16115935))) (.spC (.spT (.lf 18760746 18760746) (.lf 19963387 20180937)) (.spT (.lf 18750368 18750368) (.lf 19953630 20171180))))) (.spC (.spT (.lf 25354205 25354205) (.lf 30616413 30616413)) (.spT (.lf 25339961 25339961) (.lf 30607492 30607492))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13468519 13468519) (.lf 16104290 16104290)) (.spT (.lf 13455599 13455599) (.lf 16092711 16092711))) (.spC (.spT (.lf 18740061 18740061) (.lf 19939273 20160168)) (.spT (.lf 18729823 18729823) (.lf 19929542 20150437)))) (.spT (.spC (.spT (.lf 13442740 13442740) (.lf 16081198 16081198)) (.spT (.lf 13429944 13429944) (.lf 16069750 16069750))) (.spC (.spT (.lf 18719655 18719655) (.lf 19929485 20140616)) (.spT (.lf 18709556 18709556) (.lf 19919763 20130894))))) (.spC (.spT (.lf 25326036 25326036) (.lf 30598918 30598918)) (.spT (.lf 25312425 25312425) (.lf 30590688 30590688)))) (.spT (.spC (.spT (.spC (.spT (.lf 13417210 13417210) (.lf 16058368 16058368)) (.spT (.lf 13404537 13404537) (.lf 16047051 16047051))) (.spC (.spT (.lf 18699526 18699526) (.lf 19910599 20122280)) (.spT (.lf 18689565 18689565) (.lf 19900877 20112558)))) (.spT (.spC (.spT (.lf 13391925 13391925) (.lf 16035798 16035798)) (.spT (.lf 13379374 13379374) (.lf 16024610 16024610))) (.spC (.spT (.lf 18679672 18679672) (.lf 19891193 20104143)) (.spT (.lf 18669846 18669846) (.lf 19881480 20094431))))) (.spC (.spT (.lf 25299127 25299127) (.lf 30582798 30582798)) (.spT (.lf 25286137 25286137) (.lf 30575246 30575246)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226312887944091484854702571520, 0, true⟩) (by decide +kernel) c4_B0b_sub_157_p0 c4_B0b_sub_157_p1) c4_B0b_sub_157_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226467630449002157389064962048, 0, true⟩) (by decide +kernel) c4_B0b_sub_157_p3 c4_B0b_sub_157_p4) c4_B0b_sub_157_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226622372953912829923427352576, 0, true⟩) (by decide +kernel) c4_B0b_sub_157_p6 c4_B0b_sub_157_p7) c4_B0b_sub_157_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226777115458823502457789743104, 0, true⟩) (by decide +kernel) c4_B0b_sub_157_p9 c4_B0b_sub_157_p10) c4_B0b_sub_157_p11)))

private theorem c4_B0b_sub_158_p0 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423226931857963734174992152133632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13366883 13366883) (.lf 16013486 16013486)) (.spT (.lf 13354452 13354452) (.lf 16002425 16002425))) (.spC (.spT (.lf 18660088 18660088) (.lf 19871758 20084846)) (.spT (.lf 18650398 18650398) (.lf 19862060 20075148)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_158_p1 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423226931857963734174992152133632, 0, true⟩ ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13342081 13342081) (.lf 15991428 15991428)) (.spT (.lf 13329770 13329770) (.lf 15980493 15980493))) (.spC (.spT (.lf 18640774 18640774) (.lf 19852371 20065426)) (.spT (.lf 18631216 18631216) (.lf 19842682 20055737)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_158_p2 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25273453 25273453) (.lf 30568028 30568028)) (.spT (.lf 25261072 25261072) (.lf 30561141 30561141))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_158_p3 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩ ⟨6277101735386680763835789423227086600468644847526514524160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13317517 13317517) (.lf 15969621 15969621)) (.spT (.lf 13305324 13305324) (.lf 15958811 15958811))) (.spC (.spT (.lf 18621725 18621725) (.lf 19832979 20052597)) (.spT (.lf 18612299 18612299) (.lf 19832979 20042923)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_158_p4 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423227086600468644847526514524160, 0, true⟩ ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13293189 13293189) (.lf 15948064 15948064)) (.spT (.lf 13281112 13281112) (.lf 15937378 15937378))) (.spC (.spT (.lf 18602939 18602939) (.lf 19818149 20029338)) (.spT (.lf 18593644 18593644) (.lf 19808467 20019657)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_158_p5 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩ ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25248992 25248992) (.lf 30554582 30554582)) (.spT (.lf 25237209 25237209) (.lf 30548349 30548349))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_158_p6 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423227241342973555520060876914688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13269093 13269093) (.lf 15926753 15926753)) (.spT (.lf 13257131 13257131) (.lf 15916190 15916190))) (.spC (.spT (.lf 18584414 18584414) (.lf 19806257 20016827)) (.spT (.lf 18575248 18575248) (.lf 19796586 20007156)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_158_p7 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423227241342973555520060876914688, 0, true⟩ ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13245227 13245227) (.lf 15905687 15905687)) (.spT (.lf 13233380 13233380) (.lf 15895244 15895244))) (.spC (.spT (.lf 18566146 18566146) (.lf 19786944 19997481)) (.spT (.lf 18557109 18557109) (.lf 19777282 19987819)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_158_p8 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25225720 25225720) (.lf 30542438 30542438)) (.spT (.lf 25214523 25214523) (.lf 30536846 30536846))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_158_p9 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩ ⟨6277101735386680763835789423227396085478466192595239305216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13221589 13221589) (.lf 15884862 15884862)) (.spT (.lf 13209855 13209855) (.lf 15874539 15874539))) (.spC (.spT (.lf 18548134 18548134) (.lf 19769835 19979753)) (.spT (.lf 18539223 18539223) (.lf 19760182 19970099)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_158_p10 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423227396085478466192595239305216, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13198177 13198177) (.lf 15864276 15864276)) (.spT (.lf 13186555 13186555) (.lf 15854072 15854072))) (.spC (.spT (.lf 18530375 18530375) (.lf 19757520 19966114)) (.spT (.lf 18521590 18521590) (.lf 19747873 19956467)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_158_p11 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25203616 25203616) (.lf 30531571 30531571)) (.spT (.lf 25192995 25192995) (.lf 30526610 30526610))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_158 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13366883 13366883) (.lf 16013486 16013486)) (.spT (.lf 13354452 13354452) (.lf 16002425 16002425))) (.spC (.spT (.lf 18660088 18660088) (.lf 19871758 20084846)) (.spT (.lf 18650398 18650398) (.lf 19862060 20075148)))) (.spT (.spC (.spT (.lf 13342081 13342081) (.lf 15991428 15991428)) (.spT (.lf 13329770 13329770) (.lf 15980493 15980493))) (.spC (.spT (.lf 18640774 18640774) (.lf 19852371 20065426)) (.spT (.lf 18631216 18631216) (.lf 19842682 20055737))))) (.spC (.spT (.lf 25273453 25273453) (.lf 30568028 30568028)) (.spT (.lf 25261072 25261072) (.lf 30561141 30561141)))) (.spT (.spC (.spT (.spC (.spT (.lf 13317517 13317517) (.lf 15969621 15969621)) (.spT (.lf 13305324 13305324) (.lf 15958811 15958811))) (.spC (.spT (.lf 18621725 18621725) (.lf 19832979 20052597)) (.spT (.lf 18612299 18612299) (.lf 19832979 20042923)))) (.spT (.spC (.spT (.lf 13293189 13293189) (.lf 15948064 15948064)) (.spT (.lf 13281112 13281112) (.lf 15937378 15937378))) (.spC (.spT (.lf 18602939 18602939) (.lf 19818149 20029338)) (.spT (.lf 18593644 18593644) (.lf 19808467 20019657))))) (.spC (.spT (.lf 25248992 25248992) (.lf 30554582 30554582)) (.spT (.lf 25237209 25237209) (.lf 30548349 30548349))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13269093 13269093) (.lf 15926753 15926753)) (.spT (.lf 13257131 13257131) (.lf 15916190 15916190))) (.spC (.spT (.lf 18584414 18584414) (.lf 19806257 20016827)) (.spT (.lf 18575248 18575248) (.lf 19796586 20007156)))) (.spT (.spC (.spT (.lf 13245227 13245227) (.lf 15905687 15905687)) (.spT (.lf 13233380 13233380) (.lf 15895244 15895244))) (.spC (.spT (.lf 18566146 18566146) (.lf 19786944 19997481)) (.spT (.lf 18557109 18557109) (.lf 19777282 19987819))))) (.spC (.spT (.lf 25225720 25225720) (.lf 30542438 30542438)) (.spT (.lf 25214523 25214523) (.lf 30536846 30536846)))) (.spT (.spC (.spT (.spC (.spT (.lf 13221589 13221589) (.lf 15884862 15884862)) (.spT (.lf 13209855 13209855) (.lf 15874539 15874539))) (.spC (.spT (.lf 18548134 18548134) (.lf 19769835 19979753)) (.spT (.lf 18539223 18539223) (.lf 19760182 19970099)))) (.spT (.spC (.spT (.lf 13198177 13198177) (.lf 15864276 15864276)) (.spT (.lf 13186555 13186555) (.lf 15854072 15854072))) (.spC (.spT (.lf 18530375 18530375) (.lf 19757520 19966114)) (.spT (.lf 18521590 18521590) (.lf 19747873 19956467))))) (.spC (.spT (.lf 25203616 25203616) (.lf 30531571 30531571)) (.spT (.lf 25192995 25192995) (.lf 30526610 30526610)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226931857963734174992152133632, 0, true⟩) (by decide +kernel) c4_B0b_sub_158_p0 c4_B0b_sub_158_p1) c4_B0b_sub_158_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227086600468644847526514524160, 0, true⟩) (by decide +kernel) c4_B0b_sub_158_p3 c4_B0b_sub_158_p4) c4_B0b_sub_158_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227241342973555520060876914688, 0, true⟩) (by decide +kernel) c4_B0b_sub_158_p6 c4_B0b_sub_158_p7) c4_B0b_sub_158_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227396085478466192595239305216, 0, true⟩) (by decide +kernel) c4_B0b_sub_158_p9 c4_B0b_sub_158_p10) c4_B0b_sub_158_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13798281 13798281) (.lf 16402958 16402958)) (.spT (.lf 13783752 13783752) (.lf 16389681 16389681))) (.spC (.spT (.lf 19007634 19007634) (.lf 20192766 20425557)) (.spT (.lf 18995610 18995610) (.lf 20182896 20415687)))) (.spT (.spC (.spT (.lf 13769295 13769295) (.lf 16376480 16376480)) (.spT (.lf 13754908 13754908) (.lf 16363353 16363353))) (.spC (.spT (.lf 18983665 18983665) (.lf 20163177 20399392)) (.spT (.lf 18971799 18971799) (.lf 20153327 20389542))))) (.spC (.spT (.lf 25514868 25514868) (.lf 30725472 30725472)) (.spT (.lf 25497258 25497258) (.lf 30712888 30712888)))) (.spT (.spC (.spT (.spC (.spT (.lf 13740593 13740593) (.lf 16350302 16350302)) (.spT (.lf 13726347 13726347) (.lf 16337324 16337324))) (.spC (.spT (.lf 18960011 18960011) (.lf 20143491 20373862)) (.spT (.lf 18948300 18948300) (.lf 20133655 20364027)))) (.spT (.spC (.spT (.lf 13712172 13712172) (.lf 16324420 16324420)) (.spT (.lf 13698066 13698066) (.lf 16311589 16311589))) (.spC (.spT (.lf 18936668 18936668) (.lf 20123819 20349440)) (.spT (.lf 18925112 18925112) (.lf 20113984 20339605))))) (.spC (.spT (.lf 25480002 25480002) (.lf 30700686 30700686)) (.spT (.lf 25463094 25463094) (.lf 30688864 30688864))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13684029 13684029) (.lf 16298831 16298831)) (.spT (.lf 13670061 13670061) (.lf 16286146 16286146))) (.spC (.spT (.lf 18913633 18913633) (.lf 20099443 20333355)) (.spT (.lf 18902231 18902231) (.lf 20089638 20323550)))) (.spT (.spC (.spT (.lf 13656161 13656161) (.lf 16273532 16273532)) (.spT (.lf 13642329 13642329) (.lf 16260990 16260990))) (.spC (.spT (.lf 18890904 18890904) (.lf 20084481 20308462)) (.spT (.lf 18879652 18879652) (.lf 20074679 20298660))))) (.spC (.spT (.lf 25446531 25446531) (.lf 30677417 30677417)) (.spT (.lf 25430309 25430309) (.lf 30666342 30666342)))) (.spT (.spC (.spT (.spC (.spT (.lf 13628564 13628564) (.lf 16248520 16248520)) (.spT (.lf 13614867 13614867) (.lf 16236120 16236120))) (.spC (.spT (.lf 18868476 18868476) (.lf 20061385 20284430)) (.spT (.lf 18857374 18857374) (.lf 20051599 20274644)))) (.spT (.spC (.spT (.lf 13601236 13601236) (.lf 16223791 16223791)) (.spT (.lf 13587672 13587672) (.lf 16211532 16211532))) (.spC (.spT (.lf 18846346 18846346) (.lf 20036730 20264785)) (.spT (.lf 18835392 18835392) (.lf 20026942 20254997))))) (.spC (.spT (.lf 25414426 25414426) (.lf 30655635 30655635)) (.spT (.lf 25398877 25398877) (.lf 30645292 30645292)))))) = true) ∧
    (evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13574173 13574173) (.lf 16199342 16199342)) (.spT (.lf 13560741 13560741) (.lf 16187222 16187222))) (.spC (.spT (.lf 18824511 18824511) (.lf 20021979 20248021)) (.spT (.lf 18813704 18813704) (.lf 20012188 20238230)))) (.spT (.spC (.spT (.lf 13547373 13547373) (.lf 16175171 16175171)) (.spT (.lf 13534071 13534071) (.lf 16163188 16163188))) (.spC (.spT (.lf 18802968 18802968) (.lf 19997817 20219943)) (.spT (.lf 18792306 18792306) (.lf 19988053 20210178))))) (.spC (.spT (.lf 25383660 25383660) (.lf 30635309 30635309)) (.spT (.lf 25368770 25368770) (.lf 30625684 30625684)))) (.spT (.spC (.spT (.spC (.spT (.lf 13520833 13520833) (.lf 16151274 16151274)) (.spT (.lf 13507659 13507659) (.lf 16139427 16139427))) (.spC (.spT (.lf 18781714 18781714) (.lf 19978312 20200509)) (.spT (.lf 18771195 18771195) (.lf 19968557 20190754)))) (.spT (.spC (.spT (.lf 13494549 13494549) (.lf 16127648 16127648)) (.spT (.lf 13481503 13481503) (.lf 16115935 16115935))) (.spC (.spT (.lf 18760746 18760746) (.lf 19963387 20180937)) (.spT (.lf 18750368 18750368) (.lf 19953630 20171180))))) (.spC (.spT (.lf 25354205 25354205) (.lf 30616413 30616413)) (.spT (.lf 25339961 25339961) (.lf 30607492 30607492))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13468519 13468519) (.lf 16104290 16104290)) (.spT (.lf 13455599 13455599) (.lf 16092711 16092711))) (.spC (.spT (.lf 18740061 18740061) (.lf 19939273 20160168)) (.spT (.lf 18729823 18729823) (.lf 19929542 20150437)))) (.spT (.spC (.spT (.lf 13442740 13442740) (.lf 16081198 16081198)) (.spT (.lf 13429944 13429944) (.lf 16069750 16069750))) (.spC (.spT (.lf 18719655 18719655) (.lf 19929485 20140616)) (.spT (.lf 18709556 18709556) (.lf 19919763 20130894))))) (.spC (.spT (.lf 25326036 25326036) (.lf 30598918 30598918)) (.spT (.lf 25312425 25312425) (.lf 30590688 30590688)))) (.spT (.spC (.spT (.spC (.spT (.lf 13417210 13417210) (.lf 16058368 16058368)) (.spT (.lf 13404537 13404537) (.lf 16047051 16047051))) (.spC (.spT (.lf 18699526 18699526) (.lf 19910599 20122280)) (.spT (.lf 18689565 18689565) (.lf 19900877 20112558)))) (.spT (.spC (.spT (.lf 13391925 13391925) (.lf 16035798 16035798)) (.spT (.lf 13379374 13379374) (.lf 16024610 16024610))) (.spC (.spT (.lf 18679672 18679672) (.lf 19891193 20104143)) (.spT (.lf 18669846 18669846) (.lf 19881480 20094431))))) (.spC (.spT (.lf 25299127 25299127) (.lf 30582798 30582798)) (.spT (.lf 25286137 25286137) (.lf 30575246 30575246)))))) = true) ∧
    (evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13366883 13366883) (.lf 16013486 16013486)) (.spT (.lf 13354452 13354452) (.lf 16002425 16002425))) (.spC (.spT (.lf 18660088 18660088) (.lf 19871758 20084846)) (.spT (.lf 18650398 18650398) (.lf 19862060 20075148)))) (.spT (.spC (.spT (.lf 13342081 13342081) (.lf 15991428 15991428)) (.spT (.lf 13329770 13329770) (.lf 15980493 15980493))) (.spC (.spT (.lf 18640774 18640774) (.lf 19852371 20065426)) (.spT (.lf 18631216 18631216) (.lf 19842682 20055737))))) (.spC (.spT (.lf 25273453 25273453) (.lf 30568028 30568028)) (.spT (.lf 25261072 25261072) (.lf 30561141 30561141)))) (.spT (.spC (.spT (.spC (.spT (.lf 13317517 13317517) (.lf 15969621 15969621)) (.spT (.lf 13305324 13305324) (.lf 15958811 15958811))) (.spC (.spT (.lf 18621725 18621725) (.lf 19832979 20052597)) (.spT (.lf 18612299 18612299) (.lf 19832979 20042923)))) (.spT (.spC (.spT (.lf 13293189 13293189) (.lf 15948064 15948064)) (.spT (.lf 13281112 13281112) (.lf 15937378 15937378))) (.spC (.spT (.lf 18602939 18602939) (.lf 19818149 20029338)) (.spT (.lf 18593644 18593644) (.lf 19808467 20019657))))) (.spC (.spT (.lf 25248992 25248992) (.lf 30554582 30554582)) (.spT (.lf 25237209 25237209) (.lf 30548349 30548349))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13269093 13269093) (.lf 15926753 15926753)) (.spT (.lf 13257131 13257131) (.lf 15916190 15916190))) (.spC (.spT (.lf 18584414 18584414) (.lf 19806257 20016827)) (.spT (.lf 18575248 18575248) (.lf 19796586 20007156)))) (.spT (.spC (.spT (.lf 13245227 13245227) (.lf 15905687 15905687)) (.spT (.lf 13233380 13233380) (.lf 15895244 15895244))) (.spC (.spT (.lf 18566146 18566146) (.lf 19786944 19997481)) (.spT (.lf 18557109 18557109) (.lf 19777282 19987819))))) (.spC (.spT (.lf 25225720 25225720) (.lf 30542438 30542438)) (.spT (.lf 25214523 25214523) (.lf 30536846 30536846)))) (.spT (.spC (.spT (.spC (.spT (.lf 13221589 13221589) (.lf 15884862 15884862)) (.spT (.lf 13209855 13209855) (.lf 15874539 15874539))) (.spC (.spT (.lf 18548134 18548134) (.lf 19769835 19979753)) (.spT (.lf 18539223 18539223) (.lf 19760182 19970099)))) (.spT (.spC (.spT (.lf 13198177 13198177) (.lf 15864276 15864276)) (.spT (.lf 13186555 13186555) (.lf 15854072 15854072))) (.spC (.spT (.lf 18530375 18530375) (.lf 19757520 19966114)) (.spT (.lf 18521590 18521590) (.lf 19747873 19956467))))) (.spC (.spT (.lf 25203616 25203616) (.lf 30531571 30531571)) (.spT (.lf 25192995 25192995) (.lf 30526610 30526610)))))) = true) :=
  ⟨c4_B0b_sub_156, c4_B0b_sub_157, c4_B0b_sub_158⟩

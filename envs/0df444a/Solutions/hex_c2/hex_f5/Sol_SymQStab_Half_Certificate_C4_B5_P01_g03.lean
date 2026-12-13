-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B5_P01_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:46:05.323988+00:00
-- url     : https://prove2.me/submissions/27a9411e-0b46-4a51-a115-49f4fd20898e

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

private theorem c4_B5_sub_39_p0 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12000755 16007458) (.lf 14491478 19347290)) (.spT (.lf 11971570 15966241) (.lf 14456236 19297952))) (.lf 24463680 32669404)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_39_p1 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩ ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11954037 15922335) (.lf 14435063 19249166)) (.spT (.lf 11919083 15875786) (.lf 14392855 19192889))) (.lf 24415946 32580459)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_39_p2 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11867748 15807197) (.lf 14364744 19145878)) (.spT (.lf 11816567 15736619) (.lf 14336688 19096780))) (.lf 24344461 32466196)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_39_p3 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11793510 15703387) (.lf 14308714 19056992)) (.spT (.lf 11770454 15653996) (.lf 14280740 19001044))) (.lf 24423974 32352310)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_39_p4 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11736058 15615671) (.lf 14239009 18952939)) (.spT (.lf 11713047 15580335) (.lf 14211090 18911059))) (.lf 24376479 32264282)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_39_p5 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩ ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11648022 15481986) (.lf 14199493 18865459)) (.spT (.lf 11614095 15436697) (.lf 14158135 18810315))) (.lf 24328915 32176200)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_39_p6 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11591423 15410631) (.lf 14130496 18777664)) (.spT (.lf 11568871 15362200) (.lf 14103005 18722681))) (.lf 24257801 32362722)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_39_p7 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11546298 15327713) (.lf 14075487 18681637)) (.spT (.lf 11523791 15286235) (.lf 14048049 18633622))) (.lf 24210468 32274486)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_39_p8 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11452356 15206213) (.lf 14027767 18603563)) (.spT (.lf 11446155 15175100) (.lf 13986710 18562506))) (.lf 24151927 32184071)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_39_p9 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩ ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11407719 15130814) (.lf 13973091 18514922)) (.spT (.lf 11385416 15096453) (.lf 13945773 18473945))) (.lf 24104824 31947467)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_39_p10 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11368774 15057256) (.lf 13925388 18429811)) (.spT (.lf 11346526 14995834) (.lf 13898137 18388934))) (.lf 24046038 32005281)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_39_p11 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11324740 14955918) (.lf 13871452 18342503)) (.spT (.lf 11275732 14895085) (.lf 13844544 18302140))) (.lf 23999118 31917815)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_39_p12 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11226743 14863609) (.lf 13817529 18264016)) (.spT (.lf 11231857 14829934) (.lf 13790673 18223732))) (.lf 24100144 31839695)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_39_p13 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11209941 14796101) (.lf 13763764 18183277)) (.spT (.lf 11172170 14739038) (.lf 13750363 18149772))) (.lf 24053119 31752570)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_39_p14 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11150370 14707887) (.lf 13723533 18111966)) (.spT (.lf 11115259 14661020) (.lf 13696781 18071839))) (.lf 24006186 31674846)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_39_p15 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11085631 14625794) (.lf 13676730 18031620)) (.spT (.lf 11071903 14587407) (.lf 13643356 17998246))) (.lf 23959345 31588060)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_39 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12000755 16007458) (.lf 14491478 19347290)) (.spT (.lf 11971570 15966241) (.lf 14456236 19297952))) (.lf 24463680 32669404)) (.spT (.spC (.spT (.lf 11954037 15922335) (.lf 14435063 19249166)) (.spT (.lf 11919083 15875786) (.lf 14392855 19192889))) (.lf 24415946 32580459))) (.spC (.spT (.spC (.spT (.lf 11867748 15807197) (.lf 14364744 19145878)) (.spT (.lf 11816567 15736619) (.lf 14336688 19096780))) (.lf 24344461 32466196)) (.spT (.spC (.spT (.lf 11793510 15703387) (.lf 14308714 19056992)) (.spT (.lf 11770454 15653996) (.lf 14280740 19001044))) (.lf 24423974 32352310)))) (.spC (.spC (.spT (.spC (.spT (.lf 11736058 15615671) (.lf 14239009 18952939)) (.spT (.lf 11713047 15580335) (.lf 14211090 18911059))) (.lf 24376479 32264282)) (.spT (.spC (.spT (.lf 11648022 15481986) (.lf 14199493 18865459)) (.spT (.lf 11614095 15436697) (.lf 14158135 18810315))) (.lf 24328915 32176200))) (.spC (.spT (.spC (.spT (.lf 11591423 15410631) (.lf 14130496 18777664)) (.spT (.lf 11568871 15362200) (.lf 14103005 18722681))) (.lf 24257801 32362722)) (.spT (.spC (.spT (.lf 11546298 15327713) (.lf 14075487 18681637)) (.spT (.lf 11523791 15286235) (.lf 14048049 18633622))) (.lf 24210468 32274486))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11452356 15206213) (.lf 14027767 18603563)) (.spT (.lf 11446155 15175100) (.lf 13986710 18562506))) (.lf 24151927 32184071)) (.spT (.spC (.spT (.lf 11407719 15130814) (.lf 13973091 18514922)) (.spT (.lf 11385416 15096453) (.lf 13945773 18473945))) (.lf 24104824 31947467))) (.spC (.spT (.spC (.spT (.lf 11368774 15057256) (.lf 13925388 18429811)) (.spT (.lf 11346526 14995834) (.lf 13898137 18388934))) (.lf 24046038 32005281)) (.spT (.spC (.spT (.lf 11324740 14955918) (.lf 13871452 18342503)) (.spT (.lf 11275732 14895085) (.lf 13844544 18302140))) (.lf 23999118 31917815)))) (.spC (.spC (.spT (.spC (.spT (.lf 11226743 14863609) (.lf 13817529 18264016)) (.spT (.lf 11231857 14829934) (.lf 13790673 18223732))) (.lf 24100144 31839695)) (.spT (.spC (.spT (.lf 11209941 14796101) (.lf 13763764 18183277)) (.spT (.lf 11172170 14739038) (.lf 13750363 18149772))) (.lf 24053119 31752570))) (.spC (.spT (.spC (.spT (.lf 11150370 14707887) (.lf 13723533 18111966)) (.spT (.lf 11115259 14661020) (.lf 13696781 18071839))) (.lf 24006186 31674846)) (.spT (.spC (.spT (.lf 11085631 14625794) (.lf 13676730 18031620)) (.spT (.lf 11071903 14587407) (.lf 13643356 17998246))) (.lf 23959345 31588060)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩) (by decide +kernel) c4_B5_sub_39_p0 c4_B5_sub_39_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩) (by decide +kernel) c4_B5_sub_39_p2 c4_B5_sub_39_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩) (by decide +kernel) c4_B5_sub_39_p4 c4_B5_sub_39_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩) (by decide +kernel) c4_B5_sub_39_p6 c4_B5_sub_39_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩) (by decide +kernel) c4_B5_sub_39_p8 c4_B5_sub_39_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩) (by decide +kernel) c4_B5_sub_39_p10 c4_B5_sub_39_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩) (by decide +kernel) c4_B5_sub_39_p12 c4_B5_sub_39_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩) (by decide +kernel) c4_B5_sub_39_p14 c4_B5_sub_39_p15))))

private theorem c4_B5_sub_40_p0 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11048585 14549656) (.lf 13631026 17957412)) (.spT (.lf 11011188 14499741) (.lf 13617701 17930763))) (.lf 23914291 31521815)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_40_p1 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10984316 14467308) (.lf 13584468 17889957)) (.spT (.lf 10962799 14434097) (.lf 13557857 17850042))) (.lf 23879295 31594313)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_40_p2 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10946677 14401577) (.lf 13537919 17812498)) (.spT (.lf 10930657 14347147) (.lf 13518108 17779479))) (.lf 23905841 31516906)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_40_p3 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10909321 14315689) (.lf 13491721 17741322)) (.spT (.lf 10846007 14292661) (.lf 13478533 17714945))) (.lf 23870840 31452041)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_40_p4 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10824782 14261967) (.lf 13452156 17677553)) (.spT (.lf 10803598 14202941) (.lf 13425831 17638066))) (.lf 23824126 31374604)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_40_p5 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 10792590 14178339) (.lf 10792590 14162529)) (.lf 13412151 17609963)) (.spT (.spC (.lf 10771552 14145811) (.spT (.lf 11179565 11179565) (.lf 10766293 14124773))) (.lf 13386006 17570746))) (.lf 23862012 31373645)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_40_p6 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423212250662810334118294520332288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11164056 11164056) (.lf 10755766 14109062)) (.spT (.lf 11148612 11148612) (.lf 10745262 14093306))) (.lf 13366389 17539328)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_40_p7 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423212250662810334118294520332288, 0, true⟩ ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11133233 11133233) (.lf 10734766 14076210)) (.spT (.lf 11117917 11117917) (.lf 10724278 14055233))) (.lf 13346809 17506696)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_40_p8 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 23827040 31308944) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_40_p9 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423212289348436561786428110929920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11102665 11102665) (.lf 10708581 14037781)) (.spT (.lf 11087476 11087476) (.lf 10698103 14016824))) (.lf 13333794 17475399)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_40_p10 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423212289348436561786428110929920, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11072349 11072349) (.lf 10687646 14005399)) (.spT (.lf 11057285 11057285) (.lf 10677188 13984484))) (.lf 13307726 17436297)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_40_p11 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 23792172 31244416) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_40 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11048585 14549656) (.lf 13631026 17957412)) (.spT (.lf 11011188 14499741) (.lf 13617701 17930763))) (.lf 23914291 31521815)) (.spT (.spC (.spT (.lf 10984316 14467308) (.lf 13584468 17889957)) (.spT (.lf 10962799 14434097) (.lf 13557857 17850042))) (.lf 23879295 31594313))) (.spC (.spT (.spC (.spT (.lf 10946677 14401577) (.lf 13537919 17812498)) (.spT (.lf 10930657 14347147) (.lf 13518108 17779479))) (.lf 23905841 31516906)) (.spT (.spC (.spT (.lf 10909321 14315689) (.lf 13491721 17741322)) (.spT (.lf 10846007 14292661) (.lf 13478533 17714945))) (.lf 23870840 31452041)))) (.spC (.spC (.spT (.spC (.spT (.lf 10824782 14261967) (.lf 13452156 17677553)) (.spT (.lf 10803598 14202941) (.lf 13425831 17638066))) (.lf 23824126 31374604)) (.spT (.spC (.spT (.spC (.lf 10792590 14178339) (.lf 10792590 14162529)) (.lf 13412151 17609963)) (.spT (.spC (.lf 10771552 14145811) (.spT (.lf 11179565 11179565) (.lf 10766293 14124773))) (.lf 13386006 17570746))) (.lf 23862012 31373645))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11164056 11164056) (.lf 10755766 14109062)) (.spT (.lf 11148612 11148612) (.lf 10745262 14093306))) (.lf 13366389 17539328)) (.spT (.spC (.spT (.lf 11133233 11133233) (.lf 10734766 14076210)) (.spT (.lf 11117917 11117917) (.lf 10724278 14055233))) (.lf 13346809 17506696))) (.lf 23827040 31308944)) (.spT (.spC (.spT (.spC (.spT (.lf 11102665 11102665) (.lf 10708581 14037781)) (.spT (.lf 11087476 11087476) (.lf 10698103 14016824))) (.lf 13333794 17475399)) (.spT (.spC (.spT (.lf 11072349 11072349) (.lf 10687646 14005399)) (.spT (.lf 11057285 11057285) (.lf 10677188 13984484))) (.lf 13307726 17436297))) (.lf 23792172 31244416))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩) (by decide +kernel) c4_B5_sub_40_p0 c4_B5_sub_40_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩) (by decide +kernel) c4_B5_sub_40_p2 c4_B5_sub_40_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩) (by decide +kernel) c4_B5_sub_40_p4 c4_B5_sub_40_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212250662810334118294520332288, 0, true⟩) (by decide +kernel) c4_B5_sub_40_p6 c4_B5_sub_40_p7) c4_B5_sub_40_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212289348436561786428110929920, 0, true⟩) (by decide +kernel) c4_B5_sub_40_p9 c4_B5_sub_40_p10) c4_B5_sub_40_p11))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12000755 16007458) (.lf 14491478 19347290)) (.spT (.lf 11971570 15966241) (.lf 14456236 19297952))) (.lf 24463680 32669404)) (.spT (.spC (.spT (.lf 11954037 15922335) (.lf 14435063 19249166)) (.spT (.lf 11919083 15875786) (.lf 14392855 19192889))) (.lf 24415946 32580459))) (.spC (.spT (.spC (.spT (.lf 11867748 15807197) (.lf 14364744 19145878)) (.spT (.lf 11816567 15736619) (.lf 14336688 19096780))) (.lf 24344461 32466196)) (.spT (.spC (.spT (.lf 11793510 15703387) (.lf 14308714 19056992)) (.spT (.lf 11770454 15653996) (.lf 14280740 19001044))) (.lf 24423974 32352310)))) (.spC (.spC (.spT (.spC (.spT (.lf 11736058 15615671) (.lf 14239009 18952939)) (.spT (.lf 11713047 15580335) (.lf 14211090 18911059))) (.lf 24376479 32264282)) (.spT (.spC (.spT (.lf 11648022 15481986) (.lf 14199493 18865459)) (.spT (.lf 11614095 15436697) (.lf 14158135 18810315))) (.lf 24328915 32176200))) (.spC (.spT (.spC (.spT (.lf 11591423 15410631) (.lf 14130496 18777664)) (.spT (.lf 11568871 15362200) (.lf 14103005 18722681))) (.lf 24257801 32362722)) (.spT (.spC (.spT (.lf 11546298 15327713) (.lf 14075487 18681637)) (.spT (.lf 11523791 15286235) (.lf 14048049 18633622))) (.lf 24210468 32274486))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11452356 15206213) (.lf 14027767 18603563)) (.spT (.lf 11446155 15175100) (.lf 13986710 18562506))) (.lf 24151927 32184071)) (.spT (.spC (.spT (.lf 11407719 15130814) (.lf 13973091 18514922)) (.spT (.lf 11385416 15096453) (.lf 13945773 18473945))) (.lf 24104824 31947467))) (.spC (.spT (.spC (.spT (.lf 11368774 15057256) (.lf 13925388 18429811)) (.spT (.lf 11346526 14995834) (.lf 13898137 18388934))) (.lf 24046038 32005281)) (.spT (.spC (.spT (.lf 11324740 14955918) (.lf 13871452 18342503)) (.spT (.lf 11275732 14895085) (.lf 13844544 18302140))) (.lf 23999118 31917815)))) (.spC (.spC (.spT (.spC (.spT (.lf 11226743 14863609) (.lf 13817529 18264016)) (.spT (.lf 11231857 14829934) (.lf 13790673 18223732))) (.lf 24100144 31839695)) (.spT (.spC (.spT (.lf 11209941 14796101) (.lf 13763764 18183277)) (.spT (.lf 11172170 14739038) (.lf 13750363 18149772))) (.lf 24053119 31752570))) (.spC (.spT (.spC (.spT (.lf 11150370 14707887) (.lf 13723533 18111966)) (.spT (.lf 11115259 14661020) (.lf 13696781 18071839))) (.lf 24006186 31674846)) (.spT (.spC (.spT (.lf 11085631 14625794) (.lf 13676730 18031620)) (.spT (.lf 11071903 14587407) (.lf 13643356 17998246))) (.lf 23959345 31588060)))))) = true) ∧
    (evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11048585 14549656) (.lf 13631026 17957412)) (.spT (.lf 11011188 14499741) (.lf 13617701 17930763))) (.lf 23914291 31521815)) (.spT (.spC (.spT (.lf 10984316 14467308) (.lf 13584468 17889957)) (.spT (.lf 10962799 14434097) (.lf 13557857 17850042))) (.lf 23879295 31594313))) (.spC (.spT (.spC (.spT (.lf 10946677 14401577) (.lf 13537919 17812498)) (.spT (.lf 10930657 14347147) (.lf 13518108 17779479))) (.lf 23905841 31516906)) (.spT (.spC (.spT (.lf 10909321 14315689) (.lf 13491721 17741322)) (.spT (.lf 10846007 14292661) (.lf 13478533 17714945))) (.lf 23870840 31452041)))) (.spC (.spC (.spT (.spC (.spT (.lf 10824782 14261967) (.lf 13452156 17677553)) (.spT (.lf 10803598 14202941) (.lf 13425831 17638066))) (.lf 23824126 31374604)) (.spT (.spC (.spT (.spC (.lf 10792590 14178339) (.lf 10792590 14162529)) (.lf 13412151 17609963)) (.spT (.spC (.lf 10771552 14145811) (.spT (.lf 11179565 11179565) (.lf 10766293 14124773))) (.lf 13386006 17570746))) (.lf 23862012 31373645))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11164056 11164056) (.lf 10755766 14109062)) (.spT (.lf 11148612 11148612) (.lf 10745262 14093306))) (.lf 13366389 17539328)) (.spT (.spC (.spT (.lf 11133233 11133233) (.lf 10734766 14076210)) (.spT (.lf 11117917 11117917) (.lf 10724278 14055233))) (.lf 13346809 17506696))) (.lf 23827040 31308944)) (.spT (.spC (.spT (.spC (.spT (.lf 11102665 11102665) (.lf 10708581 14037781)) (.spT (.lf 11087476 11087476) (.lf 10698103 14016824))) (.lf 13333794 17475399)) (.spT (.spC (.spT (.lf 11072349 11072349) (.lf 10687646 14005399)) (.spT (.lf 11057285 11057285) (.lf 10677188 13984484))) (.lf 13307726 17436297))) (.lf 23792172 31244416))))) = true) :=
  ⟨c4_B5_sub_39, c4_B5_sub_40⟩

-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B5_P03_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:43:15.849162+00:00
-- url     : https://prove2.me/submissions/8987fc95-e236-4ad6-8c2e-8786b9717da6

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

private theorem c4_B5_sub_67_p0 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13495246 16510632) (.lf 15920659 19495755)) (.spT (.lf 13482067 16482452) (.lf 15905111 19464660))) (.lf 25668001 31478609)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_67_p1 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩ ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13437879 16453655) (.lf 15889594 19432954)) (.spT (.lf 13431311 16408560) (.lf 15881828 19417422))) (.lf 25642959 31411883)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_67_p2 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13418208 16385095) (.lf 15866333 19391021)) (.spT (.lf 13405091 16357014) (.lf 15850824 19360002))) (.lf 25605420 31352414)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_67_p3 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13392007 16330673) (.lf 15835352 19330730)) (.spT (.lf 13348005 16318114) (.lf 15819858 19315236))) (.lf 25580427 31295942)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_67_p4 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13341522 16293210) (.lf 15812175 19288876)) (.spT (.lf 13328468 16265198) (.lf 15796703 19257932))) (.lf 25542986 31236575)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_67_p5 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩ ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13308931 16248106) (.lf 15773548 19236454)) (.spT (.lf 13302410 16226385) (.lf 15765820 19213269))) (.lf 25518042 31180214)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_67_p6 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13289407 16194745) (.lf 15750408 19178709)) (.spT (.lf 13263349 16154452) (.lf 15719525 19163268))) (.lf 25493098 31133956)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_67_p7 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13256949 16129732) (.lf 15711940 19137096)) (.spT (.lf 13243940 16101846) (.lf 15696521 19106258))) (.lf 25455791 31074847)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_67_p8 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13230835 16075477) (.lf 15680989 19076916)) (.spT (.lf 13230835 16044669) (.lf 15680989 19046109))) (.lf 25430603 31018259)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_67_p9 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩ ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13187418 16041402) (.lf 15665795 19039933)) (.spT (.lf 13192299 16016758) (.lf 15635317 19009455))) (.lf 25418191 30975134)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_67_p10 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13198640 15989018) (.lf 15642833 18983154)) (.spT (.lf 13172962 15979626) (.lf 15612399 18967937))) (.lf 25541572 30916077)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_67_p11 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13172930 15950521) (.lf 15612362 18938825)) (.spT (.lf 13099177 15938229) (.lf 15597160 18923623))) (.lf 25516642 30860100)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_67_p12 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13147371 15907094) (.lf 15582069 18889599)) (.spT (.lf 13086503 15891907) (.lf 15582069 18874412))) (.lf 25491953 30814528)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_67_p13 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩ ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13012922 15806538) (.lf 15566860 18846940)) (.spT (.lf 13060988 15794329) (.lf 15551687 18831768))) (.lf 25467071 30768675)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_67_p14 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12987549 15768299) (.lf 15536508 18802773)) (.spT (.lf 13035509 15756102) (.lf 15521350 18787616))) (.lf 25442213 30872886)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_67_p15 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12962214 15724938) (.lf 15506200 18753493)) (.spT (.lf 12949556 15712753) (.lf 15491057 18738350))) (.lf 25417379 30826967)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_67 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13495246 16510632) (.lf 15920659 19495755)) (.spT (.lf 13482067 16482452) (.lf 15905111 19464660))) (.lf 25668001 31478609)) (.spT (.spC (.spT (.lf 13437879 16453655) (.lf 15889594 19432954)) (.spT (.lf 13431311 16408560) (.lf 15881828 19417422))) (.lf 25642959 31411883))) (.spC (.spT (.spC (.spT (.lf 13418208 16385095) (.lf 15866333 19391021)) (.spT (.lf 13405091 16357014) (.lf 15850824 19360002))) (.lf 25605420 31352414)) (.spT (.spC (.spT (.lf 13392007 16330673) (.lf 15835352 19330730)) (.spT (.lf 13348005 16318114) (.lf 15819858 19315236))) (.lf 25580427 31295942)))) (.spC (.spC (.spT (.spC (.spT (.lf 13341522 16293210) (.lf 15812175 19288876)) (.spT (.lf 13328468 16265198) (.lf 15796703 19257932))) (.lf 25542986 31236575)) (.spT (.spC (.spT (.lf 13308931 16248106) (.lf 15773548 19236454)) (.spT (.lf 13302410 16226385) (.lf 15765820 19213269))) (.lf 25518042 31180214))) (.spC (.spT (.spC (.spT (.lf 13289407 16194745) (.lf 15750408 19178709)) (.spT (.lf 13263349 16154452) (.lf 15719525 19163268))) (.lf 25493098 31133956)) (.spT (.spC (.spT (.lf 13256949 16129732) (.lf 15711940 19137096)) (.spT (.lf 13243940 16101846) (.lf 15696521 19106258))) (.lf 25455791 31074847))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13230835 16075477) (.lf 15680989 19076916)) (.spT (.lf 13230835 16044669) (.lf 15680989 19046109))) (.lf 25430603 31018259)) (.spT (.spC (.spT (.lf 13187418 16041402) (.lf 15665795 19039933)) (.spT (.lf 13192299 16016758) (.lf 15635317 19009455))) (.lf 25418191 30975134))) (.spC (.spT (.spC (.spT (.lf 13198640 15989018) (.lf 15642833 18983154)) (.spT (.lf 13172962 15979626) (.lf 15612399 18967937))) (.lf 25541572 30916077)) (.spT (.spC (.spT (.lf 13172930 15950521) (.lf 15612362 18938825)) (.spT (.lf 13099177 15938229) (.lf 15597160 18923623))) (.lf 25516642 30860100)))) (.spC (.spC (.spT (.spC (.spT (.lf 13147371 15907094) (.lf 15582069 18889599)) (.spT (.lf 13086503 15891907) (.lf 15582069 18874412))) (.lf 25491953 30814528)) (.spT (.spC (.spT (.lf 13012922 15806538) (.lf 15566860 18846940)) (.spT (.lf 13060988 15794329) (.lf 15551687 18831768))) (.lf 25467071 30768675))) (.spC (.spT (.spC (.spT (.lf 12987549 15768299) (.lf 15536508 18802773)) (.spT (.lf 13035509 15756102) (.lf 15521350 18787616))) (.lf 25442213 30872886)) (.spT (.spC (.spT (.lf 12962214 15724938) (.lf 15506200 18753493)) (.spT (.lf 12949556 15712753) (.lf 15491057 18738350))) (.lf 25417379 30826967)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩) (by decide +kernel) c4_B5_sub_67_p0 c4_B5_sub_67_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩) (by decide +kernel) c4_B5_sub_67_p2 c4_B5_sub_67_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩) (by decide +kernel) c4_B5_sub_67_p4 c4_B5_sub_67_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩) (by decide +kernel) c4_B5_sub_67_p6 c4_B5_sub_67_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩) (by decide +kernel) c4_B5_sub_67_p8 c4_B5_sub_67_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩) (by decide +kernel) c4_B5_sub_67_p10 c4_B5_sub_67_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩) (by decide +kernel) c4_B5_sub_67_p12 c4_B5_sub_67_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩) (by decide +kernel) c4_B5_sub_67_p14 c4_B5_sub_67_p15))))

private theorem c4_B5_sub_68_p0 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 43889080 43889080) (.lf 41682803 53419024)) (.spT (.lf 43797167 43797167) (.lf 41642137 53297025))) (.spC (.spT (.lf 43707215 43707215) (.lf 41560884 53154813)) (.spT (.lf 43619182 43619182) (.lf 41520298 53053346)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_68_p1 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 43533027 43533027) (.lf 41459239 52911113)) (.spT (.lf 43448709 43448709) (.lf 41418771 52809944))) (.spC (.spT (.lf 43366190 43366190) (.lf 41358188 52688777)) (.spT (.lf 43285433 43285433) (.lf 41317838 52567729)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_68_p2 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 43206400 43206400) (.lf 41277407 52466255)) (.spT (.lf 43129056 43129056) (.lf 41237136 52345443))) (.spC (.spT (.lf 43053366 43053366) (.lf 41176770 52244885)) (.spT (.lf 42979297 42979297) (.lf 41136577 52144405)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_68_p3 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42906817 42906817) (.lf 41096581 52024337)) (.spT (.lf 42835893 42835893) (.lf 41056467 51924053))) (.spC (.spT (.lf 42766495 42766495) (.lf 41016393 51843903)) (.spT (.lf 42698592 42698592) (.lf 40976357 51743814)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_68_p4 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42632157 42632157) (.lf 40936703 51643774)) (.spT (.lf 42567159 42567159) (.lf 40916724 51543880))) (.spC (.spT (.lf 42503572 42503572) (.lf 40876737 51463876)) (.spT (.lf 42441369 42441369) (.lf 40836838 51364128)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_68_p5 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42380524 42380524) (.lf 40816927 51284310)) (.spT (.lf 42321012 42321012) (.lf 40797006 51204628))) (.spC (.spT (.lf 42262806 42262806) (.lf 40737303 51105143)) (.spT (.lf 42205885 42205885) (.lf 40717412 51025578)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_68_p6 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42150223 42150223) (.lf 40677949 50946729)) (.spT (.lf 42095798 42095798) (.lf 40658087 50867279))) (.spC (.spT (.lf 42042589 42042589) (.lf 40638263 50787927)) (.spT (.lf 41990572 41990572) (.lf 40618420 50708556)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_68_p7 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41939727 41939727) (.lf 40578773 50629281)) (.spT (.lf 41890034 41890034) (.lf 40558959 50550025))) (.spC (.spT (.lf 41841472 41841472) (.lf 40539165 50490613)) (.spT (.lf 41794022 41794022) (.lf 40519370 50411435)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_68 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 43889080 43889080) (.lf 41682803 53419024)) (.spT (.lf 43797167 43797167) (.lf 41642137 53297025))) (.spC (.spT (.lf 43707215 43707215) (.lf 41560884 53154813)) (.spT (.lf 43619182 43619182) (.lf 41520298 53053346)))) (.spC (.spC (.spT (.lf 43533027 43533027) (.lf 41459239 52911113)) (.spT (.lf 43448709 43448709) (.lf 41418771 52809944))) (.spC (.spT (.lf 43366190 43366190) (.lf 41358188 52688777)) (.spT (.lf 43285433 43285433) (.lf 41317838 52567729))))) (.spC (.spC (.spC (.spT (.lf 43206400 43206400) (.lf 41277407 52466255)) (.spT (.lf 43129056 43129056) (.lf 41237136 52345443))) (.spC (.spT (.lf 43053366 43053366) (.lf 41176770 52244885)) (.spT (.lf 42979297 42979297) (.lf 41136577 52144405)))) (.spC (.spC (.spT (.lf 42906817 42906817) (.lf 41096581 52024337)) (.spT (.lf 42835893 42835893) (.lf 41056467 51924053))) (.spC (.spT (.lf 42766495 42766495) (.lf 41016393 51843903)) (.spT (.lf 42698592 42698592) (.lf 40976357 51743814)))))) (.spC (.spC (.spC (.spC (.spT (.lf 42632157 42632157) (.lf 40936703 51643774)) (.spT (.lf 42567159 42567159) (.lf 40916724 51543880))) (.spC (.spT (.lf 42503572 42503572) (.lf 40876737 51463876)) (.spT (.lf 42441369 42441369) (.lf 40836838 51364128)))) (.spC (.spC (.spT (.lf 42380524 42380524) (.lf 40816927 51284310)) (.spT (.lf 42321012 42321012) (.lf 40797006 51204628))) (.spC (.spT (.lf 42262806 42262806) (.lf 40737303 51105143)) (.spT (.lf 42205885 42205885) (.lf 40717412 51025578))))) (.spC (.spC (.spC (.spT (.lf 42150223 42150223) (.lf 40677949 50946729)) (.spT (.lf 42095798 42095798) (.lf 40658087 50867279))) (.spC (.spT (.lf 42042589 42042589) (.lf 40638263 50787927)) (.spT (.lf 41990572 41990572) (.lf 40618420 50708556)))) (.spC (.spC (.spT (.lf 41939727 41939727) (.lf 40578773 50629281)) (.spT (.lf 41890034 41890034) (.lf 40558959 50550025))) (.spC (.spT (.lf 41841472 41841472) (.lf 40539165 50490613)) (.spT (.lf 41794022 41794022) (.lf 40519370 50411435))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩) (by decide +kernel) c4_B5_sub_68_p0 c4_B5_sub_68_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩) (by decide +kernel) c4_B5_sub_68_p2 c4_B5_sub_68_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩) (by decide +kernel) c4_B5_sub_68_p4 c4_B5_sub_68_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩) (by decide +kernel) c4_B5_sub_68_p6 c4_B5_sub_68_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13495246 16510632) (.lf 15920659 19495755)) (.spT (.lf 13482067 16482452) (.lf 15905111 19464660))) (.lf 25668001 31478609)) (.spT (.spC (.spT (.lf 13437879 16453655) (.lf 15889594 19432954)) (.spT (.lf 13431311 16408560) (.lf 15881828 19417422))) (.lf 25642959 31411883))) (.spC (.spT (.spC (.spT (.lf 13418208 16385095) (.lf 15866333 19391021)) (.spT (.lf 13405091 16357014) (.lf 15850824 19360002))) (.lf 25605420 31352414)) (.spT (.spC (.spT (.lf 13392007 16330673) (.lf 15835352 19330730)) (.spT (.lf 13348005 16318114) (.lf 15819858 19315236))) (.lf 25580427 31295942)))) (.spC (.spC (.spT (.spC (.spT (.lf 13341522 16293210) (.lf 15812175 19288876)) (.spT (.lf 13328468 16265198) (.lf 15796703 19257932))) (.lf 25542986 31236575)) (.spT (.spC (.spT (.lf 13308931 16248106) (.lf 15773548 19236454)) (.spT (.lf 13302410 16226385) (.lf 15765820 19213269))) (.lf 25518042 31180214))) (.spC (.spT (.spC (.spT (.lf 13289407 16194745) (.lf 15750408 19178709)) (.spT (.lf 13263349 16154452) (.lf 15719525 19163268))) (.lf 25493098 31133956)) (.spT (.spC (.spT (.lf 13256949 16129732) (.lf 15711940 19137096)) (.spT (.lf 13243940 16101846) (.lf 15696521 19106258))) (.lf 25455791 31074847))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13230835 16075477) (.lf 15680989 19076916)) (.spT (.lf 13230835 16044669) (.lf 15680989 19046109))) (.lf 25430603 31018259)) (.spT (.spC (.spT (.lf 13187418 16041402) (.lf 15665795 19039933)) (.spT (.lf 13192299 16016758) (.lf 15635317 19009455))) (.lf 25418191 30975134))) (.spC (.spT (.spC (.spT (.lf 13198640 15989018) (.lf 15642833 18983154)) (.spT (.lf 13172962 15979626) (.lf 15612399 18967937))) (.lf 25541572 30916077)) (.spT (.spC (.spT (.lf 13172930 15950521) (.lf 15612362 18938825)) (.spT (.lf 13099177 15938229) (.lf 15597160 18923623))) (.lf 25516642 30860100)))) (.spC (.spC (.spT (.spC (.spT (.lf 13147371 15907094) (.lf 15582069 18889599)) (.spT (.lf 13086503 15891907) (.lf 15582069 18874412))) (.lf 25491953 30814528)) (.spT (.spC (.spT (.lf 13012922 15806538) (.lf 15566860 18846940)) (.spT (.lf 13060988 15794329) (.lf 15551687 18831768))) (.lf 25467071 30768675))) (.spC (.spT (.spC (.spT (.lf 12987549 15768299) (.lf 15536508 18802773)) (.spT (.lf 13035509 15756102) (.lf 15521350 18787616))) (.lf 25442213 30872886)) (.spT (.spC (.spT (.lf 12962214 15724938) (.lf 15506200 18753493)) (.spT (.lf 12949556 15712753) (.lf 15491057 18738350))) (.lf 25417379 30826967)))))) = true) ∧
    (evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 43889080 43889080) (.lf 41682803 53419024)) (.spT (.lf 43797167 43797167) (.lf 41642137 53297025))) (.spC (.spT (.lf 43707215 43707215) (.lf 41560884 53154813)) (.spT (.lf 43619182 43619182) (.lf 41520298 53053346)))) (.spC (.spC (.spT (.lf 43533027 43533027) (.lf 41459239 52911113)) (.spT (.lf 43448709 43448709) (.lf 41418771 52809944))) (.spC (.spT (.lf 43366190 43366190) (.lf 41358188 52688777)) (.spT (.lf 43285433 43285433) (.lf 41317838 52567729))))) (.spC (.spC (.spC (.spT (.lf 43206400 43206400) (.lf 41277407 52466255)) (.spT (.lf 43129056 43129056) (.lf 41237136 52345443))) (.spC (.spT (.lf 43053366 43053366) (.lf 41176770 52244885)) (.spT (.lf 42979297 42979297) (.lf 41136577 52144405)))) (.spC (.spC (.spT (.lf 42906817 42906817) (.lf 41096581 52024337)) (.spT (.lf 42835893 42835893) (.lf 41056467 51924053))) (.spC (.spT (.lf 42766495 42766495) (.lf 41016393 51843903)) (.spT (.lf 42698592 42698592) (.lf 40976357 51743814)))))) (.spC (.spC (.spC (.spC (.spT (.lf 42632157 42632157) (.lf 40936703 51643774)) (.spT (.lf 42567159 42567159) (.lf 40916724 51543880))) (.spC (.spT (.lf 42503572 42503572) (.lf 40876737 51463876)) (.spT (.lf 42441369 42441369) (.lf 40836838 51364128)))) (.spC (.spC (.spT (.lf 42380524 42380524) (.lf 40816927 51284310)) (.spT (.lf 42321012 42321012) (.lf 40797006 51204628))) (.spC (.spT (.lf 42262806 42262806) (.lf 40737303 51105143)) (.spT (.lf 42205885 42205885) (.lf 40717412 51025578))))) (.spC (.spC (.spC (.spT (.lf 42150223 42150223) (.lf 40677949 50946729)) (.spT (.lf 42095798 42095798) (.lf 40658087 50867279))) (.spC (.spT (.lf 42042589 42042589) (.lf 40638263 50787927)) (.spT (.lf 41990572 41990572) (.lf 40618420 50708556)))) (.spC (.spC (.spT (.lf 41939727 41939727) (.lf 40578773 50629281)) (.spT (.lf 41890034 41890034) (.lf 40558959 50550025))) (.spC (.spT (.lf 41841472 41841472) (.lf 40539165 50490613)) (.spT (.lf 41794022 41794022) (.lf 40519370 50411435))))))) = true) :=
  ⟨c4_B5_sub_67, c4_B5_sub_68⟩

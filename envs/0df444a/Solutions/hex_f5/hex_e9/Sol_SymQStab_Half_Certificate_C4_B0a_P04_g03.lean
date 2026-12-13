-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P04_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:15:27.203513+00:00
-- url     : https://prove2.me/submissions/63bb03c5-48ba-42fc-b7e5-f61da055fac8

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
import Definitions.hex_be.hex_ca.Def_YuHalf_Cert_Data_C4_B0a_Base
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

private theorem c4_B0a_sub_75_p0 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212008877646411192459579097088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9463800 9463800) (.lf 10112375 10157271)) (.spT (.lf 9456128 9456128) (.lf 10102504 10147400))) (.lf 12817474 12817474)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_75_p1 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212008877646411192459579097088, 0, true⟩ ⟨6277101735386680763835789423212018549052968109492976746496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9448473 9448473) (.lf 10097576 10142488)) (.spT (.lf 9440833 9440833) (.lf 10087720 10132632))) (.lf 12803692 12803692)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_75_p2 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212018549052968109492976746496, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15503483 15503483) (.lf 16801261 16884899)) (.spT (.lf 15490926 15490926) (.lf 16793065 16876703))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_75_p3 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212018549052968109492976746496, 0, true⟩ ⟨6277101735386680763835789423212028220459525026526374395904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9433211 9433211) (.lf 10082828 10127781)) (.spT (.lf 9425604 9425604) (.lf 10072986 10117939))) (.lf 12789976 12789976)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_75_p4 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212028220459525026526374395904, 0, true⟩ ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9418014 9418014) (.lf 10068061 10113024)) (.spT (.lf 9410441 9410441) (.lf 10058229 10103192))) (.lf 12776324 12776324)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_75_p5 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212018549052968109492976746496, 0, true⟩ ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15478432 15478432) (.lf 16784905 16868527)) (.spT (.lf 15466002 15466002) (.lf 16768538 16852159))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_75_p6 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22213749 22213749) (.lf 27586992 27586992)) (.spT (.lf 22194878 22194878) (.lf 27573014 27573014))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_75_p7 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423212047563272638860593169694720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9402883 9402883) (.lf 10052292 10099330)) (.spT (.lf 9395342 9395342) (.lf 10042485 10089523))) (.lf 12762735 12762735)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_75_p8 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212047563272638860593169694720, 0, true⟩ ⟨6277101735386680763835789423212057234679195777626567344128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9387817 9387817) (.lf 10037586 10084629)) (.spT (.lf 9380307 9380307) (.lf 10027789 10074831))) (.lf 12749210 12749210)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_75_p9 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423212057234679195777626567344128, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15453635 15453635) (.lf 16760314 16845305)) (.spT (.lf 15441329 15441329) (.lf 16743971 16828961))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_75_p10 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212057234679195777626567344128, 0, true⟩ ⟨6277101735386680763835789423212066906085752694659964993536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9372814 9372814) (.lf 10022921 10071311)) (.spT (.lf 9365337 9365337) (.lf 10013138 10061528))) (.lf 12735747 12735747)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_75_p11 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212066906085752694659964993536, 0, true⟩ ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9357876 9357876) (.lf 10008251 10056647)) (.spT (.lf 9350431 9350431) (.lf 9998477 10046874))) (.lf 12722347 12722347)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_75_p12 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212057234679195777626567344128, 0, true⟩ ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15429086 15429086) (.lf 16730618 16815558)) (.spT (.lf 15416904 15416904) (.lf 16722449 16807389))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_75_p13 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22176248 22176248) (.lf 27559268 27559268)) (.spT (.lf 22157856 22157856) (.lf 27545752 27545752))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_75 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9463800 9463800) (.lf 10112375 10157271)) (.spT (.lf 9456128 9456128) (.lf 10102504 10147400))) (.lf 12817474 12817474)) (.spT (.spC (.spT (.lf 9448473 9448473) (.lf 10097576 10142488)) (.spT (.lf 9440833 9440833) (.lf 10087720 10132632))) (.lf 12803692 12803692))) (.spC (.spT (.lf 15503483 15503483) (.lf 16801261 16884899)) (.spT (.lf 15490926 15490926) (.lf 16793065 16876703)))) (.spT (.spC (.spT (.spC (.spT (.lf 9433211 9433211) (.lf 10082828 10127781)) (.spT (.lf 9425604 9425604) (.lf 10072986 10117939))) (.lf 12789976 12789976)) (.spT (.spC (.spT (.lf 9418014 9418014) (.lf 10068061 10113024)) (.spT (.lf 9410441 9410441) (.lf 10058229 10103192))) (.lf 12776324 12776324))) (.spC (.spT (.lf 15478432 15478432) (.lf 16784905 16868527)) (.spT (.lf 15466002 15466002) (.lf 16768538 16852159))))) (.spC (.spT (.lf 22213749 22213749) (.lf 27586992 27586992)) (.spT (.lf 22194878 22194878) (.lf 27573014 27573014)))) (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9402883 9402883) (.lf 10052292 10099330)) (.spT (.lf 9395342 9395342) (.lf 10042485 10089523))) (.lf 12762735 12762735)) (.spT (.spC (.spT (.lf 9387817 9387817) (.lf 10037586 10084629)) (.spT (.lf 9380307 9380307) (.lf 10027789 10074831))) (.lf 12749210 12749210))) (.spC (.spT (.lf 15453635 15453635) (.lf 16760314 16845305)) (.spT (.lf 15441329 15441329) (.lf 16743971 16828961)))) (.spT (.spC (.spT (.spC (.spT (.lf 9372814 9372814) (.lf 10022921 10071311)) (.spT (.lf 9365337 9365337) (.lf 10013138 10061528))) (.lf 12735747 12735747)) (.spT (.spC (.spT (.lf 9357876 9357876) (.lf 10008251 10056647)) (.spT (.lf 9350431 9350431) (.lf 9998477 10046874))) (.lf 12722347 12722347))) (.spC (.spT (.lf 15429086 15429086) (.lf 16730618 16815558)) (.spT (.lf 15416904 15416904) (.lf 16722449 16807389))))) (.spC (.spT (.lf 22176248 22176248) (.lf 27559268 27559268)) (.spT (.lf 22157856 22157856) (.lf 27545752 27545752))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212018549052968109492976746496, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212008877646411192459579097088, 0, true⟩) (by decide +kernel) c4_B0a_sub_75_p0 c4_B0a_sub_75_p1) c4_B0a_sub_75_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212028220459525026526374395904, 0, true⟩) (by decide +kernel) c4_B0a_sub_75_p3 c4_B0a_sub_75_p4) c4_B0a_sub_75_p5)) c4_B0a_sub_75_p6) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212057234679195777626567344128, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212047563272638860593169694720, 0, true⟩) (by decide +kernel) c4_B0a_sub_75_p7 c4_B0a_sub_75_p8) c4_B0a_sub_75_p9) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212066906085752694659964993536, 0, true⟩) (by decide +kernel) c4_B0a_sub_75_p10 c4_B0a_sub_75_p11) c4_B0a_sub_75_p12)) c4_B0a_sub_75_p13))

private theorem c4_B0a_sub_76_p0 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423212086248898866528726760292352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9343001 9343001) (.lf 9992284 10039737)) (.spT (.lf 9335587 9335587) (.lf 9987409 10034863))) (.lf 12709009 12709009)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_76_p1 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212086248898866528726760292352, 0, true⟩ ⟨6277101735386680763835789423212095920305423445760157941760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9328189 9328189) (.lf 9977656 10025114)) (.spT (.lf 9320807 9320807) (.lf 9972787 10020245))) (.lf 12695733 12695733)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_76_p2 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423212095920305423445760157941760, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15404782 15404782) (.lf 16706127 16794275)) (.spT (.lf 15392722 15392722) (.lf 16697973 16786122))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_76_p3 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212095920305423445760157941760, 0, true⟩ ⟨6277101735386680763835789423212105591711980362793555591168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9313440 9313440) (.lf 9963045 10010836)) (.spT (.lf 9306089 9306089) (.lf 9958183 10005974))) (.lf 12682518 12682518)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_76_p4 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212105591711980362793555591168, 0, true⟩ ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9298753 9298753) (.lf 9948453 9996249)) (.spT (.lf 9291433 9291433) (.lf 9943596 9991391))) (.lf 12669364 12669364)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_76_p5 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212095920305423445760157941760, 0, true⟩ ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15380722 15380722) (.lf 16681651 16769762)) (.spT (.lf 15368782 15368782) (.lf 16673513 16761625))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_76_p6 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22139699 22139699) (.lf 27532462 27532462)) (.spT (.lf 22121773 22121773) (.lf 27519395 27519395))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_76_p7 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423212124934525094196860350889984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9284128 9284128) (.lf 9934129 9981778)) (.spT (.lf 9276838 9276838) (.lf 9929279 9976928))) (.lf 12656270 12656270)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_76_p8 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212124934525094196860350889984, 0, true⟩ ⟨6277101735386680763835789423212134605931651113893748539392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9269564 9269564) (.lf 9919591 9967245)) (.spT (.lf 9262305 9262305) (.lf 9914746 9962400))) (.lf 12643236 12643236)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_76_p9 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423212134605931651113893748539392, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15356901 15356901) (.lf 16665364 16753523)) (.spT (.lf 15345079 15345079) (.lf 16649113 16737272))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_76_p10 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212134605931651113893748539392, 0, true⟩ ⟨6277101735386680763835789423212144277338208030927146188800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9255062 9255062) (.lf 9909864 9954288)) (.spT (.lf 9247833 9247833) (.lf 9900187 9944611))) (.lf 12630262 12630262)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_76_p11 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212144277338208030927146188800, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9240620 9240620) (.lf 9894049 9942003)) (.spT (.lf 9233421 9233421) (.lf 9884391 9932346))) (.lf 12617348 12617348)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_76_p12 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212134605931651113893748539392, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15333316 15333316) (.lf 16643792 16730595)) (.spT (.lf 15321611 15321611) (.lf 16627554 16714357))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_76_p13 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22104075 22104075) (.lf 27506549 27506549)) (.spT (.lf 22086603 22086603) (.lf 27493920 27493920))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_76 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9343001 9343001) (.lf 9992284 10039737)) (.spT (.lf 9335587 9335587) (.lf 9987409 10034863))) (.lf 12709009 12709009)) (.spT (.spC (.spT (.lf 9328189 9328189) (.lf 9977656 10025114)) (.spT (.lf 9320807 9320807) (.lf 9972787 10020245))) (.lf 12695733 12695733))) (.spC (.spT (.lf 15404782 15404782) (.lf 16706127 16794275)) (.spT (.lf 15392722 15392722) (.lf 16697973 16786122)))) (.spT (.spC (.spT (.spC (.spT (.lf 9313440 9313440) (.lf 9963045 10010836)) (.spT (.lf 9306089 9306089) (.lf 9958183 10005974))) (.lf 12682518 12682518)) (.spT (.spC (.spT (.lf 9298753 9298753) (.lf 9948453 9996249)) (.spT (.lf 9291433 9291433) (.lf 9943596 9991391))) (.lf 12669364 12669364))) (.spC (.spT (.lf 15380722 15380722) (.lf 16681651 16769762)) (.spT (.lf 15368782 15368782) (.lf 16673513 16761625))))) (.spC (.spT (.lf 22139699 22139699) (.lf 27532462 27532462)) (.spT (.lf 22121773 22121773) (.lf 27519395 27519395)))) (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9284128 9284128) (.lf 9934129 9981778)) (.spT (.lf 9276838 9276838) (.lf 9929279 9976928))) (.lf 12656270 12656270)) (.spT (.spC (.spT (.lf 9269564 9269564) (.lf 9919591 9967245)) (.spT (.lf 9262305 9262305) (.lf 9914746 9962400))) (.lf 12643236 12643236))) (.spC (.spT (.lf 15356901 15356901) (.lf 16665364 16753523)) (.spT (.lf 15345079 15345079) (.lf 16649113 16737272)))) (.spT (.spC (.spT (.spC (.spT (.lf 9255062 9255062) (.lf 9909864 9954288)) (.spT (.lf 9247833 9247833) (.lf 9900187 9944611))) (.lf 12630262 12630262)) (.spT (.spC (.spT (.lf 9240620 9240620) (.lf 9894049 9942003)) (.spT (.lf 9233421 9233421) (.lf 9884391 9932346))) (.lf 12617348 12617348))) (.spC (.spT (.lf 15333316 15333316) (.lf 16643792 16730595)) (.spT (.lf 15321611 15321611) (.lf 16627554 16714357))))) (.spC (.spT (.lf 22104075 22104075) (.lf 27506549 27506549)) (.spT (.lf 22086603 22086603) (.lf 27493920 27493920))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212095920305423445760157941760, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212086248898866528726760292352, 0, true⟩) (by decide +kernel) c4_B0a_sub_76_p0 c4_B0a_sub_76_p1) c4_B0a_sub_76_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212105591711980362793555591168, 0, true⟩) (by decide +kernel) c4_B0a_sub_76_p3 c4_B0a_sub_76_p4) c4_B0a_sub_76_p5)) c4_B0a_sub_76_p6) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212134605931651113893748539392, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212124934525094196860350889984, 0, true⟩) (by decide +kernel) c4_B0a_sub_76_p7 c4_B0a_sub_76_p8) c4_B0a_sub_76_p9) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212144277338208030927146188800, 0, true⟩) (by decide +kernel) c4_B0a_sub_76_p10 c4_B0a_sub_76_p11) c4_B0a_sub_76_p12)) c4_B0a_sub_76_p13))

private theorem c4_B0a_sub_77_p0 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212163620151321864993941487616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9226238 9226238) (.lf 9877017 9923705)) (.spT (.lf 9219070 9219070) (.lf 9872194 9918883))) (.lf 12604493 12604493)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_77_p1 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212163620151321864993941487616, 0, true⟩ ⟨6277101735386680763835789423212173291557878782027339137024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9211917 9211917) (.lf 9867371 9914066)) (.spT (.lf 9204778 9204778) (.lf 9857735 9904430))) (.lf 12591696 12591696)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_77_p2 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212173291557878782027339137024, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15309965 15309965) (.lf 16615145 16703262)) (.spT (.lf 15298376 15298376) (.lf 16607036 16695153))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_77_p3 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212173291557878782027339137024, 0, true⟩ ⟨6277101735386680763835789423212182962964435699060736786432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9197654 9197654) (.lf 9850608 9895158)) (.spT (.lf 9190546 9190546) (.lf 9845799 9890348))) (.lf 12578957 12578957)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_77_p4 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212182962964435699060736786432, 0, true⟩ ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9183452 9183452) (.lf 9839671 9884231)) (.spT (.lf 9176372 9176372) (.lf 9830071 9874631))) (.lf 12566276 12566276)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_77_p5 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212173291557878782027339137024, 0, true⟩ ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15286844 15286844) (.lf 16598895 16686975)) (.spT (.lf 15275369 15275369) (.lf 16582709 16670789))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_77_p6 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22069354 22069354) (.lf 27481506 27481506)) (.spT (.lf 22052324 22052324) (.lf 27469304 27469304))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_77_p7 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423212202305777549533127532085248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9169308 9169308) (.lf 9825060 9871680)) (.spT (.lf 9162257 9162257) (.lf 9815470 9862090))) (.lf 12553653 12553653)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_77_p8 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212202305777549533127532085248, 0, true⟩ ⟨6277101735386680763835789423212211977184106450160929734656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9155222 9155222) (.lf 9810682 9857311)) (.spT (.lf 9148201 9148201) (.lf 9801106 9847735))) (.lf 12541087 12541087)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_77_p9 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423212211977184106450160929734656, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15263951 15263951) (.lf 16578165 16666263)) (.spT (.lf 15252588 15252588) (.lf 16561999 16650097))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_77_p10 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212211977184106450160929734656, 0, true⟩ ⟨6277101735386680763835789423212221648590663367194327384064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9141194 9141194) (.lf 9796341 9843008)) (.spT (.lf 9134202 9134202) (.lf 9791558 9838225))) (.lf 12528577 12528577)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_77_p11 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212221648590663367194327384064, 0, true⟩ ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9127225 9127225) (.lf 9780678 9827346)) (.spT (.lf 9120261 9120261) (.lf 9775905 9822573))) (.lf 12516124 12516124)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_77_p12 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212211977184106450160929734656, 0, true⟩ ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15241282 15241282) (.lf 16556768 16644815)) (.spT (.lf 15230031 15230031) (.lf 16540607 16628654))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_77_p13 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22035512 22035512) (.lf 27457311 27457311)) (.spT (.lf 22018914 22018914) (.lf 27445525 27445525))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_77 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9226238 9226238) (.lf 9877017 9923705)) (.spT (.lf 9219070 9219070) (.lf 9872194 9918883))) (.lf 12604493 12604493)) (.spT (.spC (.spT (.lf 9211917 9211917) (.lf 9867371 9914066)) (.spT (.lf 9204778 9204778) (.lf 9857735 9904430))) (.lf 12591696 12591696))) (.spC (.spT (.lf 15309965 15309965) (.lf 16615145 16703262)) (.spT (.lf 15298376 15298376) (.lf 16607036 16695153)))) (.spT (.spC (.spT (.spC (.spT (.lf 9197654 9197654) (.lf 9850608 9895158)) (.spT (.lf 9190546 9190546) (.lf 9845799 9890348))) (.lf 12578957 12578957)) (.spT (.spC (.spT (.lf 9183452 9183452) (.lf 9839671 9884231)) (.spT (.lf 9176372 9176372) (.lf 9830071 9874631))) (.lf 12566276 12566276))) (.spC (.spT (.lf 15286844 15286844) (.lf 16598895 16686975)) (.spT (.lf 15275369 15275369) (.lf 16582709 16670789))))) (.spC (.spT (.lf 22069354 22069354) (.lf 27481506 27481506)) (.spT (.lf 22052324 22052324) (.lf 27469304 27469304)))) (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9169308 9169308) (.lf 9825060 9871680)) (.spT (.lf 9162257 9162257) (.lf 9815470 9862090))) (.lf 12553653 12553653)) (.spT (.spC (.spT (.lf 9155222 9155222) (.lf 9810682 9857311)) (.spT (.lf 9148201 9148201) (.lf 9801106 9847735))) (.lf 12541087 12541087))) (.spC (.spT (.lf 15263951 15263951) (.lf 16578165 16666263)) (.spT (.lf 15252588 15252588) (.lf 16561999 16650097)))) (.spT (.spC (.spT (.spC (.spT (.lf 9141194 9141194) (.lf 9796341 9843008)) (.spT (.lf 9134202 9134202) (.lf 9791558 9838225))) (.lf 12528577 12528577)) (.spT (.spC (.spT (.lf 9127225 9127225) (.lf 9780678 9827346)) (.spT (.lf 9120261 9120261) (.lf 9775905 9822573))) (.lf 12516124 12516124))) (.spC (.spT (.lf 15241282 15241282) (.lf 16556768 16644815)) (.spT (.lf 15230031 15230031) (.lf 16540607 16628654))))) (.spC (.spT (.lf 22035512 22035512) (.lf 27457311 27457311)) (.spT (.lf 22018914 22018914) (.lf 27445525 27445525))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212173291557878782027339137024, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212163620151321864993941487616, 0, true⟩) (by decide +kernel) c4_B0a_sub_77_p0 c4_B0a_sub_77_p1) c4_B0a_sub_77_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212182962964435699060736786432, 0, true⟩) (by decide +kernel) c4_B0a_sub_77_p3 c4_B0a_sub_77_p4) c4_B0a_sub_77_p5)) c4_B0a_sub_77_p6) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212211977184106450160929734656, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212202305777549533127532085248, 0, true⟩) (by decide +kernel) c4_B0a_sub_77_p7 c4_B0a_sub_77_p8) c4_B0a_sub_77_p9) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212221648590663367194327384064, 0, true⟩) (by decide +kernel) c4_B0a_sub_77_p10 c4_B0a_sub_77_p11) c4_B0a_sub_77_p12)) c4_B0a_sub_77_p13))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9463800 9463800) (.lf 10112375 10157271)) (.spT (.lf 9456128 9456128) (.lf 10102504 10147400))) (.lf 12817474 12817474)) (.spT (.spC (.spT (.lf 9448473 9448473) (.lf 10097576 10142488)) (.spT (.lf 9440833 9440833) (.lf 10087720 10132632))) (.lf 12803692 12803692))) (.spC (.spT (.lf 15503483 15503483) (.lf 16801261 16884899)) (.spT (.lf 15490926 15490926) (.lf 16793065 16876703)))) (.spT (.spC (.spT (.spC (.spT (.lf 9433211 9433211) (.lf 10082828 10127781)) (.spT (.lf 9425604 9425604) (.lf 10072986 10117939))) (.lf 12789976 12789976)) (.spT (.spC (.spT (.lf 9418014 9418014) (.lf 10068061 10113024)) (.spT (.lf 9410441 9410441) (.lf 10058229 10103192))) (.lf 12776324 12776324))) (.spC (.spT (.lf 15478432 15478432) (.lf 16784905 16868527)) (.spT (.lf 15466002 15466002) (.lf 16768538 16852159))))) (.spC (.spT (.lf 22213749 22213749) (.lf 27586992 27586992)) (.spT (.lf 22194878 22194878) (.lf 27573014 27573014)))) (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9402883 9402883) (.lf 10052292 10099330)) (.spT (.lf 9395342 9395342) (.lf 10042485 10089523))) (.lf 12762735 12762735)) (.spT (.spC (.spT (.lf 9387817 9387817) (.lf 10037586 10084629)) (.spT (.lf 9380307 9380307) (.lf 10027789 10074831))) (.lf 12749210 12749210))) (.spC (.spT (.lf 15453635 15453635) (.lf 16760314 16845305)) (.spT (.lf 15441329 15441329) (.lf 16743971 16828961)))) (.spT (.spC (.spT (.spC (.spT (.lf 9372814 9372814) (.lf 10022921 10071311)) (.spT (.lf 9365337 9365337) (.lf 10013138 10061528))) (.lf 12735747 12735747)) (.spT (.spC (.spT (.lf 9357876 9357876) (.lf 10008251 10056647)) (.spT (.lf 9350431 9350431) (.lf 9998477 10046874))) (.lf 12722347 12722347))) (.spC (.spT (.lf 15429086 15429086) (.lf 16730618 16815558)) (.spT (.lf 15416904 15416904) (.lf 16722449 16807389))))) (.spC (.spT (.lf 22176248 22176248) (.lf 27559268 27559268)) (.spT (.lf 22157856 22157856) (.lf 27545752 27545752))))) = true) ∧
    (evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9343001 9343001) (.lf 9992284 10039737)) (.spT (.lf 9335587 9335587) (.lf 9987409 10034863))) (.lf 12709009 12709009)) (.spT (.spC (.spT (.lf 9328189 9328189) (.lf 9977656 10025114)) (.spT (.lf 9320807 9320807) (.lf 9972787 10020245))) (.lf 12695733 12695733))) (.spC (.spT (.lf 15404782 15404782) (.lf 16706127 16794275)) (.spT (.lf 15392722 15392722) (.lf 16697973 16786122)))) (.spT (.spC (.spT (.spC (.spT (.lf 9313440 9313440) (.lf 9963045 10010836)) (.spT (.lf 9306089 9306089) (.lf 9958183 10005974))) (.lf 12682518 12682518)) (.spT (.spC (.spT (.lf 9298753 9298753) (.lf 9948453 9996249)) (.spT (.lf 9291433 9291433) (.lf 9943596 9991391))) (.lf 12669364 12669364))) (.spC (.spT (.lf 15380722 15380722) (.lf 16681651 16769762)) (.spT (.lf 15368782 15368782) (.lf 16673513 16761625))))) (.spC (.spT (.lf 22139699 22139699) (.lf 27532462 27532462)) (.spT (.lf 22121773 22121773) (.lf 27519395 27519395)))) (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9284128 9284128) (.lf 9934129 9981778)) (.spT (.lf 9276838 9276838) (.lf 9929279 9976928))) (.lf 12656270 12656270)) (.spT (.spC (.spT (.lf 9269564 9269564) (.lf 9919591 9967245)) (.spT (.lf 9262305 9262305) (.lf 9914746 9962400))) (.lf 12643236 12643236))) (.spC (.spT (.lf 15356901 15356901) (.lf 16665364 16753523)) (.spT (.lf 15345079 15345079) (.lf 16649113 16737272)))) (.spT (.spC (.spT (.spC (.spT (.lf 9255062 9255062) (.lf 9909864 9954288)) (.spT (.lf 9247833 9247833) (.lf 9900187 9944611))) (.lf 12630262 12630262)) (.spT (.spC (.spT (.lf 9240620 9240620) (.lf 9894049 9942003)) (.spT (.lf 9233421 9233421) (.lf 9884391 9932346))) (.lf 12617348 12617348))) (.spC (.spT (.lf 15333316 15333316) (.lf 16643792 16730595)) (.spT (.lf 15321611 15321611) (.lf 16627554 16714357))))) (.spC (.spT (.lf 22104075 22104075) (.lf 27506549 27506549)) (.spT (.lf 22086603 22086603) (.lf 27493920 27493920))))) = true) ∧
    (evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9226238 9226238) (.lf 9877017 9923705)) (.spT (.lf 9219070 9219070) (.lf 9872194 9918883))) (.lf 12604493 12604493)) (.spT (.spC (.spT (.lf 9211917 9211917) (.lf 9867371 9914066)) (.spT (.lf 9204778 9204778) (.lf 9857735 9904430))) (.lf 12591696 12591696))) (.spC (.spT (.lf 15309965 15309965) (.lf 16615145 16703262)) (.spT (.lf 15298376 15298376) (.lf 16607036 16695153)))) (.spT (.spC (.spT (.spC (.spT (.lf 9197654 9197654) (.lf 9850608 9895158)) (.spT (.lf 9190546 9190546) (.lf 9845799 9890348))) (.lf 12578957 12578957)) (.spT (.spC (.spT (.lf 9183452 9183452) (.lf 9839671 9884231)) (.spT (.lf 9176372 9176372) (.lf 9830071 9874631))) (.lf 12566276 12566276))) (.spC (.spT (.lf 15286844 15286844) (.lf 16598895 16686975)) (.spT (.lf 15275369 15275369) (.lf 16582709 16670789))))) (.spC (.spT (.lf 22069354 22069354) (.lf 27481506 27481506)) (.spT (.lf 22052324 22052324) (.lf 27469304 27469304)))) (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9169308 9169308) (.lf 9825060 9871680)) (.spT (.lf 9162257 9162257) (.lf 9815470 9862090))) (.lf 12553653 12553653)) (.spT (.spC (.spT (.lf 9155222 9155222) (.lf 9810682 9857311)) (.spT (.lf 9148201 9148201) (.lf 9801106 9847735))) (.lf 12541087 12541087))) (.spC (.spT (.lf 15263951 15263951) (.lf 16578165 16666263)) (.spT (.lf 15252588 15252588) (.lf 16561999 16650097)))) (.spT (.spC (.spT (.spC (.spT (.lf 9141194 9141194) (.lf 9796341 9843008)) (.spT (.lf 9134202 9134202) (.lf 9791558 9838225))) (.lf 12528577 12528577)) (.spT (.spC (.spT (.lf 9127225 9127225) (.lf 9780678 9827346)) (.spT (.lf 9120261 9120261) (.lf 9775905 9822573))) (.lf 12516124 12516124))) (.spC (.spT (.lf 15241282 15241282) (.lf 16556768 16644815)) (.spT (.lf 15230031 15230031) (.lf 16540607 16628654))))) (.spC (.spT (.lf 22035512 22035512) (.lf 27457311 27457311)) (.spT (.lf 22018914 22018914) (.lf 27445525 27445525))))) = true) :=
  ⟨c4_B0a_sub_75, c4_B0a_sub_76, c4_B0a_sub_77⟩

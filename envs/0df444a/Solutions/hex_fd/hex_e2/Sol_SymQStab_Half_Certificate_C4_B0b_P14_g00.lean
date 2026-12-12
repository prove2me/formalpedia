-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0b_P14_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:05:28.071392+00:00
-- url     : https://prove2.me/submissions/d79dc08b-b754-4361-9b9e-57249686fd7a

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

private theorem c4_B0b_sub_221_p0 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 110334083 110334083) (.lf 120386307 121417843)) (.spT (.lf 109985283 109985283) (.lf 120151178 121065149))) (.lf 163610045 163610045)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_221_p1 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 109650169 109650169) (.lf 119758306 120694385)) (.spT (.lf 109328478 109328478) (.lf 119408136 120344215))) (.lf 162614504 162614504)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_221_p2 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 109019958 109019958) (.lf 119060793 119929511)) (.spT (.lf 108724371 108724371) (.lf 118770684 119581380))) (.lf 161697969 161697969)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_221_p3 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 108441490 108441490) (.lf 118480575 119329784)) (.spT (.lf 108171102 108171102) (.lf 118191879 118983349))) (.lf 160857603 160857603)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_221_p4 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 107913003 107913003) (.lf 117974585 118730661)) (.spT (.lf 107667001 107667001) (.lf 117687682 118386378))) (.lf 160090858 160090858)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_221_p5 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 107432914 107432914) (.lf 117514645 118136046)) (.spT (.lf 107210572 107210572) (.lf 117228860 117850262))) (.lf 159395449 159395449)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_221_p6 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 106999812 106999812) (.lf 116943518 117566021)) (.spT (.lf 106800483 106800483) (.lf 116829649 117395217))) (.lf 158769338 158769338)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_221_p7 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 106612441 106612441) (.lf 116601578 117090341)) (.spT (.lf 106435554 106435554) (.lf 116431274 116920037))) (.lf 158210718 158210718)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_221_p8 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 106269695 106269695) (.lf 116317104 116748781)) (.spT (.lf 106114750 106114750) (.lf 116147049 116578726))) (.lf 157717999 157717999)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_221_p9 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 105970608 105970608) (.lf 115976995 116388845)) (.spT (.lf 105837171 105837171) (.lf 115863847 116219123))) (.lf 157289795 157289795)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_221_p10 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 105714345 105714345) (.lf 115709940 116065697)) (.spT (.lf 105602047 105602047) (.lf 115597272 115896695))) (.lf 156924915 156924915)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_221_p11 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 105500198 105500198) (.lf 115524926 115804181)) (.spT (.lf 105408730 105408730) (.lf 115412163 115691419))) (.lf 156622352 156622352)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_221_p12 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 105327581 105327581) (.lf 115356304 115569345)) (.spT (.lf 105256694 105256694) (.lf 115300005 115513046))) (.lf 156381280 156381280)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_221_p13 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 105196023 105196023) (.lf 115243706 115390570)) (.spT (.lf 105145526 105145526) (.lf 115187462 115334326))) (.lf 156201043 156201043)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_221_p14 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 105105169 105105169) (.lf 115187462 115268122)) (.spT (.lf 105074925 105074925) (.lf 115131246 115211905))) (.lf 156081154 156081154)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_221_p15 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 105054774 105054774) (.lf 115131246 115192004)) (.spT (.lf 105044701 105044701) (.lf 115187462 115192004))) (.lf 156021290 156021290)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_221 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 110334083 110334083) (.lf 120386307 121417843)) (.spT (.lf 109985283 109985283) (.lf 120151178 121065149))) (.lf 163610045 163610045)) (.spT (.spC (.spT (.lf 109650169 109650169) (.lf 119758306 120694385)) (.spT (.lf 109328478 109328478) (.lf 119408136 120344215))) (.lf 162614504 162614504))) (.spC (.spT (.spC (.spT (.lf 109019958 109019958) (.lf 119060793 119929511)) (.spT (.lf 108724371 108724371) (.lf 118770684 119581380))) (.lf 161697969 161697969)) (.spT (.spC (.spT (.lf 108441490 108441490) (.lf 118480575 119329784)) (.spT (.lf 108171102 108171102) (.lf 118191879 118983349))) (.lf 160857603 160857603)))) (.spC (.spC (.spT (.spC (.spT (.lf 107913003 107913003) (.lf 117974585 118730661)) (.spT (.lf 107667001 107667001) (.lf 117687682 118386378))) (.lf 160090858 160090858)) (.spT (.spC (.spT (.lf 107432914 107432914) (.lf 117514645 118136046)) (.spT (.lf 107210572 107210572) (.lf 117228860 117850262))) (.lf 159395449 159395449))) (.spC (.spT (.spC (.spT (.lf 106999812 106999812) (.lf 116943518 117566021)) (.spT (.lf 106800483 106800483) (.lf 116829649 117395217))) (.lf 158769338 158769338)) (.spT (.spC (.spT (.lf 106612441 106612441) (.lf 116601578 117090341)) (.spT (.lf 106435554 106435554) (.lf 116431274 116920037))) (.lf 158210718 158210718))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 106269695 106269695) (.lf 116317104 116748781)) (.spT (.lf 106114750 106114750) (.lf 116147049 116578726))) (.lf 157717999 157717999)) (.spT (.spC (.spT (.lf 105970608 105970608) (.lf 115976995 116388845)) (.spT (.lf 105837171 105837171) (.lf 115863847 116219123))) (.lf 157289795 157289795))) (.spC (.spT (.spC (.spT (.lf 105714345 105714345) (.lf 115709940 116065697)) (.spT (.lf 105602047 105602047) (.lf 115597272 115896695))) (.lf 156924915 156924915)) (.spT (.spC (.spT (.lf 105500198 105500198) (.lf 115524926 115804181)) (.spT (.lf 105408730 105408730) (.lf 115412163 115691419))) (.lf 156622352 156622352)))) (.spC (.spC (.spT (.spC (.spT (.lf 105327581 105327581) (.lf 115356304 115569345)) (.spT (.lf 105256694 105256694) (.lf 115300005 115513046))) (.lf 156381280 156381280)) (.spT (.spC (.spT (.lf 105196023 105196023) (.lf 115243706 115390570)) (.spT (.lf 105145526 105145526) (.lf 115187462 115334326))) (.lf 156201043 156201043))) (.spC (.spT (.spC (.spT (.lf 105105169 105105169) (.lf 115187462 115268122)) (.spT (.lf 105074925 105074925) (.lf 115131246 115211905))) (.lf 156081154 156081154)) (.spT (.spC (.spT (.lf 105054774 105054774) (.lf 115131246 115192004)) (.spT (.lf 105044701 105044701) (.lf 115187462 115192004))) (.lf 156021290 156021290)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩) (by decide +kernel) c4_B0b_sub_221_p0 c4_B0b_sub_221_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩) (by decide +kernel) c4_B0b_sub_221_p2 c4_B0b_sub_221_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩) (by decide +kernel) c4_B0b_sub_221_p4 c4_B0b_sub_221_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩) (by decide +kernel) c4_B0b_sub_221_p6 c4_B0b_sub_221_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩) (by decide +kernel) c4_B0b_sub_221_p8 c4_B0b_sub_221_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩) (by decide +kernel) c4_B0b_sub_221_p10 c4_B0b_sub_221_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩) (by decide +kernel) c4_B0b_sub_221_p12 c4_B0b_sub_221_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩) (by decide +kernel) c4_B0b_sub_221_p14 c4_B0b_sub_221_p15))))

private theorem c4_B0b_sub_222_p0 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 206371717 206371717) (.lf 226010571 228698628)) (.spT (.lf 205115978 205115978) (.lf 224691443 227269572))) (.spC (.lf 309228869 313593890) (.lf 309228869 313593890))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_222_p1 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 203959894 203959894) (.lf 223456925 225919598)) (.spT (.lf 202899888 202899888) (.lf 222584898 224611558))) (.spC (.lf 306436756 310013686) (.lf 306436756 310013686))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_222_p2 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 201932744 201932744) (.lf 221513364 223461925)) (.spT (.lf 201055580 201055580) (.lf 220648922 222381372))) (.spC (.lf 303771462 306824587) (.lf 303771462 306824587))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_222_p3 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 200265827 200265827) (.lf 219924018 221445839)) (.spT (.lf 199561204 199561204) (.lf 219174521 220589270))) (.lf 301702979 304242348)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_222_p4 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 198939707 198939707) (.lf 218658799 219892255)) (.spT (.lf 198399586 198399586) (.lf 218126005 219146343))) (.lf 301568728 301568728)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_222_p5 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 197939339 197939339) (.lf 217672925 218549339)) (.spT (.lf 197557697 197557697) (.lf 217354068 218017911))) (.lf 300170921 300170921)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_222_p6 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 197253618 197253618) (.lf 217065391 217604150)) (.spT (.lf 197026273 197026273) (.lf 216959505 217286494))) (.lf 299247410 299247410)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_222_p7 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 196875050 196875050) (.lf 216853620 217101204)) (.spT (.lf 196799539 196799539) (.lf 216853620 216889536))) (.lf 298788136 298788136)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_222 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 206371717 206371717) (.lf 226010571 228698628)) (.spT (.lf 205115978 205115978) (.lf 224691443 227269572))) (.spC (.lf 309228869 313593890) (.lf 309228869 313593890))) (.spT (.spC (.spT (.lf 203959894 203959894) (.lf 223456925 225919598)) (.spT (.lf 202899888 202899888) (.lf 222584898 224611558))) (.spC (.lf 306436756 310013686) (.lf 306436756 310013686)))) (.spC (.spT (.spC (.spT (.lf 201932744 201932744) (.lf 221513364 223461925)) (.spT (.lf 201055580 201055580) (.lf 220648922 222381372))) (.spC (.lf 303771462 306824587) (.lf 303771462 306824587))) (.spT (.spC (.spT (.lf 200265827 200265827) (.lf 219924018 221445839)) (.spT (.lf 199561204 199561204) (.lf 219174521 220589270))) (.lf 301702979 304242348)))) (.spC (.spC (.spT (.spC (.spT (.lf 198939707 198939707) (.lf 218658799 219892255)) (.spT (.lf 198399586 198399586) (.lf 218126005 219146343))) (.lf 301568728 301568728)) (.spT (.spC (.spT (.lf 197939339 197939339) (.lf 217672925 218549339)) (.spT (.lf 197557697 197557697) (.lf 217354068 218017911))) (.lf 300170921 300170921))) (.spC (.spT (.spC (.spT (.lf 197253618 197253618) (.lf 217065391 217604150)) (.spT (.lf 197026273 197026273) (.lf 216959505 217286494))) (.lf 299247410 299247410)) (.spT (.spC (.spT (.lf 196875050 196875050) (.lf 216853620 217101204)) (.spT (.lf 196799539 196799539) (.lf 216853620 216889536))) (.lf 298788136 298788136))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) c4_B0b_sub_222_p0 c4_B0b_sub_222_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) c4_B0b_sub_222_p2 c4_B0b_sub_222_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) c4_B0b_sub_222_p4 c4_B0b_sub_222_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) c4_B0b_sub_222_p6 c4_B0b_sub_222_p7)))

private theorem c4_B0b_sub_223_p0 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 392666769 399200867) (.lf 474931729 484858197)) (.spT (.lf 389686895 394970305) (.lf 471151613 478954550))) (.spC (.lf 595488271 608909115) (.spT (.lf 552613951 563713213) (.lf 593162144 605419926)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_223_p1 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 385656705 390463245) (.lf 467285987 473758429)) (.spT (.lf 382841693 386616669) (.lf 463875140 469303860))) (.spC (.lf 587118780 596504404) (.spT (.lf 544847052 551943723) (.lf 584825347 593064255)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_223_p2 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 381190726 383909433) (.lf 461874724 466240044)) (.spT (.lf 379889734 381583623) (.lf 420094047 422608433))) (.spC (.lf 581451610 585923746) (.lf 580315963 584788098))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_223_p3 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 379149571 380612172) (.lf 419275551 420738152)) (.spT (.lf 379149571 379382624) (.lf 419275551 419508605))) (.spC (.lf 579751460 580804211) (.lf 579751460 580804211))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_223 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 392666769 399200867) (.lf 474931729 484858197)) (.spT (.lf 389686895 394970305) (.lf 471151613 478954550))) (.spC (.lf 595488271 608909115) (.spT (.lf 552613951 563713213) (.lf 593162144 605419926)))) (.spT (.spC (.spT (.lf 385656705 390463245) (.lf 467285987 473758429)) (.spT (.lf 382841693 386616669) (.lf 463875140 469303860))) (.spC (.lf 587118780 596504404) (.spT (.lf 544847052 551943723) (.lf 584825347 593064255))))) (.spC (.spT (.spC (.spT (.lf 381190726 383909433) (.lf 461874724 466240044)) (.spT (.lf 379889734 381583623) (.lf 420094047 422608433))) (.spC (.lf 581451610 585923746) (.lf 580315963 584788098))) (.spT (.spC (.spT (.lf 379149571 380612172) (.lf 419275551 420738152)) (.spT (.lf 379149571 379382624) (.lf 419275551 419508605))) (.spC (.lf 579751460 580804211) (.lf 579751460 580804211))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) c4_B0b_sub_223_p0 c4_B0b_sub_223_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) c4_B0b_sub_223_p2 c4_B0b_sub_223_p3))

private theorem c4_B0b_sub_224_p0 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 757873168 778270710) (.lf 914674513 944872139)) (.spT (.lf 745960833 760728877) (.lf 903047617 923454674))) (.spC (.spT (.lf 1069903005 1112585607) (.lf 1146004893 1193164076)) (.spT (.lf 1057438116 1084596107) (.lf 1132653379 1164235798)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_224_p1 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 741260758 748646767) (.lf 896222597 908401241)) (.spT (.lf 738221375 741627536) (.lf 894475575 897881736))) (.spC (.spT (.lf 1048096241 1066174872) (.lf 1125000578 1143079208)) (.spT (.lf 1047073708 1053079162) (.lf 1123903016 1129908470)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_224 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 757873168 778270710) (.lf 914674513 944872139)) (.spT (.lf 745960833 760728877) (.lf 903047617 923454674))) (.spC (.spT (.lf 1069903005 1112585607) (.lf 1146004893 1193164076)) (.spT (.lf 1057438116 1084596107) (.lf 1132653379 1164235798)))) (.spT (.spC (.spT (.lf 741260758 748646767) (.lf 896222597 908401241)) (.spT (.lf 738221375 741627536) (.lf 894475575 897881736))) (.spC (.spT (.lf 1048096241 1066174872) (.lf 1125000578 1143079208)) (.spT (.lf 1047073708 1053079162) (.lf 1123903016 1129908470))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) c4_B0b_sub_224_p0 c4_B0b_sub_224_p1)

private theorem c4_B0b_sub_225_p0 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩
      (.spC (.spT (.spC (.lf 1432833362 1492829012) (.lf 1432833362 1492829012)) (.lf 1709560836 1800303982)) (.spT (.lf 1418675213 1439104315) (.lf 1696308426 1725890272))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_225_p1 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spC (.spT (.spC (.lf 1974471319 2089649224) (.lf 1974471319 2089649224)) (.spC (.spT (.lf 2224548325 2401857666) (.lf 2281171429 2468966530)) (.lf 2216159717 2364108930))) (.spT (.lf 1964504705 2002383685) (.spC (.lf 2215944953 2262000852) (.lf 2215944953 2262000852)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_225 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 1432833362 1492829012) (.lf 1432833362 1492829012)) (.lf 1709560836 1800303982)) (.spT (.lf 1418675213 1439104315) (.lf 1696308426 1725890272))) (.spC (.spT (.spC (.lf 1974471319 2089649224) (.lf 1974471319 2089649224)) (.spC (.spT (.lf 2224548325 2401857666) (.lf 2281171429 2468966530)) (.lf 2216159717 2364108930))) (.spT (.lf 1964504705 2002383685) (.spC (.lf 2215944953 2262000852) (.lf 2215944953 2262000852))))) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩) (by decide +kernel) c4_B0b_sub_225_p0 c4_B0b_sub_225_p1)

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 110334083 110334083) (.lf 120386307 121417843)) (.spT (.lf 109985283 109985283) (.lf 120151178 121065149))) (.lf 163610045 163610045)) (.spT (.spC (.spT (.lf 109650169 109650169) (.lf 119758306 120694385)) (.spT (.lf 109328478 109328478) (.lf 119408136 120344215))) (.lf 162614504 162614504))) (.spC (.spT (.spC (.spT (.lf 109019958 109019958) (.lf 119060793 119929511)) (.spT (.lf 108724371 108724371) (.lf 118770684 119581380))) (.lf 161697969 161697969)) (.spT (.spC (.spT (.lf 108441490 108441490) (.lf 118480575 119329784)) (.spT (.lf 108171102 108171102) (.lf 118191879 118983349))) (.lf 160857603 160857603)))) (.spC (.spC (.spT (.spC (.spT (.lf 107913003 107913003) (.lf 117974585 118730661)) (.spT (.lf 107667001 107667001) (.lf 117687682 118386378))) (.lf 160090858 160090858)) (.spT (.spC (.spT (.lf 107432914 107432914) (.lf 117514645 118136046)) (.spT (.lf 107210572 107210572) (.lf 117228860 117850262))) (.lf 159395449 159395449))) (.spC (.spT (.spC (.spT (.lf 106999812 106999812) (.lf 116943518 117566021)) (.spT (.lf 106800483 106800483) (.lf 116829649 117395217))) (.lf 158769338 158769338)) (.spT (.spC (.spT (.lf 106612441 106612441) (.lf 116601578 117090341)) (.spT (.lf 106435554 106435554) (.lf 116431274 116920037))) (.lf 158210718 158210718))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 106269695 106269695) (.lf 116317104 116748781)) (.spT (.lf 106114750 106114750) (.lf 116147049 116578726))) (.lf 157717999 157717999)) (.spT (.spC (.spT (.lf 105970608 105970608) (.lf 115976995 116388845)) (.spT (.lf 105837171 105837171) (.lf 115863847 116219123))) (.lf 157289795 157289795))) (.spC (.spT (.spC (.spT (.lf 105714345 105714345) (.lf 115709940 116065697)) (.spT (.lf 105602047 105602047) (.lf 115597272 115896695))) (.lf 156924915 156924915)) (.spT (.spC (.spT (.lf 105500198 105500198) (.lf 115524926 115804181)) (.spT (.lf 105408730 105408730) (.lf 115412163 115691419))) (.lf 156622352 156622352)))) (.spC (.spC (.spT (.spC (.spT (.lf 105327581 105327581) (.lf 115356304 115569345)) (.spT (.lf 105256694 105256694) (.lf 115300005 115513046))) (.lf 156381280 156381280)) (.spT (.spC (.spT (.lf 105196023 105196023) (.lf 115243706 115390570)) (.spT (.lf 105145526 105145526) (.lf 115187462 115334326))) (.lf 156201043 156201043))) (.spC (.spT (.spC (.spT (.lf 105105169 105105169) (.lf 115187462 115268122)) (.spT (.lf 105074925 105074925) (.lf 115131246 115211905))) (.lf 156081154 156081154)) (.spT (.spC (.spT (.lf 105054774 105054774) (.lf 115131246 115192004)) (.spT (.lf 105044701 105044701) (.lf 115187462 115192004))) (.lf 156021290 156021290)))))) = true) ∧
    (evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 206371717 206371717) (.lf 226010571 228698628)) (.spT (.lf 205115978 205115978) (.lf 224691443 227269572))) (.spC (.lf 309228869 313593890) (.lf 309228869 313593890))) (.spT (.spC (.spT (.lf 203959894 203959894) (.lf 223456925 225919598)) (.spT (.lf 202899888 202899888) (.lf 222584898 224611558))) (.spC (.lf 306436756 310013686) (.lf 306436756 310013686)))) (.spC (.spT (.spC (.spT (.lf 201932744 201932744) (.lf 221513364 223461925)) (.spT (.lf 201055580 201055580) (.lf 220648922 222381372))) (.spC (.lf 303771462 306824587) (.lf 303771462 306824587))) (.spT (.spC (.spT (.lf 200265827 200265827) (.lf 219924018 221445839)) (.spT (.lf 199561204 199561204) (.lf 219174521 220589270))) (.lf 301702979 304242348)))) (.spC (.spC (.spT (.spC (.spT (.lf 198939707 198939707) (.lf 218658799 219892255)) (.spT (.lf 198399586 198399586) (.lf 218126005 219146343))) (.lf 301568728 301568728)) (.spT (.spC (.spT (.lf 197939339 197939339) (.lf 217672925 218549339)) (.spT (.lf 197557697 197557697) (.lf 217354068 218017911))) (.lf 300170921 300170921))) (.spC (.spT (.spC (.spT (.lf 197253618 197253618) (.lf 217065391 217604150)) (.spT (.lf 197026273 197026273) (.lf 216959505 217286494))) (.lf 299247410 299247410)) (.spT (.spC (.spT (.lf 196875050 196875050) (.lf 216853620 217101204)) (.spT (.lf 196799539 196799539) (.lf 216853620 216889536))) (.lf 298788136 298788136))))) = true) ∧
    (evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 392666769 399200867) (.lf 474931729 484858197)) (.spT (.lf 389686895 394970305) (.lf 471151613 478954550))) (.spC (.lf 595488271 608909115) (.spT (.lf 552613951 563713213) (.lf 593162144 605419926)))) (.spT (.spC (.spT (.lf 385656705 390463245) (.lf 467285987 473758429)) (.spT (.lf 382841693 386616669) (.lf 463875140 469303860))) (.spC (.lf 587118780 596504404) (.spT (.lf 544847052 551943723) (.lf 584825347 593064255))))) (.spC (.spT (.spC (.spT (.lf 381190726 383909433) (.lf 461874724 466240044)) (.spT (.lf 379889734 381583623) (.lf 420094047 422608433))) (.spC (.lf 581451610 585923746) (.lf 580315963 584788098))) (.spT (.spC (.spT (.lf 379149571 380612172) (.lf 419275551 420738152)) (.spT (.lf 379149571 379382624) (.lf 419275551 419508605))) (.spC (.lf 579751460 580804211) (.lf 579751460 580804211))))) = true) ∧
    (evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 757873168 778270710) (.lf 914674513 944872139)) (.spT (.lf 745960833 760728877) (.lf 903047617 923454674))) (.spC (.spT (.lf 1069903005 1112585607) (.lf 1146004893 1193164076)) (.spT (.lf 1057438116 1084596107) (.lf 1132653379 1164235798)))) (.spT (.spC (.spT (.lf 741260758 748646767) (.lf 896222597 908401241)) (.spT (.lf 738221375 741627536) (.lf 894475575 897881736))) (.spC (.spT (.lf 1048096241 1066174872) (.lf 1125000578 1143079208)) (.spT (.lf 1047073708 1053079162) (.lf 1123903016 1129908470))))) = true) ∧
    (evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 1432833362 1492829012) (.lf 1432833362 1492829012)) (.lf 1709560836 1800303982)) (.spT (.lf 1418675213 1439104315) (.lf 1696308426 1725890272))) (.spC (.spT (.spC (.lf 1974471319 2089649224) (.lf 1974471319 2089649224)) (.spC (.spT (.lf 2224548325 2401857666) (.lf 2281171429 2468966530)) (.lf 2216159717 2364108930))) (.spT (.lf 1964504705 2002383685) (.spC (.lf 2215944953 2262000852) (.lf 2215944953 2262000852))))) = true) :=
  ⟨c4_B0b_sub_221, c4_B0b_sub_222, c4_B0b_sub_223, c4_B0b_sub_224, c4_B0b_sub_225⟩

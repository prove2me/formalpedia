-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B4_P05_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:10:52.329519+00:00
-- url     : https://prove2.me/submissions/f9d165cf-5b27-4b73-b8b1-ffbfe9aa14af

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
import Definitions.hex_6f.hex_03.Def_YuHalf_Cert_Data_C4_B4_Base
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

private theorem c4_B4_sub_112_p0 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18620271 18620271) (.lf 20388632 21527195)) (.spT (.lf 18605133 18605133) (.lf 20378705 21517269))) (.lf 31611710 33481643)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_112_p1 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩ ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18590142 18590142) (.lf 20368731 21502045)) (.spT (.lf 18575298 18575298) (.lf 20348897 21472295))) (.lf 31580854 33323446)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_112_p2 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩ ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18560601 18560601) (.lf 20341096 21449483)) (.spT (.lf 18546048 18546048) (.lf 20341096 21429579))) (.lf 31636028 33352800)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_112_p3 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩ ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18531640 18531640) (.lf 20321232 21401833)) (.spT (.lf 18517376 18517376) (.lf 20301348 21372007))) (.lf 31605134 33283584)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_112_p4 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18503255 18503255) (.lf 20279529 21357680)) (.spT (.lf 18489276 18489276) (.lf 20279529 21337914))) (.lf 31473197 33138782)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_112_p5 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩ ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18475439 18475439) (.lf 20261808 21315047)) (.spT (.lf 18461744 18461744) (.lf 20261808 21295202))) (.lf 31442477 33082477)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_112_p6 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩ ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18448188 18448188) (.lf 20242031 21270283)) (.spT (.lf 18434772 18434772) (.lf 20242031 21250458))) (.lf 31411786 33026228)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_112_p7 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18421496 18421496) (.lf 20232191 21235619)) (.spT (.lf 18408358 18408358) (.lf 20212394 21215823))) (.lf 31365795 32954555)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_112_p8 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18395357 18395357) (.lf 20202471 21200494)) (.spT (.lf 18382494 18382494) (.lf 20202471 21180707))) (.lf 31350397 32913677)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_112_p9 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩ ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18369767 18369767) (.lf 20182761 21155864)) (.spT (.lf 18357176 18357176) (.lf 20182761 21136097))) (.lf 31319811 32857619)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_112_p10 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩ ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18344721 18344721) (.lf 20172940 21121153)) (.spT (.lf 18332400 18332400) (.lf 20163066 21111279))) (.lf 31289248 32801615)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_112_p11 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩ ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18320214 18320214) (.lf 20153250 21086444)) (.spT (.lf 18308160 18308160) (.lf 20143385 21066715))) (.lf 31258707 32745640)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_112_p12 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18296240 18296240) (.lf 20133550 21051681)) (.spT (.lf 18284453 18284453) (.lf 20123695 21022116))) (.lf 31328563 32689625)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_112_p13 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩ ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18272797 18272797) (.lf 20123743 21017019)) (.spT (.lf 18261273 18261273) (.lf 20104052 20997329))) (.lf 31297983 32633758)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_112_p14 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩ ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18249879 18249879) (.lf 20111758 20982124)) (.spT (.lf 18238616 18238616) (.lf 20101966 20962541))) (.lf 31182429 32593286)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_112_p15 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18227482 18227482) (.lf 20092127 20937673)) (.spT (.lf 18216477 18216477) (.lf 20082345 20927891))) (.lf 31252159 32537502)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_112 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 18620271 18620271) (.lf 20388632 21527195)) (.spT (.lf 18605133 18605133) (.lf 20378705 21517269))) (.lf 31611710 33481643)) (.spT (.spC (.spT (.lf 18590142 18590142) (.lf 20368731 21502045)) (.spT (.lf 18575298 18575298) (.lf 20348897 21472295))) (.lf 31580854 33323446))) (.spC (.spT (.spC (.spT (.lf 18560601 18560601) (.lf 20341096 21449483)) (.spT (.lf 18546048 18546048) (.lf 20341096 21429579))) (.lf 31636028 33352800)) (.spT (.spC (.spT (.lf 18531640 18531640) (.lf 20321232 21401833)) (.spT (.lf 18517376 18517376) (.lf 20301348 21372007))) (.lf 31605134 33283584)))) (.spC (.spC (.spT (.spC (.spT (.lf 18503255 18503255) (.lf 20279529 21357680)) (.spT (.lf 18489276 18489276) (.lf 20279529 21337914))) (.lf 31473197 33138782)) (.spT (.spC (.spT (.lf 18475439 18475439) (.lf 20261808 21315047)) (.spT (.lf 18461744 18461744) (.lf 20261808 21295202))) (.lf 31442477 33082477))) (.spC (.spT (.spC (.spT (.lf 18448188 18448188) (.lf 20242031 21270283)) (.spT (.lf 18434772 18434772) (.lf 20242031 21250458))) (.lf 31411786 33026228)) (.spT (.spC (.spT (.lf 18421496 18421496) (.lf 20232191 21235619)) (.spT (.lf 18408358 18408358) (.lf 20212394 21215823))) (.lf 31365795 32954555))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 18395357 18395357) (.lf 20202471 21200494)) (.spT (.lf 18382494 18382494) (.lf 20202471 21180707))) (.lf 31350397 32913677)) (.spT (.spC (.spT (.lf 18369767 18369767) (.lf 20182761 21155864)) (.spT (.lf 18357176 18357176) (.lf 20182761 21136097))) (.lf 31319811 32857619))) (.spC (.spT (.spC (.spT (.lf 18344721 18344721) (.lf 20172940 21121153)) (.spT (.lf 18332400 18332400) (.lf 20163066 21111279))) (.lf 31289248 32801615)) (.spT (.spC (.spT (.lf 18320214 18320214) (.lf 20153250 21086444)) (.spT (.lf 18308160 18308160) (.lf 20143385 21066715))) (.lf 31258707 32745640)))) (.spC (.spC (.spT (.spC (.spT (.lf 18296240 18296240) (.lf 20133550 21051681)) (.spT (.lf 18284453 18284453) (.lf 20123695 21022116))) (.lf 31328563 32689625)) (.spT (.spC (.spT (.lf 18272797 18272797) (.lf 20123743 21017019)) (.spT (.lf 18261273 18261273) (.lf 20104052 20997329))) (.lf 31297983 32633758))) (.spC (.spT (.spC (.spT (.lf 18249879 18249879) (.lf 20111758 20982124)) (.spT (.lf 18238616 18238616) (.lf 20101966 20962541))) (.lf 31182429 32593286)) (.spT (.spC (.spT (.lf 18227482 18227482) (.lf 20092127 20937673)) (.spT (.lf 18216477 18216477) (.lf 20082345 20927891))) (.lf 31252159 32537502)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩) (by decide +kernel) c4_B4_sub_112_p0 c4_B4_sub_112_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩) (by decide +kernel) c4_B4_sub_112_p2 c4_B4_sub_112_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩) (by decide +kernel) c4_B4_sub_112_p4 c4_B4_sub_112_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩) (by decide +kernel) c4_B4_sub_112_p6 c4_B4_sub_112_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩) (by decide +kernel) c4_B4_sub_112_p8 c4_B4_sub_112_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩) (by decide +kernel) c4_B4_sub_112_p10 c4_B4_sub_112_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩) (by decide +kernel) c4_B4_sub_112_p12 c4_B4_sub_112_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩) (by decide +kernel) c4_B4_sub_112_p14 c4_B4_sub_112_p15))))

private theorem c4_B4_sub_113_p0 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18205602 18205602) (.lf 20063017 20903112)) (.spT (.lf 18194854 18194854) (.lf 20063017 20893335))) (.lf 31137177 32497424)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_113_p1 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩ ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18184234 18184234) (.lf 20054374 20868459)) (.spT (.lf 18173741 18173741) (.lf 20054374 20858662))) (.lf 31121981 32457064)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_113_p2 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩ ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18163375 18163375) (.lf 20053183 20843607)) (.spT (.lf 18153135 18153135) (.lf 20033657 20824081))) (.lf 31191584 32401426)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_113_p3 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩ ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18143021 18143021) (.lf 20033609 20811757)) (.spT (.lf 18133033 18133033) (.lf 20014102 20792250))) (.lf 31111200 32308357)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_113_p4 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423240626569648328694283223695360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18123169 18123169) (.lf 20023842 20777151)) (.spT (.lf 18113429 18113429) (.lf 20004344 20757654))) (.lf 31145945 32318059)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_113_p5 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423240626569648328694283223695360, 0, true⟩ ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18103813 18103813) (.lf 20005494 20750751)) (.spT (.lf 18094321 18094321) (.lf 19995726 20731214))) (.lf 31130744 32265344)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_113_p6 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩ ⟨6277101735386680763835789423240936054658150039351948476416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18084952 18084952) (.lf 19996675 20719898)) (.spT (.lf 18075706 18075706) (.lf 19996675 20700332))) (.lf 31050518 32172463)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_113_p7 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423240936054658150039351948476416, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18066581 18066581) (.lf 19977133 20685311)) (.spT (.lf 18057579 18057579) (.lf 19967354 20665754))) (.lf 31035356 32132284)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_113_p8 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18048698 18048698) (.lf 19957609 20650770)) (.spT (.lf 18039938 18039938) (.lf 19957609 20631223))) (.lf 30970418 32042365)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_113_p9 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩ ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18031298 18031298) (.lf 19967402 20635754)) (.spT (.lf 18022779 18022779) (.lf 19947865 20616217))) (.lf 30955296 32002249)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_113_p10 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩ ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18014380 18014380) (.lf 19957657 20601213)) (.spT (.lf 18006100 18006100) (.lf 19938129 20581685))) (.lf 30940188 31962161)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_113_p11 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩ ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17997939 17997939) (.lf 19947912 20579120)) (.spT (.lf 17989897 17989897) (.lf 19928394 20559602))) (.lf 30925081 31934520)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_113_p12 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17981973 17981973) (.lf 19938177 20544589)) (.spT (.lf 17974168 17974168) (.lf 19918668 20525080))) (.lf 30909988 31894447)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_113_p13 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩ ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17966480 17966480) (.lf 19908947 20510110)) (.spT (.lf 17958909 17958909) (.lf 19908947 20510110))) (.lf 30894902 31854429)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_113_p14 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩ ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17951455 17951455) (.lf 19908970 20495116)) (.spT (.lf 17944118 17944118) (.lf 19899225 20475626))) (.lf 30979109 31814406)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_113_p15 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17936897 17936897) (.lf 19906886 20470293)) (.spT (.lf 17929793 17929793) (.lf 19897189 20450900))) (.lf 30879817 31789583)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_113 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 18205602 18205602) (.lf 20063017 20903112)) (.spT (.lf 18194854 18194854) (.lf 20063017 20893335))) (.lf 31137177 32497424)) (.spT (.spC (.spT (.lf 18184234 18184234) (.lf 20054374 20868459)) (.spT (.lf 18173741 18173741) (.lf 20054374 20858662))) (.lf 31121981 32457064))) (.spC (.spT (.spC (.spT (.lf 18163375 18163375) (.lf 20053183 20843607)) (.spT (.lf 18153135 18153135) (.lf 20033657 20824081))) (.lf 31191584 32401426)) (.spT (.spC (.spT (.lf 18143021 18143021) (.lf 20033609 20811757)) (.spT (.lf 18133033 18133033) (.lf 20014102 20792250))) (.lf 31111200 32308357)))) (.spC (.spC (.spT (.spC (.spT (.lf 18123169 18123169) (.lf 20023842 20777151)) (.spT (.lf 18113429 18113429) (.lf 20004344 20757654))) (.lf 31145945 32318059)) (.spT (.spC (.spT (.lf 18103813 18103813) (.lf 20005494 20750751)) (.spT (.lf 18094321 18094321) (.lf 19995726 20731214))) (.lf 31130744 32265344))) (.spC (.spT (.spC (.spT (.lf 18084952 18084952) (.lf 19996675 20719898)) (.spT (.lf 18075706 18075706) (.lf 19996675 20700332))) (.lf 31050518 32172463)) (.spT (.spC (.spT (.lf 18066581 18066581) (.lf 19977133 20685311)) (.spT (.lf 18057579 18057579) (.lf 19967354 20665754))) (.lf 31035356 32132284))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 18048698 18048698) (.lf 19957609 20650770)) (.spT (.lf 18039938 18039938) (.lf 19957609 20631223))) (.lf 30970418 32042365)) (.spT (.spC (.spT (.lf 18031298 18031298) (.lf 19967402 20635754)) (.spT (.lf 18022779 18022779) (.lf 19947865 20616217))) (.lf 30955296 32002249))) (.spC (.spT (.spC (.spT (.lf 18014380 18014380) (.lf 19957657 20601213)) (.spT (.lf 18006100 18006100) (.lf 19938129 20581685))) (.lf 30940188 31962161)) (.spT (.spC (.spT (.lf 17997939 17997939) (.lf 19947912 20579120)) (.spT (.lf 17989897 17989897) (.lf 19928394 20559602))) (.lf 30925081 31934520)))) (.spC (.spC (.spT (.spC (.spT (.lf 17981973 17981973) (.lf 19938177 20544589)) (.spT (.lf 17974168 17974168) (.lf 19918668 20525080))) (.lf 30909988 31894447)) (.spT (.spC (.spT (.lf 17966480 17966480) (.lf 19908947 20510110)) (.spT (.lf 17958909 17958909) (.lf 19908947 20510110))) (.lf 30894902 31854429))) (.spC (.spT (.spC (.spT (.lf 17951455 17951455) (.lf 19908970 20495116)) (.spT (.lf 17944118 17944118) (.lf 19899225 20475626))) (.lf 30979109 31814406)) (.spT (.spC (.spT (.lf 17936897 17936897) (.lf 19906886 20470293)) (.spT (.lf 17929793 17929793) (.lf 19897189 20450900))) (.lf 30879817 31789583)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩) (by decide +kernel) c4_B4_sub_113_p0 c4_B4_sub_113_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩) (by decide +kernel) c4_B4_sub_113_p2 c4_B4_sub_113_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240626569648328694283223695360, 0, true⟩) (by decide +kernel) c4_B4_sub_113_p4 c4_B4_sub_113_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240936054658150039351948476416, 0, true⟩) (by decide +kernel) c4_B4_sub_113_p6 c4_B4_sub_113_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩) (by decide +kernel) c4_B4_sub_113_p8 c4_B4_sub_113_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩) (by decide +kernel) c4_B4_sub_113_p10 c4_B4_sub_113_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩) (by decide +kernel) c4_B4_sub_113_p12 c4_B4_sub_113_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩) (by decide +kernel) c4_B4_sub_113_p14 c4_B4_sub_113_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 18620271 18620271) (.lf 20388632 21527195)) (.spT (.lf 18605133 18605133) (.lf 20378705 21517269))) (.lf 31611710 33481643)) (.spT (.spC (.spT (.lf 18590142 18590142) (.lf 20368731 21502045)) (.spT (.lf 18575298 18575298) (.lf 20348897 21472295))) (.lf 31580854 33323446))) (.spC (.spT (.spC (.spT (.lf 18560601 18560601) (.lf 20341096 21449483)) (.spT (.lf 18546048 18546048) (.lf 20341096 21429579))) (.lf 31636028 33352800)) (.spT (.spC (.spT (.lf 18531640 18531640) (.lf 20321232 21401833)) (.spT (.lf 18517376 18517376) (.lf 20301348 21372007))) (.lf 31605134 33283584)))) (.spC (.spC (.spT (.spC (.spT (.lf 18503255 18503255) (.lf 20279529 21357680)) (.spT (.lf 18489276 18489276) (.lf 20279529 21337914))) (.lf 31473197 33138782)) (.spT (.spC (.spT (.lf 18475439 18475439) (.lf 20261808 21315047)) (.spT (.lf 18461744 18461744) (.lf 20261808 21295202))) (.lf 31442477 33082477))) (.spC (.spT (.spC (.spT (.lf 18448188 18448188) (.lf 20242031 21270283)) (.spT (.lf 18434772 18434772) (.lf 20242031 21250458))) (.lf 31411786 33026228)) (.spT (.spC (.spT (.lf 18421496 18421496) (.lf 20232191 21235619)) (.spT (.lf 18408358 18408358) (.lf 20212394 21215823))) (.lf 31365795 32954555))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 18395357 18395357) (.lf 20202471 21200494)) (.spT (.lf 18382494 18382494) (.lf 20202471 21180707))) (.lf 31350397 32913677)) (.spT (.spC (.spT (.lf 18369767 18369767) (.lf 20182761 21155864)) (.spT (.lf 18357176 18357176) (.lf 20182761 21136097))) (.lf 31319811 32857619))) (.spC (.spT (.spC (.spT (.lf 18344721 18344721) (.lf 20172940 21121153)) (.spT (.lf 18332400 18332400) (.lf 20163066 21111279))) (.lf 31289248 32801615)) (.spT (.spC (.spT (.lf 18320214 18320214) (.lf 20153250 21086444)) (.spT (.lf 18308160 18308160) (.lf 20143385 21066715))) (.lf 31258707 32745640)))) (.spC (.spC (.spT (.spC (.spT (.lf 18296240 18296240) (.lf 20133550 21051681)) (.spT (.lf 18284453 18284453) (.lf 20123695 21022116))) (.lf 31328563 32689625)) (.spT (.spC (.spT (.lf 18272797 18272797) (.lf 20123743 21017019)) (.spT (.lf 18261273 18261273) (.lf 20104052 20997329))) (.lf 31297983 32633758))) (.spC (.spT (.spC (.spT (.lf 18249879 18249879) (.lf 20111758 20982124)) (.spT (.lf 18238616 18238616) (.lf 20101966 20962541))) (.lf 31182429 32593286)) (.spT (.spC (.spT (.lf 18227482 18227482) (.lf 20092127 20937673)) (.spT (.lf 18216477 18216477) (.lf 20082345 20927891))) (.lf 31252159 32537502)))))) = true) ∧
    (evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 18205602 18205602) (.lf 20063017 20903112)) (.spT (.lf 18194854 18194854) (.lf 20063017 20893335))) (.lf 31137177 32497424)) (.spT (.spC (.spT (.lf 18184234 18184234) (.lf 20054374 20868459)) (.spT (.lf 18173741 18173741) (.lf 20054374 20858662))) (.lf 31121981 32457064))) (.spC (.spT (.spC (.spT (.lf 18163375 18163375) (.lf 20053183 20843607)) (.spT (.lf 18153135 18153135) (.lf 20033657 20824081))) (.lf 31191584 32401426)) (.spT (.spC (.spT (.lf 18143021 18143021) (.lf 20033609 20811757)) (.spT (.lf 18133033 18133033) (.lf 20014102 20792250))) (.lf 31111200 32308357)))) (.spC (.spC (.spT (.spC (.spT (.lf 18123169 18123169) (.lf 20023842 20777151)) (.spT (.lf 18113429 18113429) (.lf 20004344 20757654))) (.lf 31145945 32318059)) (.spT (.spC (.spT (.lf 18103813 18103813) (.lf 20005494 20750751)) (.spT (.lf 18094321 18094321) (.lf 19995726 20731214))) (.lf 31130744 32265344))) (.spC (.spT (.spC (.spT (.lf 18084952 18084952) (.lf 19996675 20719898)) (.spT (.lf 18075706 18075706) (.lf 19996675 20700332))) (.lf 31050518 32172463)) (.spT (.spC (.spT (.lf 18066581 18066581) (.lf 19977133 20685311)) (.spT (.lf 18057579 18057579) (.lf 19967354 20665754))) (.lf 31035356 32132284))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 18048698 18048698) (.lf 19957609 20650770)) (.spT (.lf 18039938 18039938) (.lf 19957609 20631223))) (.lf 30970418 32042365)) (.spT (.spC (.spT (.lf 18031298 18031298) (.lf 19967402 20635754)) (.spT (.lf 18022779 18022779) (.lf 19947865 20616217))) (.lf 30955296 32002249))) (.spC (.spT (.spC (.spT (.lf 18014380 18014380) (.lf 19957657 20601213)) (.spT (.lf 18006100 18006100) (.lf 19938129 20581685))) (.lf 30940188 31962161)) (.spT (.spC (.spT (.lf 17997939 17997939) (.lf 19947912 20579120)) (.spT (.lf 17989897 17989897) (.lf 19928394 20559602))) (.lf 30925081 31934520)))) (.spC (.spC (.spT (.spC (.spT (.lf 17981973 17981973) (.lf 19938177 20544589)) (.spT (.lf 17974168 17974168) (.lf 19918668 20525080))) (.lf 30909988 31894447)) (.spT (.spC (.spT (.lf 17966480 17966480) (.lf 19908947 20510110)) (.spT (.lf 17958909 17958909) (.lf 19908947 20510110))) (.lf 30894902 31854429))) (.spC (.spT (.spC (.spT (.lf 17951455 17951455) (.lf 19908970 20495116)) (.spT (.lf 17944118 17944118) (.lf 19899225 20475626))) (.lf 30979109 31814406)) (.spT (.spC (.spT (.lf 17936897 17936897) (.lf 19906886 20470293)) (.spT (.lf 17929793 17929793) (.lf 19897189 20450900))) (.lf 30879817 31789583)))))) = true) :=
  ⟨c4_B4_sub_112, c4_B4_sub_113⟩

-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B6_P00_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:08:02.851907+00:00
-- url     : https://prove2.me/submissions/fd237727-f57a-4887-bd1e-737e9a8b6e0a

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
import Definitions.hex_81.hex_f8.Def_YuHalf_Cert_Data_C4_B6_Base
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

private theorem c4_B6_sub_25_p0 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 16142605 25583767) (.lf 20060712 31774377)) (.spT (.lf 16048295 25288096) (.lf 19943513 31520444))) (.spC (.spT (.lf 15861323 25058559) (.lf 19807310 31248343)) (.spT (.lf 15691826 24786551) (.lf 19691704 31017129)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_25_p1 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 15570520 24511815) (.lf 19539476 30770553)) (.spT (.lf 15479464 24338928) (.lf 19425210 30561066))) (.spC (.spT (.lf 15389232 24073222) (.lf 19311978 30334527)) (.spT (.lf 15149418 23809337) (.lf 19199262 30109095)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_25_p2 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 15059875 23620556) (.lf 19085783 29883079)) (.spT (.lf 14971806 23471158) (.lf 18974170 29697057))) (.spC (.spT (.lf 14898928 23298141) (.lf 18881809 29493734)) (.spT (.lf 14811884 23003831) (.lf 18771497 29309880)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_25_p3 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423209175155525234501674067820544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 14666485 22832335) (.lf 18679702 29107548)) (.spT (.lf 14580716 22632634) (.lf 18570464 28943691))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_25_p4 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423209175155525234501674067820544, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 14437554 22464358) (.lf 18480069 28744694)) (.spT (.spC (.lf 14331346 22279144) (.lf 14331346 22279144)) (.lf 18390098 28600740))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_25 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 16142605 25583767) (.lf 20060712 31774377)) (.spT (.lf 16048295 25288096) (.lf 19943513 31520444))) (.spC (.spT (.lf 15861323 25058559) (.lf 19807310 31248343)) (.spT (.lf 15691826 24786551) (.lf 19691704 31017129)))) (.spC (.spC (.spT (.lf 15570520 24511815) (.lf 19539476 30770553)) (.spT (.lf 15479464 24338928) (.lf 19425210 30561066))) (.spC (.spT (.lf 15389232 24073222) (.lf 19311978 30334527)) (.spT (.lf 15149418 23809337) (.lf 19199262 30109095))))) (.spC (.spC (.spC (.spT (.lf 15059875 23620556) (.lf 19085783 29883079)) (.spT (.lf 14971806 23471158) (.lf 18974170 29697057))) (.spC (.spT (.lf 14898928 23298141) (.lf 18881809 29493734)) (.spT (.lf 14811884 23003831) (.lf 18771497 29309880)))) (.spC (.spC (.spT (.lf 14666485 22832335) (.lf 18679702 29107548)) (.spT (.lf 14580716 22632634) (.lf 18570464 28943691))) (.spC (.spT (.lf 14437554 22464358) (.lf 18480069 28744694)) (.spT (.spC (.lf 14331346 22279144) (.lf 14331346 22279144)) (.lf 18390098 28600740)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩) (by decide +kernel) c4_B6_sub_25_p0 c4_B6_sub_25_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩) (by decide +kernel) c4_B6_sub_25_p2 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209175155525234501674067820544, 0, true⟩) (by decide +kernel) c4_B6_sub_25_p3 c4_B6_sub_25_p4)))

private theorem c4_B6_sub_26_p0 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209252526777689837941249015808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 14256032 22098990) (.lf 14256032 22098990)) (.lf 18293455 28423095)) (.spT (.spC (.lf 14164863 21927587) (.lf 14164863 21927587)) (.lf 18222136 28262626))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_26_p1 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423209252526777689837941249015808, 0, true⟩ ⟨6277101735386680763835789423209271869590803672008044314624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.lf 14095698 21798433) (.spT (.lf 11956480 18548524) (.lf 14040637 21729606))) (.lf 18133160 28102539)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_26_p2 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423209271869590803672008044314624, 0, true⟩ ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11919769 18483599) (.lf 13997527 21654914)) (.spT (.lf 11884916 18404194) (.lf 13956598 21566236))) (.lf 18062534 27943631)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_26_p3 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423209310555217031340141634912256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11844662 18342292) (.lf 13909328 21493624)) (.spT (.lf 11804197 18271598) (.lf 13861809 21412164))) (.lf 17975000 27785807)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_26_p4 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423209310555217031340141634912256, 0, true⟩ ⟨6277101735386680763835789423209329898030145174208430211072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11769693 18206042) (.lf 13821291 21337428)) (.spT (.lf 11746660 18144551) (.lf 13794243 21269809))) (.lf 17904922 27645651)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_26_p5 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423209329898030145174208430211072, 0, true⟩ ⟨6277101735386680763835789423209349240843259008275225509888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11700853 18071065) (.lf 13740451 21184136)) (.spT (.lf 11666472 17905891) (.lf 13700078 21116847))) (.lf 17817632 27488521)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_26_p6 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423209349240843259008275225509888, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11630444 17839007) (.lf 13657769 21040047)) (.spT (.lf 11596371 17775028) (.lf 13617756 20966690))) (.lf 17748167 27358275)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_26_p7 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209387926469486676408816107520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11507842 17704497) (.lf 13576071 20886388)) (.spT (.lf 11474226 17647696) (.lf 13536414 20820293))) (.lf 17680214 27213777)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_26_p8 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423209387926469486676408816107520, 0, true⟩ ⟨6277101735386680763835789423209407269282600510475611406336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11440654 17589210) (.lf 13496808 20752524)) (.spT (.lf 11407169 17526046) (.lf 13457305 20680102))) (.lf 17611285 27084536)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_26_p9 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423209407269282600510475611406336, 0, true⟩ ⟨6277101735386680763835789423209426612095714344542406705152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11321400 17411909) (.lf 13417956 20609157)) (.spT (.lf 11293733 17354141) (.lf 13385165 20543575))) (.lf 17542625 26955831)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_26_p10 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423209426612095714344542406705152, 0, true⟩ ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11252628 17298442) (.lf 13336448 20476268)) (.spT (.lf 11230693 17239645) (.lf 13310451 20411275))) (.lf 17474233 26827595)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_26_p11 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423209465297721942012675997302784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11194685 17133791) (.lf 13267775 20347080)) (.spT (.lf 11172948 17075623) (.lf 13242012 20282673))) (.lf 17406004 26699703)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_26_p12 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423209465297721942012675997302784, 0, true⟩ ⟨6277101735386680763835789423209484640535055846742792601600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11140247 17017030) (.lf 13203255 20214694)) (.spT (.lf 11107736 16968565) (.lf 13164724 20156897))) (.lf 17355059 26580832)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_26_p13 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423209484640535055846742792601600, 0, true⟩ ⟨6277101735386680763835789423209503983348169680809587900416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11023951 16859688) (.lf 13126193 20089962)) (.spT (.lf 10997090 16803591) (.lf 13094209 20025994))) (.lf 17287398 26454033)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_26_p14 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423209503983348169680809587900416, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10970291 16748278) (.lf 13062300 19962828)) (.spT (.lf 10938152 16700293) (.lf 13024032 19905425))) (.lf 17236850 26352937)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_26 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 14256032 22098990) (.lf 14256032 22098990)) (.lf 18293455 28423095)) (.spT (.spC (.lf 14164863 21927587) (.lf 14164863 21927587)) (.lf 18222136 28262626))) (.spC (.spT (.spC (.lf 14095698 21798433) (.spT (.lf 11956480 18548524) (.lf 14040637 21729606))) (.lf 18133160 28102539)) (.spT (.spC (.spT (.lf 11919769 18483599) (.lf 13997527 21654914)) (.spT (.lf 11884916 18404194) (.lf 13956598 21566236))) (.lf 18062534 27943631)))) (.spC (.spC (.spT (.spC (.spT (.lf 11844662 18342292) (.lf 13909328 21493624)) (.spT (.lf 11804197 18271598) (.lf 13861809 21412164))) (.lf 17975000 27785807)) (.spT (.spC (.spT (.lf 11769693 18206042) (.lf 13821291 21337428)) (.spT (.lf 11746660 18144551) (.lf 13794243 21269809))) (.lf 17904922 27645651))) (.spC (.spT (.spC (.spT (.lf 11700853 18071065) (.lf 13740451 21184136)) (.spT (.lf 11666472 17905891) (.lf 13700078 21116847))) (.lf 17817632 27488521)) (.spT (.spC (.spT (.lf 11630444 17839007) (.lf 13657769 21040047)) (.spT (.lf 11596371 17775028) (.lf 13617756 20966690))) (.lf 17748167 27358275))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11507842 17704497) (.lf 13576071 20886388)) (.spT (.lf 11474226 17647696) (.lf 13536414 20820293))) (.lf 17680214 27213777)) (.spT (.spC (.spT (.lf 11440654 17589210) (.lf 13496808 20752524)) (.spT (.lf 11407169 17526046) (.lf 13457305 20680102))) (.lf 17611285 27084536))) (.spC (.spT (.spC (.spT (.lf 11321400 17411909) (.lf 13417956 20609157)) (.spT (.lf 11293733 17354141) (.lf 13385165 20543575))) (.lf 17542625 26955831)) (.spT (.spC (.spT (.lf 11252628 17298442) (.lf 13336448 20476268)) (.spT (.lf 11230693 17239645) (.lf 13310451 20411275))) (.lf 17474233 26827595)))) (.spC (.spC (.spT (.spC (.spT (.lf 11194685 17133791) (.lf 13267775 20347080)) (.spT (.lf 11172948 17075623) (.lf 13242012 20282673))) (.lf 17406004 26699703)) (.spT (.spC (.spT (.lf 11140247 17017030) (.lf 13203255 20214694)) (.spT (.lf 11107736 16968565) (.lf 13164724 20156897))) (.lf 17355059 26580832))) (.spC (.spT (.spC (.spT (.lf 11023951 16859688) (.lf 13126193 20089962)) (.spT (.lf 10997090 16803591) (.lf 13094209 20025994))) (.lf 17287398 26454033)) (.spT (.spC (.spT (.lf 10970291 16748278) (.lf 13062300 19962828)) (.spT (.lf 10938152 16700293) (.lf 13024032 19905425))) (.lf 17236850 26352937)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209252526777689837941249015808, 0, true⟩) (by decide +kernel) c4_B6_sub_26_p0 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209271869590803672008044314624, 0, true⟩) (by decide +kernel) c4_B6_sub_26_p1 c4_B6_sub_26_p2)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209329898030145174208430211072, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209310555217031340141634912256, 0, true⟩) (by decide +kernel) c4_B6_sub_26_p3 c4_B6_sub_26_p4) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209349240843259008275225509888, 0, true⟩) (by decide +kernel) c4_B6_sub_26_p5 c4_B6_sub_26_p6))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209407269282600510475611406336, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209387926469486676408816107520, 0, true⟩) (by decide +kernel) c4_B6_sub_26_p7 c4_B6_sub_26_p8) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209426612095714344542406705152, 0, true⟩) (by decide +kernel) c4_B6_sub_26_p9 c4_B6_sub_26_p10)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209484640535055846742792601600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209465297721942012675997302784, 0, true⟩) (by decide +kernel) c4_B6_sub_26_p11 c4_B6_sub_26_p12) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209503983348169680809587900416, 0, true⟩) (by decide +kernel) c4_B6_sub_26_p13 c4_B6_sub_26_p14))))

private theorem c4_B6_sub_27_p0 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209542668974397348943178498048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10912737 16649343) (.lf 12993771 19847028)) (.spT (.lf 10886185 16593893) (.lf 12962156 19783798))) (.lf 17176552 26231328)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_27_p1 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423209542668974397348943178498048, 0, true⟩ ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10854323 16538442) (.lf 12924218 19719012)) (.spT (.lf 10782778 16443869) (.lf 12899024 19668625))) (.lf 17109587 26122510)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_27_p2 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩ ⟨6277101735386680763835789423209581354600625017076769095680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10751311 16397519) (.lf 12861381 19612864)) (.spT (.lf 10730312 16347279) (.lf 12836261 19556344))) (.lf 17059656 26005875)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_27_p3 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423209581354600625017076769095680, 0, true⟩ ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10705958 16296515) (.lf 12807127 19498297)) (.spT (.lf 10674715 16243567) (.lf 12769752 19436005))) (.lf 17009725 25906013)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_27_p4 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423209620040226852685210359693312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10653844 16150580) (.lf 12744785 19386561)) (.spT (.lf 10627884 16102567) (.lf 12713731 19330662))) (.lf 16959922 25806570)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_27_p5 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423209620040226852685210359693312, 0, true⟩ ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10602006 16055109) (.lf 12682773 19275345)) (.spT (.lf 10521578 15959457) (.lf 12645653 19219664))) (.lf 16893866 25690972)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_27_p6 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩ ⟨6277101735386680763835789423209658725853080353343950290944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10455040 15913505) (.lf 12624954 19168376)) (.spT (.lf 10429565 15872216) (.lf 12594192 19119156))) (.lf 16844324 25591984)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_27_p7 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423209658725853080353343950290944, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10449814 15826146) (.lf 12559401 19064116)) (.spT (.lf 10429344 15783284) (.lf 12534798 19014912))) (.lf 16795072 25493479)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_27_p8 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10356757 15735332) (.lf 12506272 18959605)) (.spT (.lf 10336548 15692818) (.lf 12481870 18910800))) (.lf 16745980 25411187)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_27_p9 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩ ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10311332 15603444) (.lf 12451420 18862215)) (.spT (.lf 10286146 15556659) (.lf 12421006 18807470))) (.lf 16696967 25313162)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_27_p10 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩ ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10262377 15523045) (.lf 12392304 18766343)) (.spT (.lf 10242372 15475015) (.lf 12368148 18711991))) (.lf 16664451 25215503)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_27_p11 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩ ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10222368 15437146) (.lf 12343991 18667800)) (.spT (.lf 10154297 15347153) (.lf 12319905 18619628))) (.lf 16615677 25134213)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_27_p12 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10129592 15303244) (.lf 12289932 18567757)) (.spT (.lf 10114747 15266001) (.lf 12271920 18525730))) (.lf 16567155 25045306)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_27_p13 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩ ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10090105 15228140) (.lf 12242024 18479928)) (.spT (.lf 10065435 15188200) (.lf 12212092 18432037))) (.lf 16518713 24956496)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_27_p14 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩ ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9998185 15150580) (.lf 12188263 18388087)) (.spT (.lf 9978581 15109131) (.lf 12164365 18340290))) (.lf 16486482 24875916)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_27_p15 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9960692 15075170) (.lf 12142557 18300537)) (.spT (.lf 9941350 15034277) (.lf 12118980 18253381))) (.lf 16438228 24779410)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_27 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10912737 16649343) (.lf 12993771 19847028)) (.spT (.lf 10886185 16593893) (.lf 12962156 19783798))) (.lf 17176552 26231328)) (.spT (.spC (.spT (.lf 10854323 16538442) (.lf 12924218 19719012)) (.spT (.lf 10782778 16443869) (.lf 12899024 19668625))) (.lf 17109587 26122510))) (.spC (.spT (.spC (.spT (.lf 10751311 16397519) (.lf 12861381 19612864)) (.spT (.lf 10730312 16347279) (.lf 12836261 19556344))) (.lf 17059656 26005875)) (.spT (.spC (.spT (.lf 10705958 16296515) (.lf 12807127 19498297)) (.spT (.lf 10674715 16243567) (.lf 12769752 19436005))) (.lf 17009725 25906013)))) (.spC (.spC (.spT (.spC (.spT (.lf 10653844 16150580) (.lf 12744785 19386561)) (.spT (.lf 10627884 16102567) (.lf 12713731 19330662))) (.lf 16959922 25806570)) (.spT (.spC (.spT (.lf 10602006 16055109) (.lf 12682773 19275345)) (.spT (.lf 10521578 15959457) (.lf 12645653 19219664))) (.lf 16893866 25690972))) (.spC (.spT (.spC (.spT (.lf 10455040 15913505) (.lf 12624954 19168376)) (.spT (.lf 10429565 15872216) (.lf 12594192 19119156))) (.lf 16844324 25591984)) (.spT (.spC (.spT (.lf 10449814 15826146) (.lf 12559401 19064116)) (.spT (.lf 10429344 15783284) (.lf 12534798 19014912))) (.lf 16795072 25493479))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10356757 15735332) (.lf 12506272 18959605)) (.spT (.lf 10336548 15692818) (.lf 12481870 18910800))) (.lf 16745980 25411187)) (.spT (.spC (.spT (.lf 10311332 15603444) (.lf 12451420 18862215)) (.spT (.lf 10286146 15556659) (.lf 12421006 18807470))) (.lf 16696967 25313162))) (.spC (.spT (.spC (.spT (.lf 10262377 15523045) (.lf 12392304 18766343)) (.spT (.lf 10242372 15475015) (.lf 12368148 18711991))) (.lf 16664451 25215503)) (.spT (.spC (.spT (.lf 10222368 15437146) (.lf 12343991 18667800)) (.spT (.lf 10154297 15347153) (.lf 12319905 18619628))) (.lf 16615677 25134213)))) (.spC (.spC (.spT (.spC (.spT (.lf 10129592 15303244) (.lf 12289932 18567757)) (.spT (.lf 10114747 15266001) (.lf 12271920 18525730))) (.lf 16567155 25045306)) (.spT (.spC (.spT (.lf 10090105 15228140) (.lf 12242024 18479928)) (.spT (.lf 10065435 15188200) (.lf 12212092 18432037))) (.lf 16518713 24956496))) (.spC (.spT (.spC (.spT (.lf 9998185 15150580) (.lf 12188263 18388087)) (.spT (.lf 9978581 15109131) (.lf 12164365 18340290))) (.lf 16486482 24875916)) (.spT (.spC (.spT (.lf 9960692 15075170) (.lf 12142557 18300537)) (.spT (.lf 9941350 15034277) (.lf 12118980 18253381))) (.lf 16438228 24779410)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209542668974397348943178498048, 0, true⟩) (by decide +kernel) c4_B6_sub_27_p0 c4_B6_sub_27_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209581354600625017076769095680, 0, true⟩) (by decide +kernel) c4_B6_sub_27_p2 c4_B6_sub_27_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209620040226852685210359693312, 0, true⟩) (by decide +kernel) c4_B6_sub_27_p4 c4_B6_sub_27_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209658725853080353343950290944, 0, true⟩) (by decide +kernel) c4_B6_sub_27_p6 c4_B6_sub_27_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩) (by decide +kernel) c4_B6_sub_27_p8 c4_B6_sub_27_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩) (by decide +kernel) c4_B6_sub_27_p10 c4_B6_sub_27_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩) (by decide +kernel) c4_B6_sub_27_p12 c4_B6_sub_27_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩) (by decide +kernel) c4_B6_sub_27_p14 c4_B6_sub_27_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 16142605 25583767) (.lf 20060712 31774377)) (.spT (.lf 16048295 25288096) (.lf 19943513 31520444))) (.spC (.spT (.lf 15861323 25058559) (.lf 19807310 31248343)) (.spT (.lf 15691826 24786551) (.lf 19691704 31017129)))) (.spC (.spC (.spT (.lf 15570520 24511815) (.lf 19539476 30770553)) (.spT (.lf 15479464 24338928) (.lf 19425210 30561066))) (.spC (.spT (.lf 15389232 24073222) (.lf 19311978 30334527)) (.spT (.lf 15149418 23809337) (.lf 19199262 30109095))))) (.spC (.spC (.spC (.spT (.lf 15059875 23620556) (.lf 19085783 29883079)) (.spT (.lf 14971806 23471158) (.lf 18974170 29697057))) (.spC (.spT (.lf 14898928 23298141) (.lf 18881809 29493734)) (.spT (.lf 14811884 23003831) (.lf 18771497 29309880)))) (.spC (.spC (.spT (.lf 14666485 22832335) (.lf 18679702 29107548)) (.spT (.lf 14580716 22632634) (.lf 18570464 28943691))) (.spC (.spT (.lf 14437554 22464358) (.lf 18480069 28744694)) (.spT (.spC (.lf 14331346 22279144) (.lf 14331346 22279144)) (.lf 18390098 28600740)))))) = true) ∧
    (evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 14256032 22098990) (.lf 14256032 22098990)) (.lf 18293455 28423095)) (.spT (.spC (.lf 14164863 21927587) (.lf 14164863 21927587)) (.lf 18222136 28262626))) (.spC (.spT (.spC (.lf 14095698 21798433) (.spT (.lf 11956480 18548524) (.lf 14040637 21729606))) (.lf 18133160 28102539)) (.spT (.spC (.spT (.lf 11919769 18483599) (.lf 13997527 21654914)) (.spT (.lf 11884916 18404194) (.lf 13956598 21566236))) (.lf 18062534 27943631)))) (.spC (.spC (.spT (.spC (.spT (.lf 11844662 18342292) (.lf 13909328 21493624)) (.spT (.lf 11804197 18271598) (.lf 13861809 21412164))) (.lf 17975000 27785807)) (.spT (.spC (.spT (.lf 11769693 18206042) (.lf 13821291 21337428)) (.spT (.lf 11746660 18144551) (.lf 13794243 21269809))) (.lf 17904922 27645651))) (.spC (.spT (.spC (.spT (.lf 11700853 18071065) (.lf 13740451 21184136)) (.spT (.lf 11666472 17905891) (.lf 13700078 21116847))) (.lf 17817632 27488521)) (.spT (.spC (.spT (.lf 11630444 17839007) (.lf 13657769 21040047)) (.spT (.lf 11596371 17775028) (.lf 13617756 20966690))) (.lf 17748167 27358275))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11507842 17704497) (.lf 13576071 20886388)) (.spT (.lf 11474226 17647696) (.lf 13536414 20820293))) (.lf 17680214 27213777)) (.spT (.spC (.spT (.lf 11440654 17589210) (.lf 13496808 20752524)) (.spT (.lf 11407169 17526046) (.lf 13457305 20680102))) (.lf 17611285 27084536))) (.spC (.spT (.spC (.spT (.lf 11321400 17411909) (.lf 13417956 20609157)) (.spT (.lf 11293733 17354141) (.lf 13385165 20543575))) (.lf 17542625 26955831)) (.spT (.spC (.spT (.lf 11252628 17298442) (.lf 13336448 20476268)) (.spT (.lf 11230693 17239645) (.lf 13310451 20411275))) (.lf 17474233 26827595)))) (.spC (.spC (.spT (.spC (.spT (.lf 11194685 17133791) (.lf 13267775 20347080)) (.spT (.lf 11172948 17075623) (.lf 13242012 20282673))) (.lf 17406004 26699703)) (.spT (.spC (.spT (.lf 11140247 17017030) (.lf 13203255 20214694)) (.spT (.lf 11107736 16968565) (.lf 13164724 20156897))) (.lf 17355059 26580832))) (.spC (.spT (.spC (.spT (.lf 11023951 16859688) (.lf 13126193 20089962)) (.spT (.lf 10997090 16803591) (.lf 13094209 20025994))) (.lf 17287398 26454033)) (.spT (.spC (.spT (.lf 10970291 16748278) (.lf 13062300 19962828)) (.spT (.lf 10938152 16700293) (.lf 13024032 19905425))) (.lf 17236850 26352937)))))) = true) ∧
    (evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10912737 16649343) (.lf 12993771 19847028)) (.spT (.lf 10886185 16593893) (.lf 12962156 19783798))) (.lf 17176552 26231328)) (.spT (.spC (.spT (.lf 10854323 16538442) (.lf 12924218 19719012)) (.spT (.lf 10782778 16443869) (.lf 12899024 19668625))) (.lf 17109587 26122510))) (.spC (.spT (.spC (.spT (.lf 10751311 16397519) (.lf 12861381 19612864)) (.spT (.lf 10730312 16347279) (.lf 12836261 19556344))) (.lf 17059656 26005875)) (.spT (.spC (.spT (.lf 10705958 16296515) (.lf 12807127 19498297)) (.spT (.lf 10674715 16243567) (.lf 12769752 19436005))) (.lf 17009725 25906013)))) (.spC (.spC (.spT (.spC (.spT (.lf 10653844 16150580) (.lf 12744785 19386561)) (.spT (.lf 10627884 16102567) (.lf 12713731 19330662))) (.lf 16959922 25806570)) (.spT (.spC (.spT (.lf 10602006 16055109) (.lf 12682773 19275345)) (.spT (.lf 10521578 15959457) (.lf 12645653 19219664))) (.lf 16893866 25690972))) (.spC (.spT (.spC (.spT (.lf 10455040 15913505) (.lf 12624954 19168376)) (.spT (.lf 10429565 15872216) (.lf 12594192 19119156))) (.lf 16844324 25591984)) (.spT (.spC (.spT (.lf 10449814 15826146) (.lf 12559401 19064116)) (.spT (.lf 10429344 15783284) (.lf 12534798 19014912))) (.lf 16795072 25493479))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10356757 15735332) (.lf 12506272 18959605)) (.spT (.lf 10336548 15692818) (.lf 12481870 18910800))) (.lf 16745980 25411187)) (.spT (.spC (.spT (.lf 10311332 15603444) (.lf 12451420 18862215)) (.spT (.lf 10286146 15556659) (.lf 12421006 18807470))) (.lf 16696967 25313162))) (.spC (.spT (.spC (.spT (.lf 10262377 15523045) (.lf 12392304 18766343)) (.spT (.lf 10242372 15475015) (.lf 12368148 18711991))) (.lf 16664451 25215503)) (.spT (.spC (.spT (.lf 10222368 15437146) (.lf 12343991 18667800)) (.spT (.lf 10154297 15347153) (.lf 12319905 18619628))) (.lf 16615677 25134213)))) (.spC (.spC (.spT (.spC (.spT (.lf 10129592 15303244) (.lf 12289932 18567757)) (.spT (.lf 10114747 15266001) (.lf 12271920 18525730))) (.lf 16567155 25045306)) (.spT (.spC (.spT (.lf 10090105 15228140) (.lf 12242024 18479928)) (.spT (.lf 10065435 15188200) (.lf 12212092 18432037))) (.lf 16518713 24956496))) (.spC (.spT (.spC (.spT (.lf 9998185 15150580) (.lf 12188263 18388087)) (.spT (.lf 9978581 15109131) (.lf 12164365 18340290))) (.lf 16486482 24875916)) (.spT (.spC (.spT (.lf 9960692 15075170) (.lf 12142557 18300537)) (.spT (.lf 9941350 15034277) (.lf 12118980 18253381))) (.lf 16438228 24779410)))))) = true) :=
  ⟨c4_B6_sub_25, c4_B6_sub_26, c4_B6_sub_27⟩

-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P09_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:40:13.171281+00:00
-- url     : https://prove2.me/submissions/5226a54a-6651-4c75-b290-8bd6f72ce9ec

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

private theorem c4_B0a_sub_140_p0 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220393987131258260415341133824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12995516 12995516) (.lf 15465956 15465956)) (.spT (.lf 12983917 12983917) (.lf 15454610 15454610))) (.spC (.spT (.lf 17936396 17936396) (.lf 19093115 19242419)) (.spT (.lf 17925304 17925304) (.lf 19083792 19233096)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_140_p1 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220393987131258260415341133824, 0, true⟩ ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12972353 12972353) (.lf 15443303 15443303)) (.spT (.lf 12960826 12960826) (.lf 15432033 15432033))) (.spC (.spT (.lf 17914252 17914252) (.lf 19069950 19221617)) (.spT (.lf 17903241 17903241) (.lf 19060643 19212310)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_140_p2 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24107261 24107261) (.lf 29048394 29048394)) (.spT (.lf 24086437 24086437) (.lf 29028593 29028593))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_140_p3 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩ ⟨6277101735386680763835789423220471358383713596682522329088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12949335 12949335) (.lf 15420802 15420802)) (.spT (.lf 12937879 12937879) (.lf 15409608 15409608))) (.spC (.spT (.lf 17892269 17892269) (.lf 19055860 19207598)) (.spT (.lf 17881337 17881337) (.lf 19037251 19188989)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_140_p4 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220471358383713596682522329088, 0, true⟩ ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12926459 12926459) (.lf 15398451 15398451)) (.spT (.lf 12915074 12915074) (.lf 15387332 15387332))) (.spC (.spT (.lf 17870444 17870444) (.lf 19027855 19177175)) (.spT (.lf 17859591 17859591) (.lf 19018569 19167888)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_140_p5 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩ ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24065792 24065792) (.lf 29008988 29008988)) (.spT (.lf 24045326 24045326) (.lf 28989576 28989576))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_140_p6 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423220548729636168932949703524352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12903725 12903725) (.lf 15376251 15376251)) (.spT (.lf 12892411 12892411) (.lf 15365206 15365206))) (.spC (.spT (.lf 17848777 17848777) (.lf 19009391 19161186)) (.spT (.lf 17838002 17838002) (.lf 19000105 19151899)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_140_p7 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220548729636168932949703524352, 0, true⟩ ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12881131 12881131) (.lf 15354198 15354198)) (.spT (.lf 12869887 12869887) (.lf 15343227 15343227))) (.spC (.spT (.lf 17827265 17827265) (.lf 18990727 19140108)) (.spT (.lf 17816568 17816568) (.lf 18981459 19130840)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_140_p8 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24025036 24025036) (.lf 28970357 28970357)) (.spT (.lf 24004921 24004921) (.lf 28951328 28951328))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_140_p9 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩ ⟨6277101735386680763835789423220626100888624269216884719616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12858677 12858677) (.lf 15332293 15332293)) (.spT (.lf 12847502 12847502) (.lf 15321395 15321395))) (.spC (.spT (.lf 17805909 17805909) (.lf 18962922 19112364)) (.spT (.lf 17795288 17795288) (.lf 18953672 19103114)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_140_p10 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220626100888624269216884719616, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12836361 12836361) (.lf 15310534 15310534)) (.spT (.lf 12825255 12825255) (.lf 15299708 15299708))) (.spC (.spT (.lf 17784706 17784706) (.lf 18944331 19093750)) (.spT (.lf 17774161 17774161) (.lf 18935090 19084509)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_140_p11 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23984979 23984979) (.lf 28932488 28932488)) (.spT (.lf 23965210 23965210) (.lf 28913835 28913835))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_140 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12995516 12995516) (.lf 15465956 15465956)) (.spT (.lf 12983917 12983917) (.lf 15454610 15454610))) (.spC (.spT (.lf 17936396 17936396) (.lf 19093115 19242419)) (.spT (.lf 17925304 17925304) (.lf 19083792 19233096)))) (.spT (.spC (.spT (.lf 12972353 12972353) (.lf 15443303 15443303)) (.spT (.lf 12960826 12960826) (.lf 15432033 15432033))) (.spC (.spT (.lf 17914252 17914252) (.lf 19069950 19221617)) (.spT (.lf 17903241 17903241) (.lf 19060643 19212310))))) (.spC (.spT (.lf 24107261 24107261) (.lf 29048394 29048394)) (.spT (.lf 24086437 24086437) (.lf 29028593 29028593)))) (.spT (.spC (.spT (.spC (.spT (.lf 12949335 12949335) (.lf 15420802 15420802)) (.spT (.lf 12937879 12937879) (.lf 15409608 15409608))) (.spC (.spT (.lf 17892269 17892269) (.lf 19055860 19207598)) (.spT (.lf 17881337 17881337) (.lf 19037251 19188989)))) (.spT (.spC (.spT (.lf 12926459 12926459) (.lf 15398451 15398451)) (.spT (.lf 12915074 12915074) (.lf 15387332 15387332))) (.spC (.spT (.lf 17870444 17870444) (.lf 19027855 19177175)) (.spT (.lf 17859591 17859591) (.lf 19018569 19167888))))) (.spC (.spT (.lf 24065792 24065792) (.lf 29008988 29008988)) (.spT (.lf 24045326 24045326) (.lf 28989576 28989576))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12903725 12903725) (.lf 15376251 15376251)) (.spT (.lf 12892411 12892411) (.lf 15365206 15365206))) (.spC (.spT (.lf 17848777 17848777) (.lf 19009391 19161186)) (.spT (.lf 17838002 17838002) (.lf 19000105 19151899)))) (.spT (.spC (.spT (.lf 12881131 12881131) (.lf 15354198 15354198)) (.spT (.lf 12869887 12869887) (.lf 15343227 15343227))) (.spC (.spT (.lf 17827265 17827265) (.lf 18990727 19140108)) (.spT (.lf 17816568 17816568) (.lf 18981459 19130840))))) (.spC (.spT (.lf 24025036 24025036) (.lf 28970357 28970357)) (.spT (.lf 24004921 24004921) (.lf 28951328 28951328)))) (.spT (.spC (.spT (.spC (.spT (.lf 12858677 12858677) (.lf 15332293 15332293)) (.spT (.lf 12847502 12847502) (.lf 15321395 15321395))) (.spC (.spT (.lf 17805909 17805909) (.lf 18962922 19112364)) (.spT (.lf 17795288 17795288) (.lf 18953672 19103114)))) (.spT (.spC (.spT (.lf 12836361 12836361) (.lf 15310534 15310534)) (.spT (.lf 12825255 12825255) (.lf 15299708 15299708))) (.spC (.spT (.lf 17784706 17784706) (.lf 18944331 19093750)) (.spT (.lf 17774161 17774161) (.lf 18935090 19084509))))) (.spC (.spT (.lf 23984979 23984979) (.lf 28932488 28932488)) (.spT (.lf 23965210 23965210) (.lf 28913835 28913835)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220393987131258260415341133824, 0, true⟩) (by decide +kernel) c4_B0a_sub_140_p0 c4_B0a_sub_140_p1) c4_B0a_sub_140_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220471358383713596682522329088, 0, true⟩) (by decide +kernel) c4_B0a_sub_140_p3 c4_B0a_sub_140_p4) c4_B0a_sub_140_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220548729636168932949703524352, 0, true⟩) (by decide +kernel) c4_B0a_sub_140_p6 c4_B0a_sub_140_p7) c4_B0a_sub_140_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220626100888624269216884719616, 0, true⟩) (by decide +kernel) c4_B0a_sub_140_p9 c4_B0a_sub_140_p10) c4_B0a_sub_140_p11)))

private theorem c4_B0a_sub_141_p0 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220703472141079605484065914880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12814182 12814182) (.lf 15288919 15288919)) (.spT (.lf 12803144 12803144) (.lf 15278165 15278165))) (.spC (.spT (.lf 17763655 17763655) (.lf 18926053 19075554)) (.spT (.lf 17753186 17753186) (.lf 18916820 19066322)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_141_p1 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220703472141079605484065914880, 0, true⟩ ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12792139 12792139) (.lf 15267447 15267447)) (.spT (.lf 12781169 12781169) (.lf 15256765 15256765))) (.spC (.spT (.lf 17742755 17742755) (.lf 18902607 19052048)) (.spT (.lf 17732361 17732361) (.lf 18893377 19042819)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_141_p2 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23945612 23945612) (.lf 28895368 28895368)) (.spT (.lf 23926183 23926183) (.lf 28877086 28877086))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_141_p3 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩ ⟨6277101735386680763835789423220780843393534941751247110144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12770231 12770231) (.lf 15246118 15246118)) (.spT (.lf 12759327 12759327) (.lf 15235506 15235506))) (.spC (.spT (.lf 17722005 17722005) (.lf 18881078 19030771)) (.spT (.lf 17711685 17711685) (.lf 18871859 19021552)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_141_p4 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220780843393534941751247110144, 0, true⟩ ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12748457 12748457) (.lf 15224930 15224930)) (.spT (.lf 12737619 12737619) (.lf 15214388 15214388))) (.spC (.spT (.lf 17701403 17701403) (.lf 18862631 19013493)) (.spT (.lf 17691157 17691157) (.lf 18853421 19004283)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_141_p5 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩ ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23906922 23906922) (.lf 28858987 28858987)) (.spT (.lf 23887827 23887827) (.lf 28841069 28841069))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_141_p6 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423220858214645990278018428305408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12726814 12726814) (.lf 15203881 15203881)) (.spT (.lf 12716043 12716043) (.lf 15193409 15193409))) (.spC (.spT (.lf 17680948 17680948) (.lf 18844237 18993979)) (.spT (.lf 17670775 17670775) (.lf 18835040 18984782)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_141_p7 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220858214645990278018428305408, 0, true⟩ ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12705304 12705304) (.lf 15182971 15182971)) (.spT (.lf 12694597 12694597) (.lf 15172568 15172568))) (.spC (.spT (.lf 17660639 17660639) (.lf 18825817 18967534)) (.spT (.lf 17650539 17650539) (.lf 18816629 18958346)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_141_p8 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23868898 23868898) (.lf 28823331 28823331)) (.spT (.lf 23850133 23850133) (.lf 28805771 28805771))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_141_p9 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩ ⟨6277101735386680763835789423220935585898445614285609500672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12683923 12683923) (.lf 15162199 15162199)) (.spT (.lf 12673282 12673282) (.lf 15151864 15151864))) (.spC (.spT (.lf 17640475 17640475) (.lf 18807450 18948046)) (.spT (.lf 17630447 17630447) (.lf 18798276 18938872)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_141_p10 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220935585898445614285609500672, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12662672 12662672) (.lf 15141564 15141564)) (.spT (.lf 12652095 12652095) (.lf 15131297 15131297))) (.spC (.spT (.lf 17620455 17620455) (.lf 18784215 18929612)) (.spT (.lf 17610499 17610499) (.lf 18775038 18920436)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_141_p11 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23831530 23831530) (.lf 28788389 28788389)) (.spT (.lf 23813089 23813089) (.lf 28771182 28771182))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_141 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12814182 12814182) (.lf 15288919 15288919)) (.spT (.lf 12803144 12803144) (.lf 15278165 15278165))) (.spC (.spT (.lf 17763655 17763655) (.lf 18926053 19075554)) (.spT (.lf 17753186 17753186) (.lf 18916820 19066322)))) (.spT (.spC (.spT (.lf 12792139 12792139) (.lf 15267447 15267447)) (.spT (.lf 12781169 12781169) (.lf 15256765 15256765))) (.spC (.spT (.lf 17742755 17742755) (.lf 18902607 19052048)) (.spT (.lf 17732361 17732361) (.lf 18893377 19042819))))) (.spC (.spT (.lf 23945612 23945612) (.lf 28895368 28895368)) (.spT (.lf 23926183 23926183) (.lf 28877086 28877086)))) (.spT (.spC (.spT (.spC (.spT (.lf 12770231 12770231) (.lf 15246118 15246118)) (.spT (.lf 12759327 12759327) (.lf 15235506 15235506))) (.spC (.spT (.lf 17722005 17722005) (.lf 18881078 19030771)) (.spT (.lf 17711685 17711685) (.lf 18871859 19021552)))) (.spT (.spC (.spT (.lf 12748457 12748457) (.lf 15224930 15224930)) (.spT (.lf 12737619 12737619) (.lf 15214388 15214388))) (.spC (.spT (.lf 17701403 17701403) (.lf 18862631 19013493)) (.spT (.lf 17691157 17691157) (.lf 18853421 19004283))))) (.spC (.spT (.lf 23906922 23906922) (.lf 28858987 28858987)) (.spT (.lf 23887827 23887827) (.lf 28841069 28841069))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12726814 12726814) (.lf 15203881 15203881)) (.spT (.lf 12716043 12716043) (.lf 15193409 15193409))) (.spC (.spT (.lf 17680948 17680948) (.lf 18844237 18993979)) (.spT (.lf 17670775 17670775) (.lf 18835040 18984782)))) (.spT (.spC (.spT (.lf 12705304 12705304) (.lf 15182971 15182971)) (.spT (.lf 12694597 12694597) (.lf 15172568 15172568))) (.spC (.spT (.lf 17660639 17660639) (.lf 18825817 18967534)) (.spT (.lf 17650539 17650539) (.lf 18816629 18958346))))) (.spC (.spT (.lf 23868898 23868898) (.lf 28823331 28823331)) (.spT (.lf 23850133 23850133) (.lf 28805771 28805771)))) (.spT (.spC (.spT (.spC (.spT (.lf 12683923 12683923) (.lf 15162199 15162199)) (.spT (.lf 12673282 12673282) (.lf 15151864 15151864))) (.spC (.spT (.lf 17640475 17640475) (.lf 18807450 18948046)) (.spT (.lf 17630447 17630447) (.lf 18798276 18938872)))) (.spT (.spC (.spT (.lf 12662672 12662672) (.lf 15141564 15141564)) (.spT (.lf 12652095 12652095) (.lf 15131297 15131297))) (.spC (.spT (.lf 17620455 17620455) (.lf 18784215 18929612)) (.spT (.lf 17610499 17610499) (.lf 18775038 18920436))))) (.spC (.spT (.lf 23831530 23831530) (.lf 28788389 28788389)) (.spT (.lf 23813089 23813089) (.lf 28771182 28771182)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220703472141079605484065914880, 0, true⟩) (by decide +kernel) c4_B0a_sub_141_p0 c4_B0a_sub_141_p1) c4_B0a_sub_141_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220780843393534941751247110144, 0, true⟩) (by decide +kernel) c4_B0a_sub_141_p3 c4_B0a_sub_141_p4) c4_B0a_sub_141_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220858214645990278018428305408, 0, true⟩) (by decide +kernel) c4_B0a_sub_141_p6 c4_B0a_sub_141_p7) c4_B0a_sub_141_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220935585898445614285609500672, 0, true⟩) (by decide +kernel) c4_B0a_sub_141_p9 c4_B0a_sub_141_p10) c4_B0a_sub_141_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12995516 12995516) (.lf 15465956 15465956)) (.spT (.lf 12983917 12983917) (.lf 15454610 15454610))) (.spC (.spT (.lf 17936396 17936396) (.lf 19093115 19242419)) (.spT (.lf 17925304 17925304) (.lf 19083792 19233096)))) (.spT (.spC (.spT (.lf 12972353 12972353) (.lf 15443303 15443303)) (.spT (.lf 12960826 12960826) (.lf 15432033 15432033))) (.spC (.spT (.lf 17914252 17914252) (.lf 19069950 19221617)) (.spT (.lf 17903241 17903241) (.lf 19060643 19212310))))) (.spC (.spT (.lf 24107261 24107261) (.lf 29048394 29048394)) (.spT (.lf 24086437 24086437) (.lf 29028593 29028593)))) (.spT (.spC (.spT (.spC (.spT (.lf 12949335 12949335) (.lf 15420802 15420802)) (.spT (.lf 12937879 12937879) (.lf 15409608 15409608))) (.spC (.spT (.lf 17892269 17892269) (.lf 19055860 19207598)) (.spT (.lf 17881337 17881337) (.lf 19037251 19188989)))) (.spT (.spC (.spT (.lf 12926459 12926459) (.lf 15398451 15398451)) (.spT (.lf 12915074 12915074) (.lf 15387332 15387332))) (.spC (.spT (.lf 17870444 17870444) (.lf 19027855 19177175)) (.spT (.lf 17859591 17859591) (.lf 19018569 19167888))))) (.spC (.spT (.lf 24065792 24065792) (.lf 29008988 29008988)) (.spT (.lf 24045326 24045326) (.lf 28989576 28989576))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12903725 12903725) (.lf 15376251 15376251)) (.spT (.lf 12892411 12892411) (.lf 15365206 15365206))) (.spC (.spT (.lf 17848777 17848777) (.lf 19009391 19161186)) (.spT (.lf 17838002 17838002) (.lf 19000105 19151899)))) (.spT (.spC (.spT (.lf 12881131 12881131) (.lf 15354198 15354198)) (.spT (.lf 12869887 12869887) (.lf 15343227 15343227))) (.spC (.spT (.lf 17827265 17827265) (.lf 18990727 19140108)) (.spT (.lf 17816568 17816568) (.lf 18981459 19130840))))) (.spC (.spT (.lf 24025036 24025036) (.lf 28970357 28970357)) (.spT (.lf 24004921 24004921) (.lf 28951328 28951328)))) (.spT (.spC (.spT (.spC (.spT (.lf 12858677 12858677) (.lf 15332293 15332293)) (.spT (.lf 12847502 12847502) (.lf 15321395 15321395))) (.spC (.spT (.lf 17805909 17805909) (.lf 18962922 19112364)) (.spT (.lf 17795288 17795288) (.lf 18953672 19103114)))) (.spT (.spC (.spT (.lf 12836361 12836361) (.lf 15310534 15310534)) (.spT (.lf 12825255 12825255) (.lf 15299708 15299708))) (.spC (.spT (.lf 17784706 17784706) (.lf 18944331 19093750)) (.spT (.lf 17774161 17774161) (.lf 18935090 19084509))))) (.spC (.spT (.lf 23984979 23984979) (.lf 28932488 28932488)) (.spT (.lf 23965210 23965210) (.lf 28913835 28913835)))))) = true) ∧
    (evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12814182 12814182) (.lf 15288919 15288919)) (.spT (.lf 12803144 12803144) (.lf 15278165 15278165))) (.spC (.spT (.lf 17763655 17763655) (.lf 18926053 19075554)) (.spT (.lf 17753186 17753186) (.lf 18916820 19066322)))) (.spT (.spC (.spT (.lf 12792139 12792139) (.lf 15267447 15267447)) (.spT (.lf 12781169 12781169) (.lf 15256765 15256765))) (.spC (.spT (.lf 17742755 17742755) (.lf 18902607 19052048)) (.spT (.lf 17732361 17732361) (.lf 18893377 19042819))))) (.spC (.spT (.lf 23945612 23945612) (.lf 28895368 28895368)) (.spT (.lf 23926183 23926183) (.lf 28877086 28877086)))) (.spT (.spC (.spT (.spC (.spT (.lf 12770231 12770231) (.lf 15246118 15246118)) (.spT (.lf 12759327 12759327) (.lf 15235506 15235506))) (.spC (.spT (.lf 17722005 17722005) (.lf 18881078 19030771)) (.spT (.lf 17711685 17711685) (.lf 18871859 19021552)))) (.spT (.spC (.spT (.lf 12748457 12748457) (.lf 15224930 15224930)) (.spT (.lf 12737619 12737619) (.lf 15214388 15214388))) (.spC (.spT (.lf 17701403 17701403) (.lf 18862631 19013493)) (.spT (.lf 17691157 17691157) (.lf 18853421 19004283))))) (.spC (.spT (.lf 23906922 23906922) (.lf 28858987 28858987)) (.spT (.lf 23887827 23887827) (.lf 28841069 28841069))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12726814 12726814) (.lf 15203881 15203881)) (.spT (.lf 12716043 12716043) (.lf 15193409 15193409))) (.spC (.spT (.lf 17680948 17680948) (.lf 18844237 18993979)) (.spT (.lf 17670775 17670775) (.lf 18835040 18984782)))) (.spT (.spC (.spT (.lf 12705304 12705304) (.lf 15182971 15182971)) (.spT (.lf 12694597 12694597) (.lf 15172568 15172568))) (.spC (.spT (.lf 17660639 17660639) (.lf 18825817 18967534)) (.spT (.lf 17650539 17650539) (.lf 18816629 18958346))))) (.spC (.spT (.lf 23868898 23868898) (.lf 28823331 28823331)) (.spT (.lf 23850133 23850133) (.lf 28805771 28805771)))) (.spT (.spC (.spT (.spC (.spT (.lf 12683923 12683923) (.lf 15162199 15162199)) (.spT (.lf 12673282 12673282) (.lf 15151864 15151864))) (.spC (.spT (.lf 17640475 17640475) (.lf 18807450 18948046)) (.spT (.lf 17630447 17630447) (.lf 18798276 18938872)))) (.spT (.spC (.spT (.lf 12662672 12662672) (.lf 15141564 15141564)) (.spT (.lf 12652095 12652095) (.lf 15131297 15131297))) (.spC (.spT (.lf 17620455 17620455) (.lf 18784215 18929612)) (.spT (.lf 17610499 17610499) (.lf 18775038 18920436))))) (.spC (.spT (.lf 23831530 23831530) (.lf 28788389 28788389)) (.spT (.lf 23813089 23813089) (.lf 28771182 28771182)))))) = true) :=
  ⟨c4_B0a_sub_140, c4_B0a_sub_141⟩

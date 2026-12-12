-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0b_P05_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:20:08.112338+00:00
-- url     : https://prove2.me/submissions/39c5b680-5890-4f12-8b71-8728b501c130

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

private theorem c4_B0b_sub_91_p0 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212637519072610799630426308608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15362437 15362437) (.lf 16627832 16862769)) (.spT (.lf 15340255 15340255) (.lf 16611657 16846594))) (.lf 22269171 22269171)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_91_p1 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423212637519072610799630426308608, 0, true⟩ ⟨6277101735386680763835789423212656861885724633697221607424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15318156 15318156) (.lf 16584815 16821131)) (.spT (.lf 15296140 15296140) (.lf 16560556 16796873))) (.lf 22217361 22217361)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_91_p2 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212656861885724633697221607424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27803440 27803440) (.lf 30334413 30802378)) (.spT (.lf 27745540 27745540) (.lf 30275138 30743102))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_91_p3 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423212656861885724633697221607424, 0, true⟩ ⟨6277101735386680763835789423212695547511952301830812205056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spC (.spT (.lf 15274206 15274206) (.lf 16541587 16774578)) (.spT (.lf 15252354 15252354) (.lf 16517379 16750371))) (.spT (.lf 15219727 15219727) (.lf 16485162 16718154))) (.lf 22140401 22140401)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_91_p4 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423212656861885724633697221607424, 0, true⟩ ⟨6277101735386680763835789423212695547511952301830812205056, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.lf 27659555 27659555) (.lf 30201332 30680920)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_91_p5 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423212695547511952301830812205056, 0, true⟩ ⟨6277101735386680763835789423212734233138179969964402802688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15176507 15176507) (.lf 16442265 16676020)) (.spT (.lf 15133605 15133605) (.lf 16394281 16628036))) (.lf 22039171 22039171)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_91_p6 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423212734233138179969964402802688, 0, true⟩ ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15091019 15091019) (.lf 16346298 16578924)) (.spT (.lf 15048743 15048743) (.lf 16306507 16539133))) (.lf 21939491 21939491)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_91_p7 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423212695547511952301830812205056, 0, true⟩ ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27546494 27546494) (.lf 30069126 30524077)) (.spT (.lf 27435210 27435210) (.lf 29951841 30406791))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_91_p8 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423212811604390635306231583997952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15006776 15006776) (.lf 16266539 16501625)) (.spT (.lf 14965114 14965114) (.lf 16219023 16454108))) (.lf 21841327 21841327)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_91_p9 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423212811604390635306231583997952, 0, true⟩ ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14923753 14923753) (.lf 16171506 16406823)) (.spT (.lf 14882690 14882690) (.lf 16139983 16375299))) (.lf 21744645 21744645)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_91_p10 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27325662 27325662) (.lf 29849350 30303647)) (.spT (.lf 27217813 27217813) (.lf 29733092 30187388))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_91_p11 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩ ⟨6277101735386680763835789423212888975643090642498765193216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14841921 14841921) (.lf 16092816 16327615)) (.spT (.lf 14801445 14801445) (.lf 16053585 16280537))) (.lf 21649413 21649413)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_91_p12 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423212888975643090642498765193216, 0, true⟩ ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14761257 14761257) (.lf 16014227 16240051)) (.spT (.lf 14721354 14721354) (.lf 15967401 16201030))) (.lf 21555601 21555601)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_91_p13 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩ ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27111626 27111626) (.lf 29617059 30070616)) (.spT (.lf 27007065 27007065) (.lf 32458530 32458530))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_91 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15362437 15362437) (.lf 16627832 16862769)) (.spT (.lf 15340255 15340255) (.lf 16611657 16846594))) (.lf 22269171 22269171)) (.spT (.spC (.spT (.lf 15318156 15318156) (.lf 16584815 16821131)) (.spT (.lf 15296140 15296140) (.lf 16560556 16796873))) (.lf 22217361 22217361))) (.spC (.spT (.lf 27803440 27803440) (.lf 30334413 30802378)) (.spT (.lf 27745540 27745540) (.lf 30275138 30743102)))) (.spT (.spT (.spC (.spC (.spT (.lf 15274206 15274206) (.lf 16541587 16774578)) (.spT (.lf 15252354 15252354) (.lf 16517379 16750371))) (.spT (.lf 15219727 15219727) (.lf 16485162 16718154))) (.lf 22140401 22140401)) (.spT (.lf 27659555 27659555) (.lf 30201332 30680920)))) (.spT (.spC (.spT (.spC (.spT (.lf 15176507 15176507) (.lf 16442265 16676020)) (.spT (.lf 15133605 15133605) (.lf 16394281 16628036))) (.lf 22039171 22039171)) (.spT (.spC (.spT (.lf 15091019 15091019) (.lf 16346298 16578924)) (.spT (.lf 15048743 15048743) (.lf 16306507 16539133))) (.lf 21939491 21939491))) (.spC (.spT (.lf 27546494 27546494) (.lf 30069126 30524077)) (.spT (.lf 27435210 27435210) (.lf 29951841 30406791))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15006776 15006776) (.lf 16266539 16501625)) (.spT (.lf 14965114 14965114) (.lf 16219023 16454108))) (.lf 21841327 21841327)) (.spT (.spC (.spT (.lf 14923753 14923753) (.lf 16171506 16406823)) (.spT (.lf 14882690 14882690) (.lf 16139983 16375299))) (.lf 21744645 21744645))) (.spC (.spT (.lf 27325662 27325662) (.lf 29849350 30303647)) (.spT (.lf 27217813 27217813) (.lf 29733092 30187388)))) (.spT (.spC (.spT (.spC (.spT (.lf 14841921 14841921) (.lf 16092816 16327615)) (.spT (.lf 14801445 14801445) (.lf 16053585 16280537))) (.lf 21649413 21649413)) (.spT (.spC (.spT (.lf 14761257 14761257) (.lf 16014227 16240051)) (.spT (.lf 14721354 14721354) (.lf 15967401 16201030))) (.lf 21555601 21555601))) (.spC (.spT (.lf 27111626 27111626) (.lf 29617059 30070616)) (.spT (.lf 27007065 27007065) (.lf 32458530 32458530)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212695547511952301830812205056, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212656861885724633697221607424, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212637519072610799630426308608, 0, true⟩) (by decide +kernel) c4_B0b_sub_91_p0 c4_B0b_sub_91_p1) c4_B0b_sub_91_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B0b_sub_91_p3 c4_B0b_sub_91_p4)) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212734233138179969964402802688, 0, true⟩) (by decide +kernel) c4_B0b_sub_91_p5 c4_B0b_sub_91_p6) c4_B0b_sub_91_p7)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212811604390635306231583997952, 0, true⟩) (by decide +kernel) c4_B0b_sub_91_p8 c4_B0b_sub_91_p9) c4_B0b_sub_91_p10) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212888975643090642498765193216, 0, true⟩) (by decide +kernel) c4_B0b_sub_91_p11 c4_B0b_sub_91_p12) c4_B0b_sub_91_p13)))

private theorem c4_B0b_sub_92_p0 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423212966346895545978765946388480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14681734 14681734) (.lf 15926092 16152714)) (.spT (.lf 14642394 14642394) (.lf 15887248 16113869))) (.lf 21463177 21463177)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_92_p1 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423212966346895545978765946388480, 0, true⟩ ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14603329 14603329) (.lf 15848642 16074202)) (.spT (.lf 14564539 14564539) (.lf 15809968 16035528))) (.lf 21372113 21372113)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_92_p2 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26904095 26904095) (.lf 32345014 32345014)) (.spT (.lf 26802683 26802683) (.lf 32233253 32233253))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_92_p3 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩ ⟨6277101735386680763835789423213043718148001315033127583744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14526018 14526018) (.lf 15766105 15996469)) (.spT (.lf 14487766 14487766) (.lf 15727689 15958052))) (.lf 21282379 21282379)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_92_p4 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213043718148001315033127583744, 0, true⟩ ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14449779 14449779) (.lf 15689374 15919895)) (.spT (.lf 14412054 14412054) (.lf 15651125 15881646))) (.lf 21193948 21193948)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_92_p5 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩ ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26702795 26702795) (.lf 32123211 32123211)) (.spT (.lf 26604399 26604399) (.lf 32014851 32014851))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_92_p6 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423213121089400456651300308779008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14374588 14374588) (.lf 15613067 15836872)) (.spT (.lf 14337380 14337380) (.lf 15575005 15798809))) (.lf 21106793 21106793)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_92_p7 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213121089400456651300308779008, 0, true⟩ ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14300425 14300425) (.lf 15536976 15760971)) (.spT (.lf 14263722 14263722) (.lf 15499081 15723076))) (.lf 21020887 21020887)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_92_p8 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26507465 26507465) (.lf 31908138 31908138)) (.spT (.lf 26411962 26411962) (.lf 31803038 31803038))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_92_p9 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩ ⟨6277101735386680763835789423213198460652911987567489974272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14227269 14227269) (.lf 15463643 15688540)) (.spT (.lf 14191061 14191061) (.lf 15425982 15650879))) (.lf 20936205 20936205)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_92_p10 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213198460652911987567489974272, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14155098 14155098) (.lf 15388255 15613340)) (.spT (.lf 14119376 14119376) (.lf 15350759 15575844))) (.spC (.lf 20712513 21015548) (.lf 20712513 21015548))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_92_p11 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26317861 26317861) (.lf 31699518 31699518)) (.spT (.lf 26225134 26225134) (.lf 31597546 31597546))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_92 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14681734 14681734) (.lf 15926092 16152714)) (.spT (.lf 14642394 14642394) (.lf 15887248 16113869))) (.lf 21463177 21463177)) (.spT (.spC (.spT (.lf 14603329 14603329) (.lf 15848642 16074202)) (.spT (.lf 14564539 14564539) (.lf 15809968 16035528))) (.lf 21372113 21372113))) (.spC (.spT (.lf 26904095 26904095) (.lf 32345014 32345014)) (.spT (.lf 26802683 26802683) (.lf 32233253 32233253)))) (.spT (.spC (.spT (.spC (.spT (.lf 14526018 14526018) (.lf 15766105 15996469)) (.spT (.lf 14487766 14487766) (.lf 15727689 15958052))) (.lf 21282379 21282379)) (.spT (.spC (.spT (.lf 14449779 14449779) (.lf 15689374 15919895)) (.spT (.lf 14412054 14412054) (.lf 15651125 15881646))) (.lf 21193948 21193948))) (.spC (.spT (.lf 26702795 26702795) (.lf 32123211 32123211)) (.spT (.lf 26604399 26604399) (.lf 32014851 32014851))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14374588 14374588) (.lf 15613067 15836872)) (.spT (.lf 14337380 14337380) (.lf 15575005 15798809))) (.lf 21106793 21106793)) (.spT (.spC (.spT (.lf 14300425 14300425) (.lf 15536976 15760971)) (.spT (.lf 14263722 14263722) (.lf 15499081 15723076))) (.lf 21020887 21020887))) (.spC (.spT (.lf 26507465 26507465) (.lf 31908138 31908138)) (.spT (.lf 26411962 26411962) (.lf 31803038 31803038)))) (.spT (.spC (.spT (.spC (.spT (.lf 14227269 14227269) (.lf 15463643 15688540)) (.spT (.lf 14191061 14191061) (.lf 15425982 15650879))) (.lf 20936205 20936205)) (.spT (.spC (.spT (.lf 14155098 14155098) (.lf 15388255 15613340)) (.spT (.lf 14119376 14119376) (.lf 15350759 15575844))) (.spC (.lf 20712513 21015548) (.lf 20712513 21015548)))) (.spC (.spT (.lf 26317861 26317861) (.lf 31699518 31699518)) (.spT (.lf 26225134 26225134) (.lf 31597546 31597546)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212966346895545978765946388480, 0, true⟩) (by decide +kernel) c4_B0b_sub_92_p0 c4_B0b_sub_92_p1) c4_B0b_sub_92_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213043718148001315033127583744, 0, true⟩) (by decide +kernel) c4_B0b_sub_92_p3 c4_B0b_sub_92_p4) c4_B0b_sub_92_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213121089400456651300308779008, 0, true⟩) (by decide +kernel) c4_B0b_sub_92_p6 c4_B0b_sub_92_p7) c4_B0b_sub_92_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213198460652911987567489974272, 0, true⟩) (by decide +kernel) c4_B0b_sub_92_p9 c4_B0b_sub_92_p10) c4_B0b_sub_92_p11)))

private theorem c4_B0b_sub_93_p0 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213275831905367323834671169536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14083894 14083894) (.lf 15315472 15538401)) (.spT (.lf 14048648 14048648) (.lf 15278154 15501082))) (.spC (.lf 20614548 20950117) (.lf 20614548 20950117))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_93_p1 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213275831905367323834671169536, 0, true⟩ ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14013636 14013636) (.lf 15240719 15463814)) (.spT (.lf 13978856 13978856) (.lf 15203546 15426641))) (.spC (.lf 20533944 20869238) (.lf 20533944 20869238))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_93_p2 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26133752 26133752) (.lf 31497090 31497090)) (.spT (.lf 26043689 26043689) (.lf 31398120 31398120))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_93_p3 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩ ⟨6277101735386680763835789423213353203157822660101852364800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13944306 13944306) (.lf 15171294 15390857)) (.spT (.lf 13909984 13909984) (.lf 15134291 15353854))) (.spC (.lf 20440408 20779059) (.lf 20440408 20779059))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_93_p4 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213353203157822660101852364800, 0, true⟩ ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13875887 13875887) (.lf 15099608 15318087)) (.spT (.lf 13842012 13842012) (.lf 15062834 15281313))) (.spC (.lf 20360796 20690511) (.lf 20360796 20690511))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_93_p5 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩ ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25954917 25954917) (.lf 31300607 31300607)) (.spT (.lf 25867413 25867413) (.lf 31204520 31204520))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_93_p6 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423213430574410277996369033560064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13808359 13808359) (.lf 15026074 15244117)) (.spT (.lf 13774924 13774924) (.lf 14996784 15214826))) (.spC (.lf 20271515 20607629) (.lf 20271515 20607629))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_93_p7 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213430574410277996369033560064, 0, true⟩ ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13741705 13741705) (.lf 14965347 15185761)) (.spT (.lf 13708701 13708701) (.lf 14928793 15156517))) (.spC (.lf 20192483 20528329) (.lf 20192483 20528329))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_93_p8 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25781150 25781150) (.lf 31109833 31109833)) (.spT (.lf 25696105 25696105) (.lf 31016518 31016518))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_93_p9 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩ ⟨6277101735386680763835789423213507945662733332636214755328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13675909 13675909) (.lf 14889336 15105013)) (.spT (.lf 13643328 13643328) (.lf 14860340 15076017))) (.spC (.lf 20113722 20441306) (.lf 20113722 20441306))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_93_p10 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213507945662733332636214755328, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13610954 13610954) (.lf 14823968 15039836)) (.spT (.lf 13578787 13578787) (.lf 14795099 15010967))) (.spC (.lf 20093531 20420815) (.lf 20206730 20206730))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_93_p11 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25612254 25612254) (.lf 30924548 30924548)) (.spT (.lf 25529574 25529574) (.lf 30833898 30833898))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_93 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14083894 14083894) (.lf 15315472 15538401)) (.spT (.lf 14048648 14048648) (.lf 15278154 15501082))) (.spC (.lf 20614548 20950117) (.lf 20614548 20950117))) (.spT (.spC (.spT (.lf 14013636 14013636) (.lf 15240719 15463814)) (.spT (.lf 13978856 13978856) (.lf 15203546 15426641))) (.spC (.lf 20533944 20869238) (.lf 20533944 20869238)))) (.spC (.spT (.lf 26133752 26133752) (.lf 31497090 31497090)) (.spT (.lf 26043689 26043689) (.lf 31398120 31398120)))) (.spT (.spC (.spT (.spC (.spT (.lf 13944306 13944306) (.lf 15171294 15390857)) (.spT (.lf 13909984 13909984) (.lf 15134291 15353854))) (.spC (.lf 20440408 20779059) (.lf 20440408 20779059))) (.spT (.spC (.spT (.lf 13875887 13875887) (.lf 15099608 15318087)) (.spT (.lf 13842012 13842012) (.lf 15062834 15281313))) (.spC (.lf 20360796 20690511) (.lf 20360796 20690511)))) (.spC (.spT (.lf 25954917 25954917) (.lf 31300607 31300607)) (.spT (.lf 25867413 25867413) (.lf 31204520 31204520))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13808359 13808359) (.lf 15026074 15244117)) (.spT (.lf 13774924 13774924) (.lf 14996784 15214826))) (.spC (.lf 20271515 20607629) (.lf 20271515 20607629))) (.spT (.spC (.spT (.lf 13741705 13741705) (.lf 14965347 15185761)) (.spT (.lf 13708701 13708701) (.lf 14928793 15156517))) (.spC (.lf 20192483 20528329) (.lf 20192483 20528329)))) (.spC (.spT (.lf 25781150 25781150) (.lf 31109833 31109833)) (.spT (.lf 25696105 25696105) (.lf 31016518 31016518)))) (.spT (.spC (.spT (.spC (.spT (.lf 13675909 13675909) (.lf 14889336 15105013)) (.spT (.lf 13643328 13643328) (.lf 14860340 15076017))) (.spC (.lf 20113722 20441306) (.lf 20113722 20441306))) (.spT (.spC (.spT (.lf 13610954 13610954) (.lf 14823968 15039836)) (.spT (.lf 13578787 13578787) (.lf 14795099 15010967))) (.spC (.lf 20093531 20420815) (.lf 20206730 20206730)))) (.spC (.spT (.lf 25612254 25612254) (.lf 30924548 30924548)) (.spT (.lf 25529574 25529574) (.lf 30833898 30833898)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213275831905367323834671169536, 0, true⟩) (by decide +kernel) c4_B0b_sub_93_p0 c4_B0b_sub_93_p1) c4_B0b_sub_93_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213353203157822660101852364800, 0, true⟩) (by decide +kernel) c4_B0b_sub_93_p3 c4_B0b_sub_93_p4) c4_B0b_sub_93_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213430574410277996369033560064, 0, true⟩) (by decide +kernel) c4_B0b_sub_93_p6 c4_B0b_sub_93_p7) c4_B0b_sub_93_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213507945662733332636214755328, 0, true⟩) (by decide +kernel) c4_B0b_sub_93_p9 c4_B0b_sub_93_p10) c4_B0b_sub_93_p11)))

private theorem c4_B0b_sub_94_p0 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213585316915188668903395950592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13546825 13546825) (.lf 14766706 14983646)) (.spT (.lf 13515064 13515064) (.lf 14723570 14940510))) (.spC (.lf 20015913 20343839) (.lf 20133271 20133271))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_94_p1 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213585316915188668903395950592, 0, true⟩ ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13483505 13483505) (.lf 14694673 14913794)) (.spT (.lf 13452143 13452143) (.lf 14666028 14885150))) (.spC (.lf 19937688 20265349) (.lf 20060791 20060791))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_94_p2 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25448042 25448042) (.lf 30744541 30744541)) (.spT (.lf 25367637 25367637) (.lf 30656454 30656454))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_94_p3 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩ ⟨6277101735386680763835789423213662688167644005170577145856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13420979 13420979) (.lf 14627320 14847148)) (.spT (.lf 13390009 13390009) (.lf 14598779 14818607))) (.spC (.lf 19865667 20159971) (.lf 19989272 19989272))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_94_p4 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213662688167644005170577145856, 0, true⟩ ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13359232 13359232) (.lf 14570377 14790364)) (.spT (.lf 13328646 13328646) (.lf 14534840 14754826))) (.spC (.lf 19788331 20082504) (.lf 19769006 20072842))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_94_p5 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩ ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25288337 25288337) (.lf 30569612 30569612)) (.spT (.lf 25210122 25210122) (.lf 30483992 30483992))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_94_p6 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423213740059420099341437758341120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13298250 13298250) (.lf 14506380 14720118)) (.spT (.lf 13268042 13268042) (.lf 14470981 14684719))) (.spC (.lf 19711030 20005744) (.spT (.lf 18532844 18532844) (.lf 19701405 20005744)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_94_p7 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213740059420099341437758341120, 0, true⟩ ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13238019 13238019) (.lf 15868636 15868636)) (.spT (.lf 13208181 13208181) (.lf 14416558 14630513))) (.spC (.lf 19634221 19928805) (.spT (.lf 18465878 18465878) (.lf 19624634 19928805)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_94_p8 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25132972 25132972) (.lf 30399571 30399571)) (.spT (.lf 25056865 25056865) (.lf 30316327 30316327))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_94_p9 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩ ⟨6277101735386680763835789423213817430672554677704939536384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13178525 13178525) (.lf 15805622 15805622)) (.spT (.lf 13149050 13149050) (.lf 15774411 15774411))) (.spC (.spT (.lf 18432718 18432718) (.lf 19590865 19895436)) (.spT (.lf 18399771 18399771) (.lf 19562167 19866738)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_94_p10 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213817430672554677704939536384, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13119755 13119755) (.lf 15743395 15743395)) (.spT (.lf 13090636 13090636) (.lf 15712572 15712572))) (.spC (.spT (.lf 18367035 18367035) (.lf 19523941 19828346)) (.spT (.lf 18334508 18334508) (.lf 19495356 19799760)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_94_p11 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24981785 24981785) (.lf 30234238 30234238)) (.spT (.lf 24907711 24907711) (.lf 30153283 30153283))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_94 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13546825 13546825) (.lf 14766706 14983646)) (.spT (.lf 13515064 13515064) (.lf 14723570 14940510))) (.spC (.lf 20015913 20343839) (.lf 20133271 20133271))) (.spT (.spC (.spT (.lf 13483505 13483505) (.lf 14694673 14913794)) (.spT (.lf 13452143 13452143) (.lf 14666028 14885150))) (.spC (.lf 19937688 20265349) (.lf 20060791 20060791)))) (.spC (.spT (.lf 25448042 25448042) (.lf 30744541 30744541)) (.spT (.lf 25367637 25367637) (.lf 30656454 30656454)))) (.spT (.spC (.spT (.spC (.spT (.lf 13420979 13420979) (.lf 14627320 14847148)) (.spT (.lf 13390009 13390009) (.lf 14598779 14818607))) (.spC (.lf 19865667 20159971) (.lf 19989272 19989272))) (.spT (.spC (.spT (.lf 13359232 13359232) (.lf 14570377 14790364)) (.spT (.lf 13328646 13328646) (.lf 14534840 14754826))) (.spC (.lf 19788331 20082504) (.lf 19769006 20072842)))) (.spC (.spT (.lf 25288337 25288337) (.lf 30569612 30569612)) (.spT (.lf 25210122 25210122) (.lf 30483992 30483992))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13298250 13298250) (.lf 14506380 14720118)) (.spT (.lf 13268042 13268042) (.lf 14470981 14684719))) (.spC (.lf 19711030 20005744) (.spT (.lf 18532844 18532844) (.lf 19701405 20005744)))) (.spT (.spC (.spT (.lf 13238019 13238019) (.lf 15868636 15868636)) (.spT (.lf 13208181 13208181) (.lf 14416558 14630513))) (.spC (.lf 19634221 19928805) (.spT (.lf 18465878 18465878) (.lf 19624634 19928805))))) (.spC (.spT (.lf 25132972 25132972) (.lf 30399571 30399571)) (.spT (.lf 25056865 25056865) (.lf 30316327 30316327)))) (.spT (.spC (.spT (.spC (.spT (.lf 13178525 13178525) (.lf 15805622 15805622)) (.spT (.lf 13149050 13149050) (.lf 15774411 15774411))) (.spC (.spT (.lf 18432718 18432718) (.lf 19590865 19895436)) (.spT (.lf 18399771 18399771) (.lf 19562167 19866738)))) (.spT (.spC (.spT (.lf 13119755 13119755) (.lf 15743395 15743395)) (.spT (.lf 13090636 13090636) (.lf 15712572 15712572))) (.spC (.spT (.lf 18367035 18367035) (.lf 19523941 19828346)) (.spT (.lf 18334508 18334508) (.lf 19495356 19799760))))) (.spC (.spT (.lf 24981785 24981785) (.lf 30234238 30234238)) (.spT (.lf 24907711 24907711) (.lf 30153283 30153283)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213585316915188668903395950592, 0, true⟩) (by decide +kernel) c4_B0b_sub_94_p0 c4_B0b_sub_94_p1) c4_B0b_sub_94_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213662688167644005170577145856, 0, true⟩) (by decide +kernel) c4_B0b_sub_94_p3 c4_B0b_sub_94_p4) c4_B0b_sub_94_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213740059420099341437758341120, 0, true⟩) (by decide +kernel) c4_B0b_sub_94_p6 c4_B0b_sub_94_p7) c4_B0b_sub_94_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213817430672554677704939536384, 0, true⟩) (by decide +kernel) c4_B0b_sub_94_p9 c4_B0b_sub_94_p10) c4_B0b_sub_94_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15362437 15362437) (.lf 16627832 16862769)) (.spT (.lf 15340255 15340255) (.lf 16611657 16846594))) (.lf 22269171 22269171)) (.spT (.spC (.spT (.lf 15318156 15318156) (.lf 16584815 16821131)) (.spT (.lf 15296140 15296140) (.lf 16560556 16796873))) (.lf 22217361 22217361))) (.spC (.spT (.lf 27803440 27803440) (.lf 30334413 30802378)) (.spT (.lf 27745540 27745540) (.lf 30275138 30743102)))) (.spT (.spT (.spC (.spC (.spT (.lf 15274206 15274206) (.lf 16541587 16774578)) (.spT (.lf 15252354 15252354) (.lf 16517379 16750371))) (.spT (.lf 15219727 15219727) (.lf 16485162 16718154))) (.lf 22140401 22140401)) (.spT (.lf 27659555 27659555) (.lf 30201332 30680920)))) (.spT (.spC (.spT (.spC (.spT (.lf 15176507 15176507) (.lf 16442265 16676020)) (.spT (.lf 15133605 15133605) (.lf 16394281 16628036))) (.lf 22039171 22039171)) (.spT (.spC (.spT (.lf 15091019 15091019) (.lf 16346298 16578924)) (.spT (.lf 15048743 15048743) (.lf 16306507 16539133))) (.lf 21939491 21939491))) (.spC (.spT (.lf 27546494 27546494) (.lf 30069126 30524077)) (.spT (.lf 27435210 27435210) (.lf 29951841 30406791))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15006776 15006776) (.lf 16266539 16501625)) (.spT (.lf 14965114 14965114) (.lf 16219023 16454108))) (.lf 21841327 21841327)) (.spT (.spC (.spT (.lf 14923753 14923753) (.lf 16171506 16406823)) (.spT (.lf 14882690 14882690) (.lf 16139983 16375299))) (.lf 21744645 21744645))) (.spC (.spT (.lf 27325662 27325662) (.lf 29849350 30303647)) (.spT (.lf 27217813 27217813) (.lf 29733092 30187388)))) (.spT (.spC (.spT (.spC (.spT (.lf 14841921 14841921) (.lf 16092816 16327615)) (.spT (.lf 14801445 14801445) (.lf 16053585 16280537))) (.lf 21649413 21649413)) (.spT (.spC (.spT (.lf 14761257 14761257) (.lf 16014227 16240051)) (.spT (.lf 14721354 14721354) (.lf 15967401 16201030))) (.lf 21555601 21555601))) (.spC (.spT (.lf 27111626 27111626) (.lf 29617059 30070616)) (.spT (.lf 27007065 27007065) (.lf 32458530 32458530)))))) = true) ∧
    (evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14681734 14681734) (.lf 15926092 16152714)) (.spT (.lf 14642394 14642394) (.lf 15887248 16113869))) (.lf 21463177 21463177)) (.spT (.spC (.spT (.lf 14603329 14603329) (.lf 15848642 16074202)) (.spT (.lf 14564539 14564539) (.lf 15809968 16035528))) (.lf 21372113 21372113))) (.spC (.spT (.lf 26904095 26904095) (.lf 32345014 32345014)) (.spT (.lf 26802683 26802683) (.lf 32233253 32233253)))) (.spT (.spC (.spT (.spC (.spT (.lf 14526018 14526018) (.lf 15766105 15996469)) (.spT (.lf 14487766 14487766) (.lf 15727689 15958052))) (.lf 21282379 21282379)) (.spT (.spC (.spT (.lf 14449779 14449779) (.lf 15689374 15919895)) (.spT (.lf 14412054 14412054) (.lf 15651125 15881646))) (.lf 21193948 21193948))) (.spC (.spT (.lf 26702795 26702795) (.lf 32123211 32123211)) (.spT (.lf 26604399 26604399) (.lf 32014851 32014851))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14374588 14374588) (.lf 15613067 15836872)) (.spT (.lf 14337380 14337380) (.lf 15575005 15798809))) (.lf 21106793 21106793)) (.spT (.spC (.spT (.lf 14300425 14300425) (.lf 15536976 15760971)) (.spT (.lf 14263722 14263722) (.lf 15499081 15723076))) (.lf 21020887 21020887))) (.spC (.spT (.lf 26507465 26507465) (.lf 31908138 31908138)) (.spT (.lf 26411962 26411962) (.lf 31803038 31803038)))) (.spT (.spC (.spT (.spC (.spT (.lf 14227269 14227269) (.lf 15463643 15688540)) (.spT (.lf 14191061 14191061) (.lf 15425982 15650879))) (.lf 20936205 20936205)) (.spT (.spC (.spT (.lf 14155098 14155098) (.lf 15388255 15613340)) (.spT (.lf 14119376 14119376) (.lf 15350759 15575844))) (.spC (.lf 20712513 21015548) (.lf 20712513 21015548)))) (.spC (.spT (.lf 26317861 26317861) (.lf 31699518 31699518)) (.spT (.lf 26225134 26225134) (.lf 31597546 31597546)))))) = true) ∧
    (evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14083894 14083894) (.lf 15315472 15538401)) (.spT (.lf 14048648 14048648) (.lf 15278154 15501082))) (.spC (.lf 20614548 20950117) (.lf 20614548 20950117))) (.spT (.spC (.spT (.lf 14013636 14013636) (.lf 15240719 15463814)) (.spT (.lf 13978856 13978856) (.lf 15203546 15426641))) (.spC (.lf 20533944 20869238) (.lf 20533944 20869238)))) (.spC (.spT (.lf 26133752 26133752) (.lf 31497090 31497090)) (.spT (.lf 26043689 26043689) (.lf 31398120 31398120)))) (.spT (.spC (.spT (.spC (.spT (.lf 13944306 13944306) (.lf 15171294 15390857)) (.spT (.lf 13909984 13909984) (.lf 15134291 15353854))) (.spC (.lf 20440408 20779059) (.lf 20440408 20779059))) (.spT (.spC (.spT (.lf 13875887 13875887) (.lf 15099608 15318087)) (.spT (.lf 13842012 13842012) (.lf 15062834 15281313))) (.spC (.lf 20360796 20690511) (.lf 20360796 20690511)))) (.spC (.spT (.lf 25954917 25954917) (.lf 31300607 31300607)) (.spT (.lf 25867413 25867413) (.lf 31204520 31204520))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13808359 13808359) (.lf 15026074 15244117)) (.spT (.lf 13774924 13774924) (.lf 14996784 15214826))) (.spC (.lf 20271515 20607629) (.lf 20271515 20607629))) (.spT (.spC (.spT (.lf 13741705 13741705) (.lf 14965347 15185761)) (.spT (.lf 13708701 13708701) (.lf 14928793 15156517))) (.spC (.lf 20192483 20528329) (.lf 20192483 20528329)))) (.spC (.spT (.lf 25781150 25781150) (.lf 31109833 31109833)) (.spT (.lf 25696105 25696105) (.lf 31016518 31016518)))) (.spT (.spC (.spT (.spC (.spT (.lf 13675909 13675909) (.lf 14889336 15105013)) (.spT (.lf 13643328 13643328) (.lf 14860340 15076017))) (.spC (.lf 20113722 20441306) (.lf 20113722 20441306))) (.spT (.spC (.spT (.lf 13610954 13610954) (.lf 14823968 15039836)) (.spT (.lf 13578787 13578787) (.lf 14795099 15010967))) (.spC (.lf 20093531 20420815) (.lf 20206730 20206730)))) (.spC (.spT (.lf 25612254 25612254) (.lf 30924548 30924548)) (.spT (.lf 25529574 25529574) (.lf 30833898 30833898)))))) = true) ∧
    (evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13546825 13546825) (.lf 14766706 14983646)) (.spT (.lf 13515064 13515064) (.lf 14723570 14940510))) (.spC (.lf 20015913 20343839) (.lf 20133271 20133271))) (.spT (.spC (.spT (.lf 13483505 13483505) (.lf 14694673 14913794)) (.spT (.lf 13452143 13452143) (.lf 14666028 14885150))) (.spC (.lf 19937688 20265349) (.lf 20060791 20060791)))) (.spC (.spT (.lf 25448042 25448042) (.lf 30744541 30744541)) (.spT (.lf 25367637 25367637) (.lf 30656454 30656454)))) (.spT (.spC (.spT (.spC (.spT (.lf 13420979 13420979) (.lf 14627320 14847148)) (.spT (.lf 13390009 13390009) (.lf 14598779 14818607))) (.spC (.lf 19865667 20159971) (.lf 19989272 19989272))) (.spT (.spC (.spT (.lf 13359232 13359232) (.lf 14570377 14790364)) (.spT (.lf 13328646 13328646) (.lf 14534840 14754826))) (.spC (.lf 19788331 20082504) (.lf 19769006 20072842)))) (.spC (.spT (.lf 25288337 25288337) (.lf 30569612 30569612)) (.spT (.lf 25210122 25210122) (.lf 30483992 30483992))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13298250 13298250) (.lf 14506380 14720118)) (.spT (.lf 13268042 13268042) (.lf 14470981 14684719))) (.spC (.lf 19711030 20005744) (.spT (.lf 18532844 18532844) (.lf 19701405 20005744)))) (.spT (.spC (.spT (.lf 13238019 13238019) (.lf 15868636 15868636)) (.spT (.lf 13208181 13208181) (.lf 14416558 14630513))) (.spC (.lf 19634221 19928805) (.spT (.lf 18465878 18465878) (.lf 19624634 19928805))))) (.spC (.spT (.lf 25132972 25132972) (.lf 30399571 30399571)) (.spT (.lf 25056865 25056865) (.lf 30316327 30316327)))) (.spT (.spC (.spT (.spC (.spT (.lf 13178525 13178525) (.lf 15805622 15805622)) (.spT (.lf 13149050 13149050) (.lf 15774411 15774411))) (.spC (.spT (.lf 18432718 18432718) (.lf 19590865 19895436)) (.spT (.lf 18399771 18399771) (.lf 19562167 19866738)))) (.spT (.spC (.spT (.lf 13119755 13119755) (.lf 15743395 15743395)) (.spT (.lf 13090636 13090636) (.lf 15712572 15712572))) (.spC (.spT (.lf 18367035 18367035) (.lf 19523941 19828346)) (.spT (.lf 18334508 18334508) (.lf 19495356 19799760))))) (.spC (.spT (.lf 24981785 24981785) (.lf 30234238 30234238)) (.spT (.lf 24907711 24907711) (.lf 30153283 30153283)))))) = true) :=
  ⟨c4_B0b_sub_91, c4_B0b_sub_92, c4_B0b_sub_93, c4_B0b_sub_94⟩

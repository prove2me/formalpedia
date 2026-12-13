-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P08_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:12:31.482916+00:00
-- url     : https://prove2.me/submissions/fd5605ad-39ca-4974-a354-e38ab0ae8f89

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

private theorem c4_B0a_sub_131_p0 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217608622042866154796818104320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15145257 15145257) (.lf 16316612 16427234)) (.spT (.lf 15126172 15126172) (.lf 16300694 16411315))) (.lf 21284801 21284801)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_131_p1 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423217608622042866154796818104320, 0, true⟩ ⟨6277101735386680763835789423217647307669093822930408701952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15107162 15107162) (.lf 16284930 16393190)) (.spT (.lf 15088224 15088224) (.lf 16261098 16369358))) (.lf 21246066 21246066)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_131_p2 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217647307669093822930408701952, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26204077 26204077) (.lf 31123354 31123354)) (.spT (.lf 26164772 26164772) (.lf 31083478 31083478))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_131_p3 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423217647307669093822930408701952, 0, true⟩ ⟨6277101735386680763835789423217685993295321491063999299584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15069358 15069358) (.lf 16245156 16359153)) (.spT (.lf 15050565 15050565) (.lf 16221371 16335368))) (.lf 21207661 21207661)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_131_p4 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423217685993295321491063999299584, 0, true⟩ ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15031844 15031844) (.lf 16205669 16319690)) (.spT (.lf 15013194 15013194) (.lf 16181930 16295952))) (.lf 21169582 21169582)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_131_p5 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423217647307669093822930408701952, 0, true⟩ ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26125827 26125827) (.lf 31043994 31043994)) (.spT (.lf 26087239 26087239) (.lf 31004896 31004896))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_131_p6 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩ ⟨6277101735386680763835789423217763364547776827331180494848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14994615 14994615) (.lf 16166123 16280362)) (.spT (.lf 14976107 14976107) (.lf 16150336 16256681))) (.lf 21131825 21131825)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_131_p7 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423217763364547776827331180494848, 0, true⟩ ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14957669 14957669) (.lf 16134672 16241056)) (.spT (.lf 14939301 14939301) (.lf 16111037 16217422))) (.lf 21094387 21094387)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_131_p8 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩ ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26049003 26049003) (.lf 30966180 30966180)) (.spT (.lf 26011115 26011115) (.lf 30927843 30927843))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_131_p9 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩ ⟨6277101735386680763835789423217840735800232163598361690112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14921002 14921002) (.lf 16095288 16203029)) (.spT (.lf 14902772 14902772) (.lf 16079563 16187303))) (.lf 21057264 21057264)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_131_p10 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423217840735800232163598361690112, 0, true⟩ ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14884611 14884611) (.lf 16056097 16162720)) (.spT (.lf 14866518 14866518) (.lf 16040401 16147025))) (.lf 21020453 21020453)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_131_p11 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩ ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25973572 25973572) (.lf 30889880 30889880)) (.spT (.lf 25936370 25936370) (.lf 30852288 30852288))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_131 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15145257 15145257) (.lf 16316612 16427234)) (.spT (.lf 15126172 15126172) (.lf 16300694 16411315))) (.lf 21284801 21284801)) (.spT (.spC (.spT (.lf 15107162 15107162) (.lf 16284930 16393190)) (.spT (.lf 15088224 15088224) (.lf 16261098 16369358))) (.lf 21246066 21246066))) (.spC (.spT (.lf 26204077 26204077) (.lf 31123354 31123354)) (.spT (.lf 26164772 26164772) (.lf 31083478 31083478)))) (.spT (.spC (.spT (.spC (.spT (.lf 15069358 15069358) (.lf 16245156 16359153)) (.spT (.lf 15050565 15050565) (.lf 16221371 16335368))) (.lf 21207661 21207661)) (.spT (.spC (.spT (.lf 15031844 15031844) (.lf 16205669 16319690)) (.spT (.lf 15013194 15013194) (.lf 16181930 16295952))) (.lf 21169582 21169582))) (.spC (.spT (.lf 26125827 26125827) (.lf 31043994 31043994)) (.spT (.lf 26087239 26087239) (.lf 31004896 31004896))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14994615 14994615) (.lf 16166123 16280362)) (.spT (.lf 14976107 14976107) (.lf 16150336 16256681))) (.lf 21131825 21131825)) (.spT (.spC (.spT (.lf 14957669 14957669) (.lf 16134672 16241056)) (.spT (.lf 14939301 14939301) (.lf 16111037 16217422))) (.lf 21094387 21094387))) (.spC (.spT (.lf 26049003 26049003) (.lf 30966180 30966180)) (.spT (.lf 26011115 26011115) (.lf 30927843 30927843)))) (.spT (.spC (.spT (.spC (.spT (.lf 14921002 14921002) (.lf 16095288 16203029)) (.spT (.lf 14902772 14902772) (.lf 16079563 16187303))) (.lf 21057264 21057264)) (.spT (.spC (.spT (.lf 14884611 14884611) (.lf 16056097 16162720)) (.spT (.lf 14866518 14866518) (.lf 16040401 16147025))) (.lf 21020453 21020453))) (.spC (.spT (.lf 25973572 25973572) (.lf 30889880 30889880)) (.spT (.lf 25936370 25936370) (.lf 30852288 30852288)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217647307669093822930408701952, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217608622042866154796818104320, 0, true⟩) (by decide +kernel) c4_B0a_sub_131_p0 c4_B0a_sub_131_p1) c4_B0a_sub_131_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217685993295321491063999299584, 0, true⟩) (by decide +kernel) c4_B0a_sub_131_p3 c4_B0a_sub_131_p4) c4_B0a_sub_131_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217763364547776827331180494848, 0, true⟩) (by decide +kernel) c4_B0a_sub_131_p6 c4_B0a_sub_131_p7) c4_B0a_sub_131_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217840735800232163598361690112, 0, true⟩) (by decide +kernel) c4_B0a_sub_131_p9 c4_B0a_sub_131_p10) c4_B0a_sub_131_p11)))

private theorem c4_B0a_sub_132_p0 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423217918107052687499865542885376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14848494 14848494) (.lf 16027652 16134455)) (.spT (.lf 14830536 14830536) (.lf 16004197 16111000))) (.lf 20983951 20983951)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_132_p1 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423217918107052687499865542885376, 0, true⟩ ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14812646 14812646) (.lf 15988636 16095479)) (.spT (.lf 14794823 14794823) (.lf 15973030 16079873))) (.lf 20947754 20947754)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_132_p2 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25899506 25899506) (.lf 30815061 30815061)) (.spT (.lf 25862975 25862975) (.lf 30778197 30778197))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_132_p3 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩ ⟨6277101735386680763835789423217995478305142836132724080640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14777067 14777067) (.lf 15949628 16055426)) (.spT (.lf 14759376 14759376) (.lf 15934052 16039851))) (.lf 20911858 20911858)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_132_p4 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423217995478305142836132724080640, 0, true⟩ ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14741751 14741751) (.lf 15918534 16025575)) (.spT (.lf 14724192 14724192) (.lf 15895227 16002269))) (.lf 20876262 20876262)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_132_p5 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩ ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25826775 25826775) (.lf 30741691 30741691)) (.spT (.lf 25790901 25790901) (.lf 30705539 30705539))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_132_p6 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423218072849557598172399905275904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14706698 14706698) (.lf 15879723 15985761)) (.spT (.lf 14689268 14689268) (.lf 15864208 15970246))) (.lf 20840961 20840961)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_132_p7 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218072849557598172399905275904, 0, true⟩ ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14671903 14671903) (.lf 15848738 15954816)) (.spT (.lf 14654602 14654602) (.lf 15833253 15939331))) (.lf 20805953 20805953)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_132_p8 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25755350 25755350) (.lf 30669738 30669738)) (.spT (.lf 25720119 25720119) (.lf 30634285 30634285))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_132_p9 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩ ⟨6277101735386680763835789423218150220810053508667086471168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14637365 14637365) (.lf 15810105 15916410)) (.spT (.lf 14620191 14620191) (.lf 15794650 15900955))) (.lf 20673028 20835165)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_132_p10 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218150220810053508667086471168, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14603080 14603080) (.lf 15774482 15880791)) (.spT (.lf 14586032 14586032) (.lf 15759092 15865401))) (.spC (.lf 20668245 20830311) (.lf 20668245 20830311))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_132_p11 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25685204 25685204) (.lf 30599175 30599175)) (.spT (.lf 25650602 25650602) (.lf 30564404 30564404))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_132 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14848494 14848494) (.lf 16027652 16134455)) (.spT (.lf 14830536 14830536) (.lf 16004197 16111000))) (.lf 20983951 20983951)) (.spT (.spC (.spT (.lf 14812646 14812646) (.lf 15988636 16095479)) (.spT (.lf 14794823 14794823) (.lf 15973030 16079873))) (.lf 20947754 20947754))) (.spC (.spT (.lf 25899506 25899506) (.lf 30815061 30815061)) (.spT (.lf 25862975 25862975) (.lf 30778197 30778197)))) (.spT (.spC (.spT (.spC (.spT (.lf 14777067 14777067) (.lf 15949628 16055426)) (.spT (.lf 14759376 14759376) (.lf 15934052 16039851))) (.lf 20911858 20911858)) (.spT (.spC (.spT (.lf 14741751 14741751) (.lf 15918534 16025575)) (.spT (.lf 14724192 14724192) (.lf 15895227 16002269))) (.lf 20876262 20876262))) (.spC (.spT (.lf 25826775 25826775) (.lf 30741691 30741691)) (.spT (.lf 25790901 25790901) (.lf 30705539 30705539))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14706698 14706698) (.lf 15879723 15985761)) (.spT (.lf 14689268 14689268) (.lf 15864208 15970246))) (.lf 20840961 20840961)) (.spT (.spC (.spT (.lf 14671903 14671903) (.lf 15848738 15954816)) (.spT (.lf 14654602 14654602) (.lf 15833253 15939331))) (.lf 20805953 20805953))) (.spC (.spT (.lf 25755350 25755350) (.lf 30669738 30669738)) (.spT (.lf 25720119 25720119) (.lf 30634285 30634285)))) (.spT (.spC (.spT (.spC (.spT (.lf 14637365 14637365) (.lf 15810105 15916410)) (.spT (.lf 14620191 14620191) (.lf 15794650 15900955))) (.lf 20673028 20835165)) (.spT (.spC (.spT (.lf 14603080 14603080) (.lf 15774482 15880791)) (.spT (.lf 14586032 14586032) (.lf 15759092 15865401))) (.spC (.lf 20668245 20830311) (.lf 20668245 20830311)))) (.spC (.spT (.lf 25685204 25685204) (.lf 30599175 30599175)) (.spT (.lf 25650602 25650602) (.lf 30564404 30564404)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217918107052687499865542885376, 0, true⟩) (by decide +kernel) c4_B0a_sub_132_p0 c4_B0a_sub_132_p1) c4_B0a_sub_132_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217995478305142836132724080640, 0, true⟩) (by decide +kernel) c4_B0a_sub_132_p3 c4_B0a_sub_132_p4) c4_B0a_sub_132_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218072849557598172399905275904, 0, true⟩) (by decide +kernel) c4_B0a_sub_132_p6 c4_B0a_sub_132_p7) c4_B0a_sub_132_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218150220810053508667086471168, 0, true⟩) (by decide +kernel) c4_B0a_sub_132_p9 c4_B0a_sub_132_p10) c4_B0a_sub_132_p11)))

private theorem c4_B0a_sub_133_p0 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218227592062508844934267666432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14569046 14569046) (.lf 15743986 15850494)) (.spT (.lf 14552122 14552122) (.lf 15728626 15835134))) (.spC (.lf 20628289 20790446) (.lf 20628289 20790446))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_133_p1 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218227592062508844934267666432, 0, true⟩ ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14535260 14535260) (.lf 15700728 15812077)) (.spT (.lf 14518459 14518459) (.lf 15693077 15804426))) (.spC (.lf 20598057 20760162) (.lf 20660357 20660357))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_133_p2 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25616310 25616310) (.lf 30529970 30529970)) (.spT (.lf 25582325 25582325) (.lf 30495869 30495869))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_133_p3 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩ ⟨6277101735386680763835789423218304963314964181201448861696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14501719 14501719) (.lf 15670115 15781653)) (.spT (.lf 14485040 14485040) (.lf 15654842 15766380))) (.spC (.lf 20557895 20720090) (.lf 20626834 20626834))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_133_p4 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218304963314964181201448861696, 0, true⟩ ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14468422 14468422) (.lf 15639479 15751048)) (.spT (.lf 14451864 14451864) (.lf 15624236 15735804))) (.spC (.lf 20517704 20679829) (.lf 20517704 20669811))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_133_p5 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩ ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25548643 25548643) (.lf 30462097 30462097)) (.spT (.lf 25515261 25515261) (.lf 30428651 30428651))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_133_p6 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423218382334567419517468630056960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14435365 14435365) (.lf 15609000 15720757)) (.spT (.lf 14418926 14418926) (.lf 15593787 15705544))) (.spC (.lf 20477718 20639934) (.spT (.lf 19332271 19332271) (.lf 20487717 20639934)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_133_p7 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218382334567419517468630056960, 0, true⟩ ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14402546 14402546) (.lf 15578495 15690275)) (.spT (.lf 14386225 14386225) (.lf 16842894 16842894))) (.spC (.lf 20447662 20609827) (.spT (.lf 19299562 19299562) (.lf 20447662 20599842)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_133_p8 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25482177 25482177) (.lf 30395527 30395527)) (.spT (.lf 25449386 25449386) (.lf 30362723 30362723))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_133_p9 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩ ⟨6277101735386680763835789423218459705819874853735811252224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14369963 14369963) (.lf 16826634 16826634)) (.spT (.lf 14353759 14353759) (.lf 16810436 16810436))) (.spC (.lf 20406225 20568276) (.spT (.lf 19267113 19267113) (.lf 20416189 20568276)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_133_p10 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218459705819874853735811252224, 0, true⟩ ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14337612 14337612) (.lf 16794299 16794299)) (.spT (.lf 14321524 14321524) (.lf 16778222 16778222))) (.spC (.spT (.lf 19250985 19250985) (.lf 20401501 20553522)) (.spT (.lf 19234921 19234921) (.lf 20381578 20533598)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_133_p11 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩ ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25416887 25416887) (.lf 30330235 30330235)) (.spT (.lf 25384675 25384675) (.lf 30298059 30298059))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_133 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14569046 14569046) (.lf 15743986 15850494)) (.spT (.lf 14552122 14552122) (.lf 15728626 15835134))) (.spC (.lf 20628289 20790446) (.lf 20628289 20790446))) (.spT (.spC (.spT (.lf 14535260 14535260) (.lf 15700728 15812077)) (.spT (.lf 14518459 14518459) (.lf 15693077 15804426))) (.spC (.lf 20598057 20760162) (.lf 20660357 20660357)))) (.spC (.spT (.lf 25616310 25616310) (.lf 30529970 30529970)) (.spT (.lf 25582325 25582325) (.lf 30495869 30495869)))) (.spT (.spC (.spT (.spC (.spT (.lf 14501719 14501719) (.lf 15670115 15781653)) (.spT (.lf 14485040 14485040) (.lf 15654842 15766380))) (.spC (.lf 20557895 20720090) (.lf 20626834 20626834))) (.spT (.spC (.spT (.lf 14468422 14468422) (.lf 15639479 15751048)) (.spT (.lf 14451864 14451864) (.lf 15624236 15735804))) (.spC (.lf 20517704 20679829) (.lf 20517704 20669811)))) (.spC (.spT (.lf 25548643 25548643) (.lf 30462097 30462097)) (.spT (.lf 25515261 25515261) (.lf 30428651 30428651))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14435365 14435365) (.lf 15609000 15720757)) (.spT (.lf 14418926 14418926) (.lf 15593787 15705544))) (.spC (.lf 20477718 20639934) (.spT (.lf 19332271 19332271) (.lf 20487717 20639934)))) (.spT (.spC (.spT (.lf 14402546 14402546) (.lf 15578495 15690275)) (.spT (.lf 14386225 14386225) (.lf 16842894 16842894))) (.spC (.lf 20447662 20609827) (.spT (.lf 19299562 19299562) (.lf 20447662 20599842))))) (.spC (.spT (.lf 25482177 25482177) (.lf 30395527 30395527)) (.spT (.lf 25449386 25449386) (.lf 30362723 30362723)))) (.spT (.spC (.spT (.spC (.spT (.lf 14369963 14369963) (.lf 16826634 16826634)) (.spT (.lf 14353759 14353759) (.lf 16810436 16810436))) (.spC (.lf 20406225 20568276) (.spT (.lf 19267113 19267113) (.lf 20416189 20568276)))) (.spT (.spC (.spT (.lf 14337612 14337612) (.lf 16794299 16794299)) (.spT (.lf 14321524 14321524) (.lf 16778222 16778222))) (.spC (.spT (.lf 19250985 19250985) (.lf 20401501 20553522)) (.spT (.lf 19234921 19234921) (.lf 20381578 20533598))))) (.spC (.spT (.lf 25416887 25416887) (.lf 30330235 30330235)) (.spT (.lf 25384675 25384675) (.lf 30298059 30298059)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218227592062508844934267666432, 0, true⟩) (by decide +kernel) c4_B0a_sub_133_p0 c4_B0a_sub_133_p1) c4_B0a_sub_133_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218304963314964181201448861696, 0, true⟩) (by decide +kernel) c4_B0a_sub_133_p3 c4_B0a_sub_133_p4) c4_B0a_sub_133_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218382334567419517468630056960, 0, true⟩) (by decide +kernel) c4_B0a_sub_133_p6 c4_B0a_sub_133_p7) c4_B0a_sub_133_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218459705819874853735811252224, 0, true⟩) (by decide +kernel) c4_B0a_sub_133_p9 c4_B0a_sub_133_p10) c4_B0a_sub_133_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15145257 15145257) (.lf 16316612 16427234)) (.spT (.lf 15126172 15126172) (.lf 16300694 16411315))) (.lf 21284801 21284801)) (.spT (.spC (.spT (.lf 15107162 15107162) (.lf 16284930 16393190)) (.spT (.lf 15088224 15088224) (.lf 16261098 16369358))) (.lf 21246066 21246066))) (.spC (.spT (.lf 26204077 26204077) (.lf 31123354 31123354)) (.spT (.lf 26164772 26164772) (.lf 31083478 31083478)))) (.spT (.spC (.spT (.spC (.spT (.lf 15069358 15069358) (.lf 16245156 16359153)) (.spT (.lf 15050565 15050565) (.lf 16221371 16335368))) (.lf 21207661 21207661)) (.spT (.spC (.spT (.lf 15031844 15031844) (.lf 16205669 16319690)) (.spT (.lf 15013194 15013194) (.lf 16181930 16295952))) (.lf 21169582 21169582))) (.spC (.spT (.lf 26125827 26125827) (.lf 31043994 31043994)) (.spT (.lf 26087239 26087239) (.lf 31004896 31004896))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14994615 14994615) (.lf 16166123 16280362)) (.spT (.lf 14976107 14976107) (.lf 16150336 16256681))) (.lf 21131825 21131825)) (.spT (.spC (.spT (.lf 14957669 14957669) (.lf 16134672 16241056)) (.spT (.lf 14939301 14939301) (.lf 16111037 16217422))) (.lf 21094387 21094387))) (.spC (.spT (.lf 26049003 26049003) (.lf 30966180 30966180)) (.spT (.lf 26011115 26011115) (.lf 30927843 30927843)))) (.spT (.spC (.spT (.spC (.spT (.lf 14921002 14921002) (.lf 16095288 16203029)) (.spT (.lf 14902772 14902772) (.lf 16079563 16187303))) (.lf 21057264 21057264)) (.spT (.spC (.spT (.lf 14884611 14884611) (.lf 16056097 16162720)) (.spT (.lf 14866518 14866518) (.lf 16040401 16147025))) (.lf 21020453 21020453))) (.spC (.spT (.lf 25973572 25973572) (.lf 30889880 30889880)) (.spT (.lf 25936370 25936370) (.lf 30852288 30852288)))))) = true) ∧
    (evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14848494 14848494) (.lf 16027652 16134455)) (.spT (.lf 14830536 14830536) (.lf 16004197 16111000))) (.lf 20983951 20983951)) (.spT (.spC (.spT (.lf 14812646 14812646) (.lf 15988636 16095479)) (.spT (.lf 14794823 14794823) (.lf 15973030 16079873))) (.lf 20947754 20947754))) (.spC (.spT (.lf 25899506 25899506) (.lf 30815061 30815061)) (.spT (.lf 25862975 25862975) (.lf 30778197 30778197)))) (.spT (.spC (.spT (.spC (.spT (.lf 14777067 14777067) (.lf 15949628 16055426)) (.spT (.lf 14759376 14759376) (.lf 15934052 16039851))) (.lf 20911858 20911858)) (.spT (.spC (.spT (.lf 14741751 14741751) (.lf 15918534 16025575)) (.spT (.lf 14724192 14724192) (.lf 15895227 16002269))) (.lf 20876262 20876262))) (.spC (.spT (.lf 25826775 25826775) (.lf 30741691 30741691)) (.spT (.lf 25790901 25790901) (.lf 30705539 30705539))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14706698 14706698) (.lf 15879723 15985761)) (.spT (.lf 14689268 14689268) (.lf 15864208 15970246))) (.lf 20840961 20840961)) (.spT (.spC (.spT (.lf 14671903 14671903) (.lf 15848738 15954816)) (.spT (.lf 14654602 14654602) (.lf 15833253 15939331))) (.lf 20805953 20805953))) (.spC (.spT (.lf 25755350 25755350) (.lf 30669738 30669738)) (.spT (.lf 25720119 25720119) (.lf 30634285 30634285)))) (.spT (.spC (.spT (.spC (.spT (.lf 14637365 14637365) (.lf 15810105 15916410)) (.spT (.lf 14620191 14620191) (.lf 15794650 15900955))) (.lf 20673028 20835165)) (.spT (.spC (.spT (.lf 14603080 14603080) (.lf 15774482 15880791)) (.spT (.lf 14586032 14586032) (.lf 15759092 15865401))) (.spC (.lf 20668245 20830311) (.lf 20668245 20830311)))) (.spC (.spT (.lf 25685204 25685204) (.lf 30599175 30599175)) (.spT (.lf 25650602 25650602) (.lf 30564404 30564404)))))) = true) ∧
    (evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14569046 14569046) (.lf 15743986 15850494)) (.spT (.lf 14552122 14552122) (.lf 15728626 15835134))) (.spC (.lf 20628289 20790446) (.lf 20628289 20790446))) (.spT (.spC (.spT (.lf 14535260 14535260) (.lf 15700728 15812077)) (.spT (.lf 14518459 14518459) (.lf 15693077 15804426))) (.spC (.lf 20598057 20760162) (.lf 20660357 20660357)))) (.spC (.spT (.lf 25616310 25616310) (.lf 30529970 30529970)) (.spT (.lf 25582325 25582325) (.lf 30495869 30495869)))) (.spT (.spC (.spT (.spC (.spT (.lf 14501719 14501719) (.lf 15670115 15781653)) (.spT (.lf 14485040 14485040) (.lf 15654842 15766380))) (.spC (.lf 20557895 20720090) (.lf 20626834 20626834))) (.spT (.spC (.spT (.lf 14468422 14468422) (.lf 15639479 15751048)) (.spT (.lf 14451864 14451864) (.lf 15624236 15735804))) (.spC (.lf 20517704 20679829) (.lf 20517704 20669811)))) (.spC (.spT (.lf 25548643 25548643) (.lf 30462097 30462097)) (.spT (.lf 25515261 25515261) (.lf 30428651 30428651))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14435365 14435365) (.lf 15609000 15720757)) (.spT (.lf 14418926 14418926) (.lf 15593787 15705544))) (.spC (.lf 20477718 20639934) (.spT (.lf 19332271 19332271) (.lf 20487717 20639934)))) (.spT (.spC (.spT (.lf 14402546 14402546) (.lf 15578495 15690275)) (.spT (.lf 14386225 14386225) (.lf 16842894 16842894))) (.spC (.lf 20447662 20609827) (.spT (.lf 19299562 19299562) (.lf 20447662 20599842))))) (.spC (.spT (.lf 25482177 25482177) (.lf 30395527 30395527)) (.spT (.lf 25449386 25449386) (.lf 30362723 30362723)))) (.spT (.spC (.spT (.spC (.spT (.lf 14369963 14369963) (.lf 16826634 16826634)) (.spT (.lf 14353759 14353759) (.lf 16810436 16810436))) (.spC (.lf 20406225 20568276) (.spT (.lf 19267113 19267113) (.lf 20416189 20568276)))) (.spT (.spC (.spT (.lf 14337612 14337612) (.lf 16794299 16794299)) (.spT (.lf 14321524 14321524) (.lf 16778222 16778222))) (.spC (.spT (.lf 19250985 19250985) (.lf 20401501 20553522)) (.spT (.lf 19234921 19234921) (.lf 20381578 20533598))))) (.spC (.spT (.lf 25416887 25416887) (.lf 30330235 30330235)) (.spT (.lf 25384675 25384675) (.lf 30298059 30298059)))))) = true) :=
  ⟨c4_B0a_sub_131, c4_B0a_sub_132, c4_B0a_sub_133⟩

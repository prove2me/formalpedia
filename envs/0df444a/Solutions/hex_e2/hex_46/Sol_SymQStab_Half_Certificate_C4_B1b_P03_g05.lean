-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1b_P03_g05
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:48:57.752139+00:00
-- url     : https://prove2.me/submissions/cd9530f7-1971-4f49-8cd0-6ab067b9926b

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
import Definitions.hex_d4.hex_e0.Def_YuHalf_Cert_Data_C4_B1b_Base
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

private theorem c4_B1b_sub_73_p0 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213275831905367323834671169536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14445608 14445608) (.lf 15184637 16427541)) (.spT (.lf 14409457 14409457) (.lf 15140280 16375792))) (.lf 21303857 21303857)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_73_p1 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423213275831905367323834671169536, 0, true⟩ ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14373546 14373546) (.lf 15081340 16310328)) (.spT (.lf 14337873 14337873) (.lf 15051884 16280872))) (.lf 21220616 21220616)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_73_p2 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26804941 26804941) (.lf 28304502 30641359)) (.spT (.lf 26712565 26712565) (.lf 28235332 30572189))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_73_p3 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩ ⟨6277101735386680763835789423213353203157822660101852364800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14302436 14302436) (.lf 15029825 16259628)) (.spT (.lf 14267232 14267232) (.lf 15000527 16230330))) (.lf 21138532 21138532)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_73_p4 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423213353203157822660101852364800, 0, true⟩ ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14232259 14232259) (.lf 14963954 16191607)) (.spT (.lf 14197515 14197515) (.lf 14934756 16162409))) (.lf 21057583 21057583)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_73_p5 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩ ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26621514 26621514) (.lf 28139139 30475131)) (.spT (.lf 26531762 26531762) (.lf 28056781 30392773))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_73_p6 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423213430574410277996369033560064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14162997 14162997) (.lf 14884004 16106415)) (.spT (.lf 14128703 14128703) (.lf 14854919 16077331))) (.lf 20977745 20977745)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_73_p7 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423213430574410277996369033560064, 0, true⟩ ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14094631 14094631) (.lf 14825990 16048311)) (.spT (.lf 14060780 14060780) (.lf 14782597 16004918))) (.lf 20898999 20898999)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_73_p8 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26443284 26443284) (.lf 27906997 30228303)) (.spT (.lf 26356055 26356055) (.lf 27825318 30146624))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_73_p9 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩ ⟨6277101735386680763835789423213507945662733332636214755328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14027146 14027146) (.lf 14757936 15979381)) (.spT (.lf 13993727 13993727) (.lf 14729224 15950669))) (.lf 20821321 20821321)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_73_p10 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423213507945662733332636214755328, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13960523 13960523) (.lf 14686044 15908338)) (.spT (.lf 13927530 13927530) (.lf 14635994 15851138))) (.lf 20744692 20744692)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_73_p11 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26270050 26270050) (.lf 27730456 30048963)) (.spT (.lf 26185247 26185247) (.lf 27649294 29967801))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_73 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14445608 14445608) (.lf 15184637 16427541)) (.spT (.lf 14409457 14409457) (.lf 15140280 16375792))) (.lf 21303857 21303857)) (.spT (.spC (.spT (.lf 14373546 14373546) (.lf 15081340 16310328)) (.spT (.lf 14337873 14337873) (.lf 15051884 16280872))) (.lf 21220616 21220616))) (.spC (.spT (.lf 26804941 26804941) (.lf 28304502 30641359)) (.spT (.lf 26712565 26712565) (.lf 28235332 30572189)))) (.spT (.spC (.spT (.spC (.spT (.lf 14302436 14302436) (.lf 15029825 16259628)) (.spT (.lf 14267232 14267232) (.lf 15000527 16230330))) (.lf 21138532 21138532)) (.spT (.spC (.spT (.lf 14232259 14232259) (.lf 14963954 16191607)) (.spT (.lf 14197515 14197515) (.lf 14934756 16162409))) (.lf 21057583 21057583))) (.spC (.spT (.lf 26621514 26621514) (.lf 28139139 30475131)) (.spT (.lf 26531762 26531762) (.lf 28056781 30392773))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14162997 14162997) (.lf 14884004 16106415)) (.spT (.lf 14128703 14128703) (.lf 14854919 16077331))) (.lf 20977745 20977745)) (.spT (.spC (.spT (.lf 14094631 14094631) (.lf 14825990 16048311)) (.spT (.lf 14060780 14060780) (.lf 14782597 16004918))) (.lf 20898999 20898999))) (.spC (.spT (.lf 26443284 26443284) (.lf 27906997 30228303)) (.spT (.lf 26356055 26356055) (.lf 27825318 30146624)))) (.spT (.spC (.spT (.spC (.spT (.lf 14027146 14027146) (.lf 14757936 15979381)) (.spT (.lf 13993727 13993727) (.lf 14729224 15950669))) (.lf 20821321 20821321)) (.spT (.spC (.spT (.lf 13960523 13960523) (.lf 14686044 15908338)) (.spT (.lf 13927530 13927530) (.lf 14635994 15851138))) (.lf 20744692 20744692))) (.spC (.spT (.lf 26270050 26270050) (.lf 27730456 30048963)) (.spT (.lf 26185247 26185247) (.lf 27649294 29967801)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213275831905367323834671169536, 0, true⟩) (by decide +kernel) c4_B1b_sub_73_p0 c4_B1b_sub_73_p1) c4_B1b_sub_73_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213353203157822660101852364800, 0, true⟩) (by decide +kernel) c4_B1b_sub_73_p3 c4_B1b_sub_73_p4) c4_B1b_sub_73_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213430574410277996369033560064, 0, true⟩) (by decide +kernel) c4_B1b_sub_73_p6 c4_B1b_sub_73_p7) c4_B1b_sub_73_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213507945662733332636214755328, 0, true⟩) (by decide +kernel) c4_B1b_sub_73_p9 c4_B1b_sub_73_p10) c4_B1b_sub_73_p11)))

private theorem c4_B1b_sub_74_p0 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213585316915188668903395950592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13894746 13894746) (.lf 14614370 15830400)) (.spT (.lf 13862170 13862170) (.lf 14585909 15801940))) (.lf 20669092 20669092)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_74_p1 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423213585316915188668903395950592, 0, true⟩ ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13829800 13829800) (.lf 14536080 15738666)) (.spT (.lf 13797633 13797633) (.lf 14500626 15710302))) (.lf 20594502 20594502)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_74_p2 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26101621 26101621) (.lf 27615066 29945885)) (.spT (.lf 26019151 26019151) (.lf 27534320 29865139))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_74_p3 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩ ⟨6277101735386680763835789423213662688167644005170577145856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13765668 13765668) (.lf 14469275 15675450)) (.spT (.lf 13733902 13733902) (.lf 14448080 15654255))) (.lf 20520901 20520901)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_74_p4 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423213662688167644005170577145856, 0, true⟩ ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13702335 13702335) (.lf 14413029 15619050)) (.spT (.lf 13670964 13670964) (.lf 14370845 15569835))) (.lf 20448272 20448272)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_74_p5 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩ ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25937814 25937814) (.lf 27440372 29768262)) (.spT (.lf 25857590 25857590) (.lf 27360137 29688027))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_74_p6 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423213740059420099341437758341120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13639787 13639787) (.lf 14342665 15537103)) (.spT (.lf 13608803 13608803) (.lf 14314680 15509118))) (.lf 20376597 20376597)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_74_p7 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423213740059420099341437758341120, 0, true⟩ ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13578009 13578009) (.lf 14279759 15474859)) (.spT (.lf 13547405 13547405) (.lf 14244879 15439979))) (.lf 20305858 20305858)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_74_p8 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25778458 25778458) (.lf 27279769 29604966)) (.spT (.lf 25700397 25700397) (.lf 27200004 29525201))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_74_p9 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩ ⟨6277101735386680763835789423213817430672554677704939536384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13516987 13516987) (.lf 14227804 15426411)) (.spT (.lf 13486755 13486755) (.lf 14200096 15398703))) (.lf 20236037 20236037)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_74_p10 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423213817430672554677704939536384, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13456707 13456707) (.lf 14154738 15346338)) (.spT (.lf 13426841 13426841) (.lf 14127065 15318665))) (.lf 20167119 20167119)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_74_p11 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25623389 25623389) (.lf 27120407 29442710)) (.spT (.lf 25547412 25547412) (.lf 27027936 29350239))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_74 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13894746 13894746) (.lf 14614370 15830400)) (.spT (.lf 13862170 13862170) (.lf 14585909 15801940))) (.lf 20669092 20669092)) (.spT (.spC (.spT (.lf 13829800 13829800) (.lf 14536080 15738666)) (.spT (.lf 13797633 13797633) (.lf 14500626 15710302))) (.lf 20594502 20594502))) (.spC (.spT (.lf 26101621 26101621) (.lf 27615066 29945885)) (.spT (.lf 26019151 26019151) (.lf 27534320 29865139)))) (.spT (.spC (.spT (.spC (.spT (.lf 13765668 13765668) (.lf 14469275 15675450)) (.spT (.lf 13733902 13733902) (.lf 14448080 15654255))) (.lf 20520901 20520901)) (.spT (.spC (.spT (.lf 13702335 13702335) (.lf 14413029 15619050)) (.spT (.lf 13670964 13670964) (.lf 14370845 15569835))) (.lf 20448272 20448272))) (.spC (.spT (.lf 25937814 25937814) (.lf 27440372 29768262)) (.spT (.lf 25857590 25857590) (.lf 27360137 29688027))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13639787 13639787) (.lf 14342665 15537103)) (.spT (.lf 13608803 13608803) (.lf 14314680 15509118))) (.lf 20376597 20376597)) (.spT (.spC (.spT (.lf 13578009 13578009) (.lf 14279759 15474859)) (.spT (.lf 13547405 13547405) (.lf 14244879 15439979))) (.lf 20305858 20305858))) (.spC (.spT (.lf 25778458 25778458) (.lf 27279769 29604966)) (.spT (.lf 25700397 25700397) (.lf 27200004 29525201)))) (.spT (.spC (.spT (.spC (.spT (.lf 13516987 13516987) (.lf 14227804 15426411)) (.spT (.lf 13486755 13486755) (.lf 14200096 15398703))) (.lf 20236037 20236037)) (.spT (.spC (.spT (.lf 13456707 13456707) (.lf 14154738 15346338)) (.spT (.lf 13426841 13426841) (.lf 14127065 15318665))) (.lf 20167119 20167119))) (.spC (.spT (.lf 25623389 25623389) (.lf 27120407 29442710)) (.spT (.lf 25547412 25547412) (.lf 27027936 29350239)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213585316915188668903395950592, 0, true⟩) (by decide +kernel) c4_B1b_sub_74_p0 c4_B1b_sub_74_p1) c4_B1b_sub_74_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213662688167644005170577145856, 0, true⟩) (by decide +kernel) c4_B1b_sub_74_p3 c4_B1b_sub_74_p4) c4_B1b_sub_74_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213740059420099341437758341120, 0, true⟩) (by decide +kernel) c4_B1b_sub_74_p6 c4_B1b_sub_74_p7) c4_B1b_sub_74_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213817430672554677704939536384, 0, true⟩) (by decide +kernel) c4_B1b_sub_74_p9 c4_B1b_sub_74_p10) c4_B1b_sub_74_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14445608 14445608) (.lf 15184637 16427541)) (.spT (.lf 14409457 14409457) (.lf 15140280 16375792))) (.lf 21303857 21303857)) (.spT (.spC (.spT (.lf 14373546 14373546) (.lf 15081340 16310328)) (.spT (.lf 14337873 14337873) (.lf 15051884 16280872))) (.lf 21220616 21220616))) (.spC (.spT (.lf 26804941 26804941) (.lf 28304502 30641359)) (.spT (.lf 26712565 26712565) (.lf 28235332 30572189)))) (.spT (.spC (.spT (.spC (.spT (.lf 14302436 14302436) (.lf 15029825 16259628)) (.spT (.lf 14267232 14267232) (.lf 15000527 16230330))) (.lf 21138532 21138532)) (.spT (.spC (.spT (.lf 14232259 14232259) (.lf 14963954 16191607)) (.spT (.lf 14197515 14197515) (.lf 14934756 16162409))) (.lf 21057583 21057583))) (.spC (.spT (.lf 26621514 26621514) (.lf 28139139 30475131)) (.spT (.lf 26531762 26531762) (.lf 28056781 30392773))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14162997 14162997) (.lf 14884004 16106415)) (.spT (.lf 14128703 14128703) (.lf 14854919 16077331))) (.lf 20977745 20977745)) (.spT (.spC (.spT (.lf 14094631 14094631) (.lf 14825990 16048311)) (.spT (.lf 14060780 14060780) (.lf 14782597 16004918))) (.lf 20898999 20898999))) (.spC (.spT (.lf 26443284 26443284) (.lf 27906997 30228303)) (.spT (.lf 26356055 26356055) (.lf 27825318 30146624)))) (.spT (.spC (.spT (.spC (.spT (.lf 14027146 14027146) (.lf 14757936 15979381)) (.spT (.lf 13993727 13993727) (.lf 14729224 15950669))) (.lf 20821321 20821321)) (.spT (.spC (.spT (.lf 13960523 13960523) (.lf 14686044 15908338)) (.spT (.lf 13927530 13927530) (.lf 14635994 15851138))) (.lf 20744692 20744692))) (.spC (.spT (.lf 26270050 26270050) (.lf 27730456 30048963)) (.spT (.lf 26185247 26185247) (.lf 27649294 29967801)))))) = true) ∧
    (evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13894746 13894746) (.lf 14614370 15830400)) (.spT (.lf 13862170 13862170) (.lf 14585909 15801940))) (.lf 20669092 20669092)) (.spT (.spC (.spT (.lf 13829800 13829800) (.lf 14536080 15738666)) (.spT (.lf 13797633 13797633) (.lf 14500626 15710302))) (.lf 20594502 20594502))) (.spC (.spT (.lf 26101621 26101621) (.lf 27615066 29945885)) (.spT (.lf 26019151 26019151) (.lf 27534320 29865139)))) (.spT (.spC (.spT (.spC (.spT (.lf 13765668 13765668) (.lf 14469275 15675450)) (.spT (.lf 13733902 13733902) (.lf 14448080 15654255))) (.lf 20520901 20520901)) (.spT (.spC (.spT (.lf 13702335 13702335) (.lf 14413029 15619050)) (.spT (.lf 13670964 13670964) (.lf 14370845 15569835))) (.lf 20448272 20448272))) (.spC (.spT (.lf 25937814 25937814) (.lf 27440372 29768262)) (.spT (.lf 25857590 25857590) (.lf 27360137 29688027))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13639787 13639787) (.lf 14342665 15537103)) (.spT (.lf 13608803 13608803) (.lf 14314680 15509118))) (.lf 20376597 20376597)) (.spT (.spC (.spT (.lf 13578009 13578009) (.lf 14279759 15474859)) (.spT (.lf 13547405 13547405) (.lf 14244879 15439979))) (.lf 20305858 20305858))) (.spC (.spT (.lf 25778458 25778458) (.lf 27279769 29604966)) (.spT (.lf 25700397 25700397) (.lf 27200004 29525201)))) (.spT (.spC (.spT (.spC (.spT (.lf 13516987 13516987) (.lf 14227804 15426411)) (.spT (.lf 13486755 13486755) (.lf 14200096 15398703))) (.lf 20236037 20236037)) (.spT (.spC (.spT (.lf 13456707 13456707) (.lf 14154738 15346338)) (.spT (.lf 13426841 13426841) (.lf 14127065 15318665))) (.lf 20167119 20167119))) (.spC (.spT (.lf 25623389 25623389) (.lf 27120407 29442710)) (.spT (.lf 25547412 25547412) (.lf 27027936 29350239)))))) = true) :=
  ⟨c4_B1b_sub_73, c4_B1b_sub_74⟩

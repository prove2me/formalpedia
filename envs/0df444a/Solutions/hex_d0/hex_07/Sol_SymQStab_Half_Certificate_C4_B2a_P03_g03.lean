-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2a_P03_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:35:11.799372+00:00
-- url     : https://prove2.me/submissions/f1ae807c-890e-47ba-97d9-26a598f37de6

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
import Definitions.hex_5b.hex_2f.Def_YuHalf_Cert_Data_C4_B2a_Base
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

private theorem c4_B2a_sub_71_p0 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214204286934831359040845512704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.lf 13569260 15132064) (.spT (.lf 13094990 13094990) (.lf 13542757 15171818))) (.lf 19852248 19852248)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_71_p1 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423214204286934831359040845512704, 0, true⟩ ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13067929 13067929) (.lf 13509652 15139775)) (.spT (.lf 13041023 13041023) (.lf 13483240 15113363))) (.lf 19790682 19790682)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_71_p2 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25247183 25247183) (.lf 26220328 29417406)) (.spT (.lf 25179661 25179661) (.lf 26156470 29353547))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_71_p3 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩ ⟨6277101735386680763835789423214281658187286695308026707968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13014270 13014270) (.lf 13460073 15087652)) (.spT (.lf 12987670 12987670) (.lf 13433732 15061311))) (.lf 19729868 19729868)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_71_p4 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423214281658187286695308026707968, 0, true⟩ ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12961220 12961220) (.lf 13414226 15042726)) (.spT (.lf 12934920 12934920) (.lf 13381397 15003330))) (.lf 19669793 19669793)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_71_p5 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩ ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25113001 25113001) (.lf 26079908 29273618)) (.spT (.lf 25047187 25047187) (.lf 26003688 29197399))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_71_p6 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423214359029439742031575207903232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12908768 12908768) (.lf 13355238 14979151)) (.spT (.lf 12882763 12882763) (.lf 13335627 14959540))) (.lf 19610446 19610446)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_71_p7 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423214359029439742031575207903232, 0, true⟩ ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12856904 12856904) (.lf 13303209 14921518)) (.spT (.lf 12831190 12831190) (.lf 13277137 14895446))) (.lf 19551813 19551813)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_71_p8 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24982204 24982204) (.lf 25910524 29095428)) (.spT (.lf 24918040 24918040) (.lf 25859819 29044722))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_71_p9 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩ ⟨6277101735386680763835789423214436400692197367842389098496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12805619 12805619) (.lf 13264279 14884936)) (.spT (.lf 12780190 12780190) (.lf 13225342 14839511))) (.lf 19493883 19493883)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_71_p10 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423214436400692197367842389098496, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12754903 12754903) (.lf 13212541 14834385)) (.spT (.lf 12729755 12729755) (.lf 13173756 14789137))) (.lf 19436644 19436644)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_71_p11 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24854680 24854680) (.lf 25771628 28953172)) (.spT (.lf 24792110 24792110) (.lf 25721194 28902738))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_71 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.lf 13569260 15132064) (.spT (.lf 13094990 13094990) (.lf 13542757 15171818))) (.lf 19852248 19852248)) (.spT (.spC (.spT (.lf 13067929 13067929) (.lf 13509652 15139775)) (.spT (.lf 13041023 13041023) (.lf 13483240 15113363))) (.lf 19790682 19790682))) (.spC (.spT (.lf 25247183 25247183) (.lf 26220328 29417406)) (.spT (.lf 25179661 25179661) (.lf 26156470 29353547)))) (.spT (.spC (.spT (.spC (.spT (.lf 13014270 13014270) (.lf 13460073 15087652)) (.spT (.lf 12987670 12987670) (.lf 13433732 15061311))) (.lf 19729868 19729868)) (.spT (.spC (.spT (.lf 12961220 12961220) (.lf 13414226 15042726)) (.spT (.lf 12934920 12934920) (.lf 13381397 15003330))) (.lf 19669793 19669793))) (.spC (.spT (.lf 25113001 25113001) (.lf 26079908 29273618)) (.spT (.lf 25047187 25047187) (.lf 26003688 29197399))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12908768 12908768) (.lf 13355238 14979151)) (.spT (.lf 12882763 12882763) (.lf 13335627 14959540))) (.lf 19610446 19610446)) (.spT (.spC (.spT (.lf 12856904 12856904) (.lf 13303209 14921518)) (.spT (.lf 12831190 12831190) (.lf 13277137 14895446))) (.lf 19551813 19551813))) (.spC (.spT (.lf 24982204 24982204) (.lf 25910524 29095428)) (.spT (.lf 24918040 24918040) (.lf 25859819 29044722)))) (.spT (.spC (.spT (.spC (.spT (.lf 12805619 12805619) (.lf 13264279 14884936)) (.spT (.lf 12780190 12780190) (.lf 13225342 14839511))) (.lf 19493883 19493883)) (.spT (.spC (.spT (.lf 12754903 12754903) (.lf 13212541 14834385)) (.spT (.lf 12729755 12729755) (.lf 13173756 14789137))) (.lf 19436644 19436644))) (.spC (.spT (.lf 24854680 24854680) (.lf 25771628 28953172)) (.spT (.lf 24792110 24792110) (.lf 25721194 28902738)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214204286934831359040845512704, 0, true⟩) (by decide +kernel) c4_B2a_sub_71_p0 c4_B2a_sub_71_p1) c4_B2a_sub_71_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214281658187286695308026707968, 0, true⟩) (by decide +kernel) c4_B2a_sub_71_p3 c4_B2a_sub_71_p4) c4_B2a_sub_71_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214359029439742031575207903232, 0, true⟩) (by decide +kernel) c4_B2a_sub_71_p6 c4_B2a_sub_71_p7) c4_B2a_sub_71_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214436400692197367842389098496, 0, true⟩) (by decide +kernel) c4_B2a_sub_71_p9 c4_B2a_sub_71_p10) c4_B2a_sub_71_p11)))

private theorem c4_B2a_sub_72_p0 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423214513771944652704109570293760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12704746 12704746) (.lf 13155848 14772415)) (.spT (.lf 12679875 12679875) (.lf 13123619 14733741))) (.lf 19380085 19380085)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_72_p1 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423214513771944652704109570293760, 0, true⟩ ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12655140 12655140) (.lf 13107795 14722063)) (.spT (.lf 12630541 12630541) (.lf 13088613 14702881))) (.lf 19324195 19324195)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_72_p2 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24730319 24730319) (.lf 25688885 28880902)) (.spT (.lf 24669293 24669293) (.lf 25613625 28805642))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_72_p3 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩ ⟨6277101735386680763835789423214591143197108040376751489024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12606075 12606075) (.lf 13050367 14656297)) (.spT (.lf 12581743 12581743) (.lf 13031250 14637180))) (.lf 19268963 19268963)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_72_p4 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423214591143197108040376751489024, 0, true⟩ ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12557544 12557544) (.lf 13012134 14622004)) (.spT (.lf 12533475 12533475) (.lf 12993073 14602943))) (.lf 19214378 19214378)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_72_p5 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩ ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24609019 24609019) (.lf 25551311 28739878)) (.spT (.lf 24549486 24549486) (.lf 25476454 28665021))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_72_p6 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423214668514449563376643932684288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12509536 12509536) (.lf 12957702 14564184)) (.spT (.lf 12485726 12485726) (.lf 12938712 14545194))) (.lf 19160429 19160429)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_72_p7 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423214668514449563376643932684288, 0, true⟩ ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12462044 12462044) (.lf 12913557 14514636)) (.spT (.lf 12438489 12438489) (.lf 12888311 14483078))) (.lf 19107108 19107108)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_72_p8 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24490681 24490681) (.lf 25414466 28599912)) (.spT (.lf 24432593 24432593) (.lf 25352389 28537835))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_72_p9 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩ ⟨6277101735386680763835789423214745885702018712911113879552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12415060 12415060) (.lf 12863151 14462882)) (.spT (.lf 12391756 12391756) (.lf 12837991 14437721))) (.lf 19054402 19054402)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_72_p10 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423214745885702018712911113879552, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12368575 12368575) (.lf 12819304 14419938)) (.spT (.lf 12345518 12345518) (.lf 12794218 14382308))) (.lf 19002304 19002304)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_72_p11 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24375211 24375211) (.lf 25278331 28452526)) (.spT (.lf 24318522 24318522) (.lf 25228959 28403154))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_72 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12704746 12704746) (.lf 13155848 14772415)) (.spT (.lf 12679875 12679875) (.lf 13123619 14733741))) (.lf 19380085 19380085)) (.spT (.spC (.spT (.lf 12655140 12655140) (.lf 13107795 14722063)) (.spT (.lf 12630541 12630541) (.lf 13088613 14702881))) (.lf 19324195 19324195))) (.spC (.spT (.lf 24730319 24730319) (.lf 25688885 28880902)) (.spT (.lf 24669293 24669293) (.lf 25613625 28805642)))) (.spT (.spC (.spT (.spC (.spT (.lf 12606075 12606075) (.lf 13050367 14656297)) (.spT (.lf 12581743 12581743) (.lf 13031250 14637180))) (.lf 19268963 19268963)) (.spT (.spC (.spT (.lf 12557544 12557544) (.lf 13012134 14622004)) (.spT (.lf 12533475 12533475) (.lf 12993073 14602943))) (.lf 19214378 19214378))) (.spC (.spT (.lf 24609019 24609019) (.lf 25551311 28739878)) (.spT (.lf 24549486 24549486) (.lf 25476454 28665021))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12509536 12509536) (.lf 12957702 14564184)) (.spT (.lf 12485726 12485726) (.lf 12938712 14545194))) (.lf 19160429 19160429)) (.spT (.spC (.spT (.lf 12462044 12462044) (.lf 12913557 14514636)) (.spT (.lf 12438489 12438489) (.lf 12888311 14483078))) (.lf 19107108 19107108))) (.spC (.spT (.lf 24490681 24490681) (.lf 25414466 28599912)) (.spT (.lf 24432593 24432593) (.lf 25352389 28537835)))) (.spT (.spC (.spT (.spC (.spT (.lf 12415060 12415060) (.lf 12863151 14462882)) (.spT (.lf 12391756 12391756) (.lf 12837991 14437721))) (.lf 19054402 19054402)) (.spT (.spC (.spT (.lf 12368575 12368575) (.lf 12819304 14419938)) (.spT (.lf 12345518 12345518) (.lf 12794218 14382308))) (.lf 19002304 19002304))) (.spC (.spT (.lf 24375211 24375211) (.lf 25278331 28452526)) (.spT (.lf 24318522 24318522) (.lf 25228959 28403154)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214513771944652704109570293760, 0, true⟩) (by decide +kernel) c4_B2a_sub_72_p0 c4_B2a_sub_72_p1) c4_B2a_sub_72_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214591143197108040376751489024, 0, true⟩) (by decide +kernel) c4_B2a_sub_72_p3 c4_B2a_sub_72_p4) c4_B2a_sub_72_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214668514449563376643932684288, 0, true⟩) (by decide +kernel) c4_B2a_sub_72_p6 c4_B2a_sub_72_p7) c4_B2a_sub_72_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214745885702018712911113879552, 0, true⟩) (by decide +kernel) c4_B2a_sub_72_p9 c4_B2a_sub_72_p10) c4_B2a_sub_72_p11)))

private theorem c4_B2a_sub_73_p0 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423214823256954474049178295074816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12322583 12322583) (.lf 12766748 14359532)) (.spT (.lf 12299768 12299768) (.lf 12754243 14340775))) (.lf 18950803 18950803)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_73_p1 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423214823256954474049178295074816, 0, true⟩ ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12277074 12277074) (.lf 12732107 14312749)) (.spT (.lf 12254499 12254499) (.lf 12713484 14287918))) (.lf 18899890 18899890)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_73_p2 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24262517 24262517) (.lf 25167721 28338503)) (.spT (.lf 24207185 24207185) (.lf 25106307 28277089))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_73_p3 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩ ⟨6277101735386680763835789423214900628206929385445476270080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12232042 12232042) (.lf 12685296 14263210)) (.spT (.lf 12209702 12209702) (.lf 12666732 14238459))) (.lf 18849556 18849556)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_73_p4 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423214900628206929385445476270080, 0, true⟩ ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12187479 12187479) (.lf 12648168 14213402)) (.spT (.lf 12165371 12165371) (.lf 12629659 14188723))) (.lf 18799792 18799792)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_73_p5 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩ ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24152515 24152515) (.lf 25057414 28217631)) (.spT (.lf 24098496 24098496) (.lf 25008522 28156516))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_73_p6 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423214977999459384721712657465344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12143378 12143378) (.lf 12605093 14162133)) (.spT (.lf 12121498 12121498) (.lf 12586637 14143678))) (.lf 18750588 18750588)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_73_p7 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423214977999459384721712657465344, 0, true⟩ ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12099732 12099732) (.lf 12568164 14113835)) (.spT (.lf 12078077 12078077) (.lf 12549762 14095434))) (.lf 18701938 18701938)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_73_p8 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24045120 24045120) (.lf 24959795 28087687)) (.spT (.lf 23992375 23992375) (.lf 24911140 28026869))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_73_p9 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩ ⟨6277101735386680763835789423215055370711840057979838660608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12056534 12056534) (.lf 12529534 14066489)) (.spT (.lf 12035101 12035101) (.lf 12505062 14042018))) (.lf 18653831 18653831)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_73_p10 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423215055370711840057979838660608, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12013777 12013777) (.lf 12486768 14022074)) (.spT (.lf 11992562 11992562) (.lf 12474562 13997662))) (.lf 18606260 18606260)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_73_p11 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23940253 23940253) (.lf 24865049 27973318)) (.spT (.lf 23888744 23888744) (.lf 24828644 27924778))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_73 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12322583 12322583) (.lf 12766748 14359532)) (.spT (.lf 12299768 12299768) (.lf 12754243 14340775))) (.lf 18950803 18950803)) (.spT (.spC (.spT (.lf 12277074 12277074) (.lf 12732107 14312749)) (.spT (.lf 12254499 12254499) (.lf 12713484 14287918))) (.lf 18899890 18899890))) (.spC (.spT (.lf 24262517 24262517) (.lf 25167721 28338503)) (.spT (.lf 24207185 24207185) (.lf 25106307 28277089)))) (.spT (.spC (.spT (.spC (.spT (.lf 12232042 12232042) (.lf 12685296 14263210)) (.spT (.lf 12209702 12209702) (.lf 12666732 14238459))) (.lf 18849556 18849556)) (.spT (.spC (.spT (.lf 12187479 12187479) (.lf 12648168 14213402)) (.spT (.lf 12165371 12165371) (.lf 12629659 14188723))) (.lf 18799792 18799792))) (.spC (.spT (.lf 24152515 24152515) (.lf 25057414 28217631)) (.spT (.lf 24098496 24098496) (.lf 25008522 28156516))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12143378 12143378) (.lf 12605093 14162133)) (.spT (.lf 12121498 12121498) (.lf 12586637 14143678))) (.lf 18750588 18750588)) (.spT (.spC (.spT (.lf 12099732 12099732) (.lf 12568164 14113835)) (.spT (.lf 12078077 12078077) (.lf 12549762 14095434))) (.lf 18701938 18701938))) (.spC (.spT (.lf 24045120 24045120) (.lf 24959795 28087687)) (.spT (.lf 23992375 23992375) (.lf 24911140 28026869)))) (.spT (.spC (.spT (.spC (.spT (.lf 12056534 12056534) (.lf 12529534 14066489)) (.spT (.lf 12035101 12035101) (.lf 12505062 14042018))) (.lf 18653831 18653831)) (.spT (.spC (.spT (.lf 12013777 12013777) (.lf 12486768 14022074)) (.spT (.lf 11992562 11992562) (.lf 12474562 13997662))) (.lf 18606260 18606260))) (.spC (.spT (.lf 23940253 23940253) (.lf 24865049 27973318)) (.spT (.lf 23888744 23888744) (.lf 24828644 27924778)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214823256954474049178295074816, 0, true⟩) (by decide +kernel) c4_B2a_sub_73_p0 c4_B2a_sub_73_p1) c4_B2a_sub_73_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214900628206929385445476270080, 0, true⟩) (by decide +kernel) c4_B2a_sub_73_p3 c4_B2a_sub_73_p4) c4_B2a_sub_73_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214977999459384721712657465344, 0, true⟩) (by decide +kernel) c4_B2a_sub_73_p6 c4_B2a_sub_73_p7) c4_B2a_sub_73_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215055370711840057979838660608, 0, true⟩) (by decide +kernel) c4_B2a_sub_73_p9 c4_B2a_sub_73_p10) c4_B2a_sub_73_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.lf 13569260 15132064) (.spT (.lf 13094990 13094990) (.lf 13542757 15171818))) (.lf 19852248 19852248)) (.spT (.spC (.spT (.lf 13067929 13067929) (.lf 13509652 15139775)) (.spT (.lf 13041023 13041023) (.lf 13483240 15113363))) (.lf 19790682 19790682))) (.spC (.spT (.lf 25247183 25247183) (.lf 26220328 29417406)) (.spT (.lf 25179661 25179661) (.lf 26156470 29353547)))) (.spT (.spC (.spT (.spC (.spT (.lf 13014270 13014270) (.lf 13460073 15087652)) (.spT (.lf 12987670 12987670) (.lf 13433732 15061311))) (.lf 19729868 19729868)) (.spT (.spC (.spT (.lf 12961220 12961220) (.lf 13414226 15042726)) (.spT (.lf 12934920 12934920) (.lf 13381397 15003330))) (.lf 19669793 19669793))) (.spC (.spT (.lf 25113001 25113001) (.lf 26079908 29273618)) (.spT (.lf 25047187 25047187) (.lf 26003688 29197399))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12908768 12908768) (.lf 13355238 14979151)) (.spT (.lf 12882763 12882763) (.lf 13335627 14959540))) (.lf 19610446 19610446)) (.spT (.spC (.spT (.lf 12856904 12856904) (.lf 13303209 14921518)) (.spT (.lf 12831190 12831190) (.lf 13277137 14895446))) (.lf 19551813 19551813))) (.spC (.spT (.lf 24982204 24982204) (.lf 25910524 29095428)) (.spT (.lf 24918040 24918040) (.lf 25859819 29044722)))) (.spT (.spC (.spT (.spC (.spT (.lf 12805619 12805619) (.lf 13264279 14884936)) (.spT (.lf 12780190 12780190) (.lf 13225342 14839511))) (.lf 19493883 19493883)) (.spT (.spC (.spT (.lf 12754903 12754903) (.lf 13212541 14834385)) (.spT (.lf 12729755 12729755) (.lf 13173756 14789137))) (.lf 19436644 19436644))) (.spC (.spT (.lf 24854680 24854680) (.lf 25771628 28953172)) (.spT (.lf 24792110 24792110) (.lf 25721194 28902738)))))) = true) ∧
    (evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12704746 12704746) (.lf 13155848 14772415)) (.spT (.lf 12679875 12679875) (.lf 13123619 14733741))) (.lf 19380085 19380085)) (.spT (.spC (.spT (.lf 12655140 12655140) (.lf 13107795 14722063)) (.spT (.lf 12630541 12630541) (.lf 13088613 14702881))) (.lf 19324195 19324195))) (.spC (.spT (.lf 24730319 24730319) (.lf 25688885 28880902)) (.spT (.lf 24669293 24669293) (.lf 25613625 28805642)))) (.spT (.spC (.spT (.spC (.spT (.lf 12606075 12606075) (.lf 13050367 14656297)) (.spT (.lf 12581743 12581743) (.lf 13031250 14637180))) (.lf 19268963 19268963)) (.spT (.spC (.spT (.lf 12557544 12557544) (.lf 13012134 14622004)) (.spT (.lf 12533475 12533475) (.lf 12993073 14602943))) (.lf 19214378 19214378))) (.spC (.spT (.lf 24609019 24609019) (.lf 25551311 28739878)) (.spT (.lf 24549486 24549486) (.lf 25476454 28665021))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12509536 12509536) (.lf 12957702 14564184)) (.spT (.lf 12485726 12485726) (.lf 12938712 14545194))) (.lf 19160429 19160429)) (.spT (.spC (.spT (.lf 12462044 12462044) (.lf 12913557 14514636)) (.spT (.lf 12438489 12438489) (.lf 12888311 14483078))) (.lf 19107108 19107108))) (.spC (.spT (.lf 24490681 24490681) (.lf 25414466 28599912)) (.spT (.lf 24432593 24432593) (.lf 25352389 28537835)))) (.spT (.spC (.spT (.spC (.spT (.lf 12415060 12415060) (.lf 12863151 14462882)) (.spT (.lf 12391756 12391756) (.lf 12837991 14437721))) (.lf 19054402 19054402)) (.spT (.spC (.spT (.lf 12368575 12368575) (.lf 12819304 14419938)) (.spT (.lf 12345518 12345518) (.lf 12794218 14382308))) (.lf 19002304 19002304))) (.spC (.spT (.lf 24375211 24375211) (.lf 25278331 28452526)) (.spT (.lf 24318522 24318522) (.lf 25228959 28403154)))))) = true) ∧
    (evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12322583 12322583) (.lf 12766748 14359532)) (.spT (.lf 12299768 12299768) (.lf 12754243 14340775))) (.lf 18950803 18950803)) (.spT (.spC (.spT (.lf 12277074 12277074) (.lf 12732107 14312749)) (.spT (.lf 12254499 12254499) (.lf 12713484 14287918))) (.lf 18899890 18899890))) (.spC (.spT (.lf 24262517 24262517) (.lf 25167721 28338503)) (.spT (.lf 24207185 24207185) (.lf 25106307 28277089)))) (.spT (.spC (.spT (.spC (.spT (.lf 12232042 12232042) (.lf 12685296 14263210)) (.spT (.lf 12209702 12209702) (.lf 12666732 14238459))) (.lf 18849556 18849556)) (.spT (.spC (.spT (.lf 12187479 12187479) (.lf 12648168 14213402)) (.spT (.lf 12165371 12165371) (.lf 12629659 14188723))) (.lf 18799792 18799792))) (.spC (.spT (.lf 24152515 24152515) (.lf 25057414 28217631)) (.spT (.lf 24098496 24098496) (.lf 25008522 28156516))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12143378 12143378) (.lf 12605093 14162133)) (.spT (.lf 12121498 12121498) (.lf 12586637 14143678))) (.lf 18750588 18750588)) (.spT (.spC (.spT (.lf 12099732 12099732) (.lf 12568164 14113835)) (.spT (.lf 12078077 12078077) (.lf 12549762 14095434))) (.lf 18701938 18701938))) (.spC (.spT (.lf 24045120 24045120) (.lf 24959795 28087687)) (.spT (.lf 23992375 23992375) (.lf 24911140 28026869)))) (.spT (.spC (.spT (.spC (.spT (.lf 12056534 12056534) (.lf 12529534 14066489)) (.spT (.lf 12035101 12035101) (.lf 12505062 14042018))) (.lf 18653831 18653831)) (.spT (.spC (.spT (.lf 12013777 12013777) (.lf 12486768 14022074)) (.spT (.lf 11992562 11992562) (.lf 12474562 13997662))) (.lf 18606260 18606260))) (.spC (.spT (.lf 23940253 23940253) (.lf 24865049 27973318)) (.spT (.lf 23888744 23888744) (.lf 24828644 27924778)))))) = true) :=
  ⟨c4_B2a_sub_71, c4_B2a_sub_72, c4_B2a_sub_73⟩

-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0d_P07_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:36:00.662562+00:00
-- url     : https://prove2.me/submissions/820e0e7f-1af4-4e16-8c49-ac749426dcba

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
import Definitions.hex_eb.hex_5b.Def_YuHalf_Cert_Data_C4_B0d_Base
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

private theorem c4_B0d_sub_122_p0 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423221941412180364985758965039104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12356398 12356398) (.lf 13402164 13820400)) (.spT (.lf 12347129 12347129) (.lf 13389076 13813856))) (.lf 18688799 18688799)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_122_p1 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423221941412180364985758965039104, 0, true⟩ ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12337887 12337887) (.lf 13382536 13799592)) (.spT (.lf 12328672 12328672) (.lf 13369454 13786510))) (.lf 18672315 18672315)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_122_p2 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23758430 23758430) (.lf 25846987 26685502)) (.spT (.lf 23743546 23743546) (.lf 25834372 26672887))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_122_p3 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩ ⟨6277101735386680763835789423222018783432820322026146234368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12319483 12319483) (.lf 13364599 13783278)) (.spT (.lf 12310320 12310320) (.lf 13358083 13770246))) (.lf 18655952 18655952)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_122_p4 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423222018783432820322026146234368, 0, true⟩ ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12301183 12301183) (.lf 13349889 13760853)) (.spT (.lf 12292072 12292072) (.lf 13336839 13754329))) (.lf 18639708 18639708)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_122_p5 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩ ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23728795 23728795) (.lf 25821758 26647420)) (.spT (.lf 23714175 23714175) (.lf 25809162 26647420))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_122_p6 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423222096154685275658293327429632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12282987 12282987) (.lf 13332025 13743364)) (.spT (.lf 12273929 12273929) (.lf 13325521 13736860))) (.lf 18623584 18623584)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_122_p7 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423222096154685275658293327429632, 0, true⟩ ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12264895 12264895) (.lf 13320529 13730700)) (.spT (.lf 12255888 12255888) (.lf 13307558 13717730))) (.lf 18607578 18607578)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_122_p8 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23699687 23699687) (.lf 25796566 26621990)) (.spT (.lf 23685330 23685330) (.lf 25783988 26609412))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_122_p9 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩ ⟨6277101735386680763835789423222173525937730994560508624896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12246906 12246906) (.lf 13301035 13703929)) (.spT (.lf 12237950 12237950) (.lf 13288084 13697454))) (.lf 18591690 18591690)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_122_p10 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423222173525937730994560508624896, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12229019 12229019) (.lf 13275082 13691000)) (.spT (.lf 12220113 12220113) (.lf 13275082 13684531))) (.lf 18575918 18575918)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_122_p11 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23671101 23671101) (.lf 25774286 26601904)) (.spT (.lf 23657001 23657001) (.lf 25761707 26589325))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_122 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12356398 12356398) (.lf 13402164 13820400)) (.spT (.lf 12347129 12347129) (.lf 13389076 13813856))) (.lf 18688799 18688799)) (.spT (.spC (.spT (.lf 12337887 12337887) (.lf 13382536 13799592)) (.spT (.lf 12328672 12328672) (.lf 13369454 13786510))) (.lf 18672315 18672315))) (.spC (.spT (.lf 23758430 23758430) (.lf 25846987 26685502)) (.spT (.lf 23743546 23743546) (.lf 25834372 26672887)))) (.spT (.spC (.spT (.spC (.spT (.lf 12319483 12319483) (.lf 13364599 13783278)) (.spT (.lf 12310320 12310320) (.lf 13358083 13770246))) (.lf 18655952 18655952)) (.spT (.spC (.spT (.lf 12301183 12301183) (.lf 13349889 13760853)) (.spT (.lf 12292072 12292072) (.lf 13336839 13754329))) (.lf 18639708 18639708))) (.spC (.spT (.lf 23728795 23728795) (.lf 25821758 26647420)) (.spT (.lf 23714175 23714175) (.lf 25809162 26647420))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12282987 12282987) (.lf 13332025 13743364)) (.spT (.lf 12273929 12273929) (.lf 13325521 13736860))) (.lf 18623584 18623584)) (.spT (.spC (.spT (.lf 12264895 12264895) (.lf 13320529 13730700)) (.spT (.lf 12255888 12255888) (.lf 13307558 13717730))) (.lf 18607578 18607578))) (.spC (.spT (.lf 23699687 23699687) (.lf 25796566 26621990)) (.spT (.lf 23685330 23685330) (.lf 25783988 26609412)))) (.spT (.spC (.spT (.spC (.spT (.lf 12246906 12246906) (.lf 13301035 13703929)) (.spT (.lf 12237950 12237950) (.lf 13288084 13697454))) (.lf 18591690 18591690)) (.spT (.spC (.spT (.lf 12229019 12229019) (.lf 13275082 13691000)) (.spT (.lf 12220113 12220113) (.lf 13275082 13684531))) (.lf 18575918 18575918))) (.spC (.spT (.lf 23671101 23671101) (.lf 25774286 26601904)) (.spT (.lf 23657001 23657001) (.lf 25761707 26589325)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221941412180364985758965039104, 0, true⟩) (by decide +kernel) c4_B0d_sub_122_p0 c4_B0d_sub_122_p1) c4_B0d_sub_122_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222018783432820322026146234368, 0, true⟩) (by decide +kernel) c4_B0d_sub_122_p3 c4_B0d_sub_122_p4) c4_B0d_sub_122_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222096154685275658293327429632, 0, true⟩) (by decide +kernel) c4_B0d_sub_122_p6 c4_B0d_sub_122_p7) c4_B0d_sub_122_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222173525937730994560508624896, 0, true⟩) (by decide +kernel) c4_B0d_sub_122_p9 c4_B0d_sub_122_p10) c4_B0d_sub_122_p11)))

private theorem c4_B0d_sub_123_p0 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222250897190186330827689820160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12211233 12211233) (.lf 13260515 13676743)) (.spT (.lf 12202378 12202378) (.lf 13254053 13663819))) (.lf 18560261 18560261)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_123_p1 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423222250897190186330827689820160, 0, true⟩ ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12193547 12193547) (.lf 13247565 13656172)) (.spT (.lf 12184742 12184742) (.lf 13241109 13643260))) (.lf 18544720 18544720)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_123_p2 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23643029 23643029) (.lf 25749128 26576480)) (.spT (.lf 23629182 23629182) (.lf 25736568 26551359))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_123_p3 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩ ⟨6277101735386680763835789423222328268442641667094871015424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12175961 12175961) (.lf 13232872 13634061)) (.spT (.lf 12167205 12167205) (.lf 13219974 13627612))) (.lf 18529292 18529292)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_123_p4 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423222328268442641667094871015424, 0, true⟩ ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12158474 12158474) (.lf 13213526 13621242)) (.spT (.lf 12149768 12149768) (.lf 13207083 13608357))) (.lf 18513978 18513978)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_123_p5 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩ ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23615462 23615462) (.lf 25723995 26543879)) (.spT (.lf 23601866 23601866) (.lf 25711446 26531331))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_123_p6 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423222405639695097003362052210688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12141085 12141085) (.lf 13200600 13600970)) (.spT (.lf 12132428 12132428) (.lf 13194164 13594534))) (.lf 18498776 18498776)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_123_p7 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423222405639695097003362052210688, 0, true⟩ ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12123794 12123794) (.lf 13181291 13581740)) (.spT (.lf 12115185 12115185) (.lf 13174861 13575310))) (.lf 18483686 18483686)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_123_p8 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23588394 23588394) (.lf 25701646 26518474)) (.spT (.lf 23575045 23575045) (.lf 25689097 26505924))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_123_p9 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩ ⟨6277101735386680763835789423222483010947552339629233405952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12106600 12106600) (.lf 13168419 13569183)) (.spT (.lf 12098038 12098038) (.lf 13155572 13556336))) (.lf 18468706 18468706)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_123_p10 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423222483010947552339629233405952, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12089501 12089501) (.lf 13155565 13549990)) (.spT (.lf 12080988 12080988) (.lf 13142731 13537156))) (.lf 18453837 18453837)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_123_p11 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23561819 23561819) (.lf 25676547 26493120)) (.spT (.lf 23548713 23548713) (.lf 25664016 26468057))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_123 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12211233 12211233) (.lf 13260515 13676743)) (.spT (.lf 12202378 12202378) (.lf 13254053 13663819))) (.lf 18560261 18560261)) (.spT (.spC (.spT (.lf 12193547 12193547) (.lf 13247565 13656172)) (.spT (.lf 12184742 12184742) (.lf 13241109 13643260))) (.lf 18544720 18544720))) (.spC (.spT (.lf 23643029 23643029) (.lf 25749128 26576480)) (.spT (.lf 23629182 23629182) (.lf 25736568 26551359)))) (.spT (.spC (.spT (.spC (.spT (.lf 12175961 12175961) (.lf 13232872 13634061)) (.spT (.lf 12167205 12167205) (.lf 13219974 13627612))) (.lf 18529292 18529292)) (.spT (.spC (.spT (.lf 12158474 12158474) (.lf 13213526 13621242)) (.spT (.lf 12149768 12149768) (.lf 13207083 13608357))) (.lf 18513978 18513978))) (.spC (.spT (.lf 23615462 23615462) (.lf 25723995 26543879)) (.spT (.lf 23601866 23601866) (.lf 25711446 26531331))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12141085 12141085) (.lf 13200600 13600970)) (.spT (.lf 12132428 12132428) (.lf 13194164 13594534))) (.lf 18498776 18498776)) (.spT (.spC (.spT (.lf 12123794 12123794) (.lf 13181291 13581740)) (.spT (.lf 12115185 12115185) (.lf 13174861 13575310))) (.lf 18483686 18483686))) (.spC (.spT (.lf 23588394 23588394) (.lf 25701646 26518474)) (.spT (.lf 23575045 23575045) (.lf 25689097 26505924)))) (.spT (.spC (.spT (.spC (.spT (.lf 12106600 12106600) (.lf 13168419 13569183)) (.spT (.lf 12098038 12098038) (.lf 13155572 13556336))) (.lf 18468706 18468706)) (.spT (.spC (.spT (.lf 12089501 12089501) (.lf 13155565 13549990)) (.spT (.lf 12080988 12080988) (.lf 13142731 13537156))) (.lf 18453837 18453837))) (.spC (.spT (.lf 23561819 23561819) (.lf 25676547 26493120)) (.spT (.lf 23548713 23548713) (.lf 25664016 26468057)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222250897190186330827689820160, 0, true⟩) (by decide +kernel) c4_B0d_sub_123_p0 c4_B0d_sub_123_p1) c4_B0d_sub_123_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222328268442641667094871015424, 0, true⟩) (by decide +kernel) c4_B0d_sub_123_p3 c4_B0d_sub_123_p4) c4_B0d_sub_123_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222405639695097003362052210688, 0, true⟩) (by decide +kernel) c4_B0d_sub_123_p6 c4_B0d_sub_123_p7) c4_B0d_sub_123_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222483010947552339629233405952, 0, true⟩) (by decide +kernel) c4_B0d_sub_123_p9 c4_B0d_sub_123_p10) c4_B0d_sub_123_p11)))

private theorem c4_B0d_sub_124_p0 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39069708 39069708) (.lf 49057971 49057971)) (.spT (.lf 38987888 38987888) (.lf 48973958 48973958))) (.spC (.spT (.lf 38907813 38907813) (.lf 48891938 48891938)) (.spT (.lf 38829447 38829447) (.lf 48811865 48811865)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_124_p1 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38752752 38752752) (.lf 48733700 48733700)) (.spT (.lf 38677694 38677694) (.lf 48657401 48657401))) (.spC (.spT (.lf 38604236 38604236) (.lf 48582928 48582928)) (.spT (.lf 38532346 38532346) (.lf 48510244 48510244)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_124_p2 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38461992 38461992) (.lf 48439312 48439312)) (.spT (.lf 38393141 38393141) (.lf 48370095 48370095))) (.spC (.spT (.lf 38325762 38325762) (.lf 48302559 48302559)) (.spT (.lf 38259827 38259827) (.lf 48236669 48236669)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_124_p3 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38195305 38195305) (.lf 48172393 48172393)) (.spT (.lf 38132170 38132170) (.lf 48109698 48109698))) (.spC (.spT (.lf 38070392 38070392) (.lf 48048554 48048554)) (.spT (.lf 38009946 38009946) (.lf 47988930 47988930)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_124_p4 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37950805 37950805) (.lf 47930796 47930796)) (.spT (.lf 37892945 37892945) (.lf 47874124 47874124))) (.spC (.spT (.lf 37836340 37836340) (.lf 47818885 47818885)) (.spT (.lf 37780968 37780968) (.lf 47765054 47765054)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_124_p5 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37726804 37726804) (.lf 47712603 47712603)) (.spT (.lf 37673826 37673826) (.lf 47661506 47661506))) (.spC (.spT (.lf 37622012 37622012) (.lf 47611739 47611739)) (.spT (.lf 37571341 37571341) (.lf 47563277 47563277)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_124_p6 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37521792 37521792) (.lf 47516097 47516097)) (.spT (.lf 37473343 37473343) (.lf 47470174 47470174))) (.spC (.spT (.lf 37425976 37425976) (.lf 47425488 47425488)) (.spT (.lf 37379672 37379672) (.lf 47382016 47382016)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_124_p7 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37334410 37334410) (.lf 47339736 47339736)) (.spT (.lf 37290174 37290174) (.lf 47298628 47298628))) (.spC (.spT (.lf 37246944 37246944) (.lf 47258671 47258671)) (.spT (.lf 37204705 37204705) (.lf 47219846 47219846)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_124 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 39069708 39069708) (.lf 49057971 49057971)) (.spT (.lf 38987888 38987888) (.lf 48973958 48973958))) (.spC (.spT (.lf 38907813 38907813) (.lf 48891938 48891938)) (.spT (.lf 38829447 38829447) (.lf 48811865 48811865)))) (.spC (.spC (.spT (.lf 38752752 38752752) (.lf 48733700 48733700)) (.spT (.lf 38677694 38677694) (.lf 48657401 48657401))) (.spC (.spT (.lf 38604236 38604236) (.lf 48582928 48582928)) (.spT (.lf 38532346 38532346) (.lf 48510244 48510244))))) (.spC (.spC (.spC (.spT (.lf 38461992 38461992) (.lf 48439312 48439312)) (.spT (.lf 38393141 38393141) (.lf 48370095 48370095))) (.spC (.spT (.lf 38325762 38325762) (.lf 48302559 48302559)) (.spT (.lf 38259827 38259827) (.lf 48236669 48236669)))) (.spC (.spC (.spT (.lf 38195305 38195305) (.lf 48172393 48172393)) (.spT (.lf 38132170 38132170) (.lf 48109698 48109698))) (.spC (.spT (.lf 38070392 38070392) (.lf 48048554 48048554)) (.spT (.lf 38009946 38009946) (.lf 47988930 47988930)))))) (.spC (.spC (.spC (.spC (.spT (.lf 37950805 37950805) (.lf 47930796 47930796)) (.spT (.lf 37892945 37892945) (.lf 47874124 47874124))) (.spC (.spT (.lf 37836340 37836340) (.lf 47818885 47818885)) (.spT (.lf 37780968 37780968) (.lf 47765054 47765054)))) (.spC (.spC (.spT (.lf 37726804 37726804) (.lf 47712603 47712603)) (.spT (.lf 37673826 37673826) (.lf 47661506 47661506))) (.spC (.spT (.lf 37622012 37622012) (.lf 47611739 47611739)) (.spT (.lf 37571341 37571341) (.lf 47563277 47563277))))) (.spC (.spC (.spC (.spT (.lf 37521792 37521792) (.lf 47516097 47516097)) (.spT (.lf 37473343 37473343) (.lf 47470174 47470174))) (.spC (.spT (.lf 37425976 37425976) (.lf 47425488 47425488)) (.spT (.lf 37379672 37379672) (.lf 47382016 47382016)))) (.spC (.spC (.spT (.lf 37334410 37334410) (.lf 47339736 47339736)) (.spT (.lf 37290174 37290174) (.lf 47298628 47298628))) (.spC (.spT (.lf 37246944 37246944) (.lf 47258671 47258671)) (.spT (.lf 37204705 37204705) (.lf 47219846 47219846))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩) (by decide +kernel) c4_B0d_sub_124_p0 c4_B0d_sub_124_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩) (by decide +kernel) c4_B0d_sub_124_p2 c4_B0d_sub_124_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩) (by decide +kernel) c4_B0d_sub_124_p4 c4_B0d_sub_124_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩) (by decide +kernel) c4_B0d_sub_124_p6 c4_B0d_sub_124_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12356398 12356398) (.lf 13402164 13820400)) (.spT (.lf 12347129 12347129) (.lf 13389076 13813856))) (.lf 18688799 18688799)) (.spT (.spC (.spT (.lf 12337887 12337887) (.lf 13382536 13799592)) (.spT (.lf 12328672 12328672) (.lf 13369454 13786510))) (.lf 18672315 18672315))) (.spC (.spT (.lf 23758430 23758430) (.lf 25846987 26685502)) (.spT (.lf 23743546 23743546) (.lf 25834372 26672887)))) (.spT (.spC (.spT (.spC (.spT (.lf 12319483 12319483) (.lf 13364599 13783278)) (.spT (.lf 12310320 12310320) (.lf 13358083 13770246))) (.lf 18655952 18655952)) (.spT (.spC (.spT (.lf 12301183 12301183) (.lf 13349889 13760853)) (.spT (.lf 12292072 12292072) (.lf 13336839 13754329))) (.lf 18639708 18639708))) (.spC (.spT (.lf 23728795 23728795) (.lf 25821758 26647420)) (.spT (.lf 23714175 23714175) (.lf 25809162 26647420))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12282987 12282987) (.lf 13332025 13743364)) (.spT (.lf 12273929 12273929) (.lf 13325521 13736860))) (.lf 18623584 18623584)) (.spT (.spC (.spT (.lf 12264895 12264895) (.lf 13320529 13730700)) (.spT (.lf 12255888 12255888) (.lf 13307558 13717730))) (.lf 18607578 18607578))) (.spC (.spT (.lf 23699687 23699687) (.lf 25796566 26621990)) (.spT (.lf 23685330 23685330) (.lf 25783988 26609412)))) (.spT (.spC (.spT (.spC (.spT (.lf 12246906 12246906) (.lf 13301035 13703929)) (.spT (.lf 12237950 12237950) (.lf 13288084 13697454))) (.lf 18591690 18591690)) (.spT (.spC (.spT (.lf 12229019 12229019) (.lf 13275082 13691000)) (.spT (.lf 12220113 12220113) (.lf 13275082 13684531))) (.lf 18575918 18575918))) (.spC (.spT (.lf 23671101 23671101) (.lf 25774286 26601904)) (.spT (.lf 23657001 23657001) (.lf 25761707 26589325)))))) = true) ∧
    (evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12211233 12211233) (.lf 13260515 13676743)) (.spT (.lf 12202378 12202378) (.lf 13254053 13663819))) (.lf 18560261 18560261)) (.spT (.spC (.spT (.lf 12193547 12193547) (.lf 13247565 13656172)) (.spT (.lf 12184742 12184742) (.lf 13241109 13643260))) (.lf 18544720 18544720))) (.spC (.spT (.lf 23643029 23643029) (.lf 25749128 26576480)) (.spT (.lf 23629182 23629182) (.lf 25736568 26551359)))) (.spT (.spC (.spT (.spC (.spT (.lf 12175961 12175961) (.lf 13232872 13634061)) (.spT (.lf 12167205 12167205) (.lf 13219974 13627612))) (.lf 18529292 18529292)) (.spT (.spC (.spT (.lf 12158474 12158474) (.lf 13213526 13621242)) (.spT (.lf 12149768 12149768) (.lf 13207083 13608357))) (.lf 18513978 18513978))) (.spC (.spT (.lf 23615462 23615462) (.lf 25723995 26543879)) (.spT (.lf 23601866 23601866) (.lf 25711446 26531331))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12141085 12141085) (.lf 13200600 13600970)) (.spT (.lf 12132428 12132428) (.lf 13194164 13594534))) (.lf 18498776 18498776)) (.spT (.spC (.spT (.lf 12123794 12123794) (.lf 13181291 13581740)) (.spT (.lf 12115185 12115185) (.lf 13174861 13575310))) (.lf 18483686 18483686))) (.spC (.spT (.lf 23588394 23588394) (.lf 25701646 26518474)) (.spT (.lf 23575045 23575045) (.lf 25689097 26505924)))) (.spT (.spC (.spT (.spC (.spT (.lf 12106600 12106600) (.lf 13168419 13569183)) (.spT (.lf 12098038 12098038) (.lf 13155572 13556336))) (.lf 18468706 18468706)) (.spT (.spC (.spT (.lf 12089501 12089501) (.lf 13155565 13549990)) (.spT (.lf 12080988 12080988) (.lf 13142731 13537156))) (.lf 18453837 18453837))) (.spC (.spT (.lf 23561819 23561819) (.lf 25676547 26493120)) (.spT (.lf 23548713 23548713) (.lf 25664016 26468057)))))) = true) ∧
    (evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 39069708 39069708) (.lf 49057971 49057971)) (.spT (.lf 38987888 38987888) (.lf 48973958 48973958))) (.spC (.spT (.lf 38907813 38907813) (.lf 48891938 48891938)) (.spT (.lf 38829447 38829447) (.lf 48811865 48811865)))) (.spC (.spC (.spT (.lf 38752752 38752752) (.lf 48733700 48733700)) (.spT (.lf 38677694 38677694) (.lf 48657401 48657401))) (.spC (.spT (.lf 38604236 38604236) (.lf 48582928 48582928)) (.spT (.lf 38532346 38532346) (.lf 48510244 48510244))))) (.spC (.spC (.spC (.spT (.lf 38461992 38461992) (.lf 48439312 48439312)) (.spT (.lf 38393141 38393141) (.lf 48370095 48370095))) (.spC (.spT (.lf 38325762 38325762) (.lf 48302559 48302559)) (.spT (.lf 38259827 38259827) (.lf 48236669 48236669)))) (.spC (.spC (.spT (.lf 38195305 38195305) (.lf 48172393 48172393)) (.spT (.lf 38132170 38132170) (.lf 48109698 48109698))) (.spC (.spT (.lf 38070392 38070392) (.lf 48048554 48048554)) (.spT (.lf 38009946 38009946) (.lf 47988930 47988930)))))) (.spC (.spC (.spC (.spC (.spT (.lf 37950805 37950805) (.lf 47930796 47930796)) (.spT (.lf 37892945 37892945) (.lf 47874124 47874124))) (.spC (.spT (.lf 37836340 37836340) (.lf 47818885 47818885)) (.spT (.lf 37780968 37780968) (.lf 47765054 47765054)))) (.spC (.spC (.spT (.lf 37726804 37726804) (.lf 47712603 47712603)) (.spT (.lf 37673826 37673826) (.lf 47661506 47661506))) (.spC (.spT (.lf 37622012 37622012) (.lf 47611739 47611739)) (.spT (.lf 37571341 37571341) (.lf 47563277 47563277))))) (.spC (.spC (.spC (.spT (.lf 37521792 37521792) (.lf 47516097 47516097)) (.spT (.lf 37473343 37473343) (.lf 47470174 47470174))) (.spC (.spT (.lf 37425976 37425976) (.lf 47425488 47425488)) (.spT (.lf 37379672 37379672) (.lf 47382016 47382016)))) (.spC (.spC (.spT (.lf 37334410 37334410) (.lf 47339736 47339736)) (.spT (.lf 37290174 37290174) (.lf 47298628 47298628))) (.spC (.spT (.lf 37246944 37246944) (.lf 47258671 47258671)) (.spT (.lf 37204705 37204705) (.lf 47219846 47219846))))))) = true) :=
  ⟨c4_B0d_sub_122, c4_B0d_sub_123, c4_B0d_sub_124⟩

-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2b_P06_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:08:51.123938+00:00
-- url     : https://prove2.me/submissions/06c6bdbd-f84c-4f28-8b33-dc72a164a114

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
import Definitions.hex_d1.hex_bf.Def_YuHalf_Cert_Data_C4_B2b_Base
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

private theorem c4_B2b_sub_131_p0 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41390649 41390649) (.lf 45818827 46618610)) (.spT (.lf 41359427 41359427) (.lf 45796455 46573865))) (.spC (.spT (.lf 41329265 41329265) (.lf 45774126 46529186)) (.spT (.lf 41300156 41300156) (.lf 45751775 46484485)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_131_p1 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41272097 41272097) (.lf 45729457 46439871)) (.spT (.lf 41245082 41245082) (.lf 45729457 46395213))) (.spC (.spT (.lf 41219106 41219106) (.lf 45707139 46350588)) (.spT (.lf 41194165 41194165) (.lf 45684821 46305952)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_131_p2 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41170256 41170256) (.lf 45684821 46283678)) (.spT (.lf 41147372 41147372) (.lf 45662514 46239063))) (.spC (.spT (.lf 41125512 41125512) (.lf 45662514 46194471)) (.spT (.lf 41104670 41104670) (.lf 45640229 46172186)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_131_p3 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41084844 41084844) (.lf 45640229 46127615)) (.spT (.lf 41066029 41066029) (.lf 45617955 46083067))) (.spC (.spT (.lf 41048224 41048224) (.lf 45617955 46060792)) (.spT (.lf 41031424 41031424) (.lf 45617955 46038518)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_131_p4 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41015627 41015627) (.lf 45595702 45993860)) (.spT (.lf 41000830 41000830) (.lf 45595702 45971586))) (.spC (.spT (.lf 40987031 40987031) (.lf 45595713 45949333)) (.spT (.lf 40974227 40974227) (.lf 45595713 45904806)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_131_p5 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40962417 40962417) (.lf 45595713 45882542)) (.spT (.lf 40951597 40951597) (.lf 45595713 45860279))) (.spC (.spT (.lf 40941767 40941767) (.lf 45595713 45838015)) (.spT (.lf 40932925 40932925) (.lf 45595713 45815752)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_131_p6 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40925069 40925069) (.lf 45595680 45793521)) (.spT (.lf 40918197 40918197) (.lf 45617955 45771246))) (.spC (.spT (.lf 40912310 40912310) (.lf 45617955 45748972)) (.spT (.lf 40907405 40907405) (.lf 45617955 45726698)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_131_p7 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40903483 40903483) (.lf 45640240 45726676)) (.spT (.lf 40900541 40900541) (.lf 45640240 45704391))) (.spC (.spT (.lf 40898580 40898580) (.lf 45662525 45704401)) (.spT (.lf 40897600 40897600) (.lf 45662525 45682105)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_131 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 41390649 41390649) (.lf 45818827 46618610)) (.spT (.lf 41359427 41359427) (.lf 45796455 46573865))) (.spC (.spT (.lf 41329265 41329265) (.lf 45774126 46529186)) (.spT (.lf 41300156 41300156) (.lf 45751775 46484485)))) (.spC (.spC (.spT (.lf 41272097 41272097) (.lf 45729457 46439871)) (.spT (.lf 41245082 41245082) (.lf 45729457 46395213))) (.spC (.spT (.lf 41219106 41219106) (.lf 45707139 46350588)) (.spT (.lf 41194165 41194165) (.lf 45684821 46305952))))) (.spC (.spC (.spC (.spT (.lf 41170256 41170256) (.lf 45684821 46283678)) (.spT (.lf 41147372 41147372) (.lf 45662514 46239063))) (.spC (.spT (.lf 41125512 41125512) (.lf 45662514 46194471)) (.spT (.lf 41104670 41104670) (.lf 45640229 46172186)))) (.spC (.spC (.spT (.lf 41084844 41084844) (.lf 45640229 46127615)) (.spT (.lf 41066029 41066029) (.lf 45617955 46083067))) (.spC (.spT (.lf 41048224 41048224) (.lf 45617955 46060792)) (.spT (.lf 41031424 41031424) (.lf 45617955 46038518)))))) (.spC (.spC (.spC (.spC (.spT (.lf 41015627 41015627) (.lf 45595702 45993860)) (.spT (.lf 41000830 41000830) (.lf 45595702 45971586))) (.spC (.spT (.lf 40987031 40987031) (.lf 45595713 45949333)) (.spT (.lf 40974227 40974227) (.lf 45595713 45904806)))) (.spC (.spC (.spT (.lf 40962417 40962417) (.lf 45595713 45882542)) (.spT (.lf 40951597 40951597) (.lf 45595713 45860279))) (.spC (.spT (.lf 40941767 40941767) (.lf 45595713 45838015)) (.spT (.lf 40932925 40932925) (.lf 45595713 45815752))))) (.spC (.spC (.spC (.spT (.lf 40925069 40925069) (.lf 45595680 45793521)) (.spT (.lf 40918197 40918197) (.lf 45617955 45771246))) (.spC (.spT (.lf 40912310 40912310) (.lf 45617955 45748972)) (.spT (.lf 40907405 40907405) (.lf 45617955 45726698)))) (.spC (.spC (.spT (.lf 40903483 40903483) (.lf 45640240 45726676)) (.spT (.lf 40900541 40900541) (.lf 45640240 45704391))) (.spC (.spT (.lf 40898580 40898580) (.lf 45662525 45704401)) (.spT (.lf 40897600 40897600) (.lf 45662525 45682105))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩) (by decide +kernel) c4_B2b_sub_131_p0 c4_B2b_sub_131_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩) (by decide +kernel) c4_B2b_sub_131_p2 c4_B2b_sub_131_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩) (by decide +kernel) c4_B2b_sub_131_p4 c4_B2b_sub_131_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩) (by decide +kernel) c4_B2b_sub_131_p6 c4_B2b_sub_131_p7)))

private theorem c4_B2b_sub_132_p0 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 71186313 71186313) (.lf 79860451 82828442)) (.spT (.lf 70961271 70961271) (.lf 79704626 82516792))) (.spC (.spT (.lf 70745059 70745059) (.lf 79471268 82205825)) (.spT (.lf 70537507 70537507) (.lf 79316202 81973226)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_132_p1 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 70338454 70338454) (.lf 79123572 81665198)) (.spT (.lf 70147744 70147744) (.lf 78969110 81394888))) (.spC (.spT (.lf 69965233 69965233) (.lf 78776783 81163909)) (.spT (.lf 69790782 69790782) (.lf 78623072 80894915)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_132_p2 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 69624259 69624259) (.lf 78507473 80664470)) (.spT (.lf 69465541 69465541) (.lf 78392640 80434804))) (.spC (.spT (.lf 69314511 69314511) (.lf 78239529 80167047)) (.spT (.lf 69171058 69171058) (.lf 78125032 79976219)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_132_p3 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 69035078 69035078) (.lf 78011204 79748562)) (.spT (.lf 68906473 68906473) (.lf 77935095 79596345))) (.spC (.spT (.lf 68785151 68785151) (.lf 77821007 79368242)) (.spT (.lf 68671025 68671025) (.lf 77745047 79216322)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_132_p4 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 68564015 68564015) (.lf 77676316 79072323)) (.spT (.lf 68464046 68464046) (.lf 77600497 78882777))) (.spC (.spT (.lf 68371048 68371048) (.lf 77524752 78731361)) (.spT (.lf 68284955 68284955) (.lf 77486917 78580019)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_132_p5 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 68205710 68205710) (.lf 77449119 78466513)) (.spT (.lf 68133256 68133256) (.lf 77411320 78353117))) (.spC (.spT (.lf 68067545 68067545) (.lf 77373522 78201905)) (.spT (.lf 68008531 68008531) (.lf 77335741 78088565)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_132_p6 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 67956174 67956174) (.lf 77335797 78012857)) (.spT (.lf 67910439 67910439) (.lf 77335797 77899572))) (.spC (.spT (.lf 67871294 67871294) (.lf 77335797 77824049)) (.spT (.lf 67838714 67838714) (.lf 77335797 77710764)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_132_p7 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 67812676 67812676) (.lf 77335723 77635314)) (.spT (.lf 67793163 67793163) (.lf 77373485 77597553))) (.spC (.spT (.lf 67780162 67780162) (.lf 77411320 77521919)) (.spT (.lf 67773663 67773663) (.lf 77449119 77484120)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_132 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 71186313 71186313) (.lf 79860451 82828442)) (.spT (.lf 70961271 70961271) (.lf 79704626 82516792))) (.spC (.spT (.lf 70745059 70745059) (.lf 79471268 82205825)) (.spT (.lf 70537507 70537507) (.lf 79316202 81973226)))) (.spC (.spC (.spT (.lf 70338454 70338454) (.lf 79123572 81665198)) (.spT (.lf 70147744 70147744) (.lf 78969110 81394888))) (.spC (.spT (.lf 69965233 69965233) (.lf 78776783 81163909)) (.spT (.lf 69790782 69790782) (.lf 78623072 80894915))))) (.spC (.spC (.spC (.spT (.lf 69624259 69624259) (.lf 78507473 80664470)) (.spT (.lf 69465541 69465541) (.lf 78392640 80434804))) (.spC (.spT (.lf 69314511 69314511) (.lf 78239529 80167047)) (.spT (.lf 69171058 69171058) (.lf 78125032 79976219)))) (.spC (.spC (.spT (.lf 69035078 69035078) (.lf 78011204 79748562)) (.spT (.lf 68906473 68906473) (.lf 77935095 79596345))) (.spC (.spT (.lf 68785151 68785151) (.lf 77821007 79368242)) (.spT (.lf 68671025 68671025) (.lf 77745047 79216322)))))) (.spC (.spC (.spC (.spC (.spT (.lf 68564015 68564015) (.lf 77676316 79072323)) (.spT (.lf 68464046 68464046) (.lf 77600497 78882777))) (.spC (.spT (.lf 68371048 68371048) (.lf 77524752 78731361)) (.spT (.lf 68284955 68284955) (.lf 77486917 78580019)))) (.spC (.spC (.spT (.lf 68205710 68205710) (.lf 77449119 78466513)) (.spT (.lf 68133256 68133256) (.lf 77411320 78353117))) (.spC (.spT (.lf 68067545 68067545) (.lf 77373522 78201905)) (.spT (.lf 68008531 68008531) (.lf 77335741 78088565))))) (.spC (.spC (.spC (.spT (.lf 67956174 67956174) (.lf 77335797 78012857)) (.spT (.lf 67910439 67910439) (.lf 77335797 77899572))) (.spC (.spT (.lf 67871294 67871294) (.lf 77335797 77824049)) (.spT (.lf 67838714 67838714) (.lf 77335797 77710764)))) (.spC (.spC (.spT (.lf 67812676 67812676) (.lf 77335723 77635314)) (.spT (.lf 67793163 67793163) (.lf 77373485 77597553))) (.spC (.spT (.lf 67780162 67780162) (.lf 77411320 77521919)) (.spT (.lf 67773663 67773663) (.lf 77449119 77484120))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) c4_B2b_sub_132_p0 c4_B2b_sub_132_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) c4_B2b_sub_132_p2 c4_B2b_sub_132_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) c4_B2b_sub_132_p4 c4_B2b_sub_132_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) c4_B2b_sub_132_p6 c4_B2b_sub_132_p7)))

private theorem c4_B2b_sub_133_p0 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 123380371 127924956) (.lf 172534795 172534795)) (.spT (.lf 122497498 126905557) (.lf 171484949 171484949))) (.spC (.spT (.lf 122021780 126011941) (.lf 143621037 148452728)) (.spT (.lf 121546061 125398975) (.lf 143061111 147472858)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_133_p1 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 121070327 124647494) (.lf 142501167 146634979)) (.spT (.lf 120993483 124155202) (.lf 142084090 145800826))) (.spC (.spT (.lf 120640389 123388275) (.lf 141669448 144970730)) (.spT (.lf 120404993 122739316) (.lf 141393020 144279659)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_133_p2 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 120181127 122245209) (.lf 141130131 143745503)) (.spT (.lf 119788501 121715433) (.lf 140992443 143194751))) (.spC (.spT (.lf 122233282 122233282) (.lf 140786045 142644536)) (.spT (.lf 121997608 121997608) (.lf 140717336 142232279)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_133_p3 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 121809830 121809830) (.lf 140648693 141820020)) (.spT (.lf 121669438 121669438) (.lf 140648693 141476807))) (.spC (.spT (.lf 121576053 121576053) (.lf 140717336 141202304)) (.spT (.lf 121529423 121529423) (.lf 140854755 140996175)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_133 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 123380371 127924956) (.lf 172534795 172534795)) (.spT (.lf 122497498 126905557) (.lf 171484949 171484949))) (.spC (.spT (.lf 122021780 126011941) (.lf 143621037 148452728)) (.spT (.lf 121546061 125398975) (.lf 143061111 147472858)))) (.spC (.spC (.spT (.lf 121070327 124647494) (.lf 142501167 146634979)) (.spT (.lf 120993483 124155202) (.lf 142084090 145800826))) (.spC (.spT (.lf 120640389 123388275) (.lf 141669448 144970730)) (.spT (.lf 120404993 122739316) (.lf 141393020 144279659))))) (.spC (.spC (.spC (.spT (.lf 120181127 122245209) (.lf 141130131 143745503)) (.spT (.lf 119788501 121715433) (.lf 140992443 143194751))) (.spC (.spT (.lf 122233282 122233282) (.lf 140786045 142644536)) (.spT (.lf 121997608 121997608) (.lf 140717336 142232279)))) (.spC (.spC (.spT (.lf 121809830 121809830) (.lf 140648693 141820020)) (.spT (.lf 121669438 121669438) (.lf 140648693 141476807))) (.spC (.spT (.lf 121576053 121576053) (.lf 140717336 141202304)) (.spT (.lf 121529423 121529423) (.lf 140854755 140996175)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) c4_B2b_sub_133_p0 c4_B2b_sub_133_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) c4_B2b_sub_133_p2 c4_B2b_sub_133_p3))

private theorem c4_B2b_sub_134_p0 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 230788777 239952018) (.spT (.lf 216304832 216304832) (.lf 230112638 239050499))) (.lf 329339326 329339326)) (.spT (.spC (.lf 228770216 236623054) (.spT (.lf 213967857 213967857) (.lf 228323399 235952829))) (.lf 325636521 325636521))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_134_p1 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 227430606 234233573) (.spT (.lf 212022944 212022944) (.lf 226986406 233123072))) (.lf 322538914 322538914)) (.spT (.spC (.lf 226103190 231863480) (.lf 225661582 230980264)) (.lf 320009490 320009490))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_134_p2 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 225352320 229430547) (.lf 225132249 228990406)) (.lf 318018974 318018974)) (.spT (.spC (.lf 224912822 227951058) (.lf 224693181 227292134)) (.lf 316544918 316544918))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_134_p3 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.lf 224392298 226521016) (.lf 315571032 315571032)) (.spT (.lf 225022697 225329585) (.lf 315086704 315086704))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_134 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 230788777 239952018) (.spT (.lf 216304832 216304832) (.lf 230112638 239050499))) (.lf 329339326 329339326)) (.spT (.spC (.lf 228770216 236623054) (.spT (.lf 213967857 213967857) (.lf 228323399 235952829))) (.lf 325636521 325636521))) (.spC (.spT (.spC (.lf 227430606 234233573) (.spT (.lf 212022944 212022944) (.lf 226986406 233123072))) (.lf 322538914 322538914)) (.spT (.spC (.lf 226103190 231863480) (.lf 225661582 230980264)) (.lf 320009490 320009490)))) (.spC (.spC (.spT (.spC (.lf 225352320 229430547) (.lf 225132249 228990406)) (.lf 318018974 318018974)) (.spT (.spC (.lf 224912822 227951058) (.lf 224693181 227292134)) (.lf 316544918 316544918))) (.spC (.spT (.lf 224392298 226521016) (.lf 315571032 315571032)) (.spT (.lf 225022697 225329585) (.lf 315086704 315086704))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) c4_B2b_sub_134_p0 c4_B2b_sub_134_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) c4_B2b_sub_134_p2 c4_B2b_sub_134_p3))

private theorem c4_B2b_sub_135_p0 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 400605863 418831527) (.lf 443002596 463823978)) (.spT (.lf 397945990 413169062) (.lf 439112817 456908815))) (.lf 606485360 635070293)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_135_p1 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 395728530 408187294) (.lf 436665964 451683318)) (.spT (.lf 393803780 404150298) (.lf 434542102 446586050))) (.lf 599849666 620248787)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_135_p2 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 391828398 400065253) (.lf 433296198 442379335)) (.spT (.lf 391064600 396769209) (.lf 432451566 439000807))) (.lf 597386582 609225576)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_135_p3 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 391255549 394340889) (.lf 432662724 436593109)) (.spT (.lf 391828398 393013728) (.lf 433296198 434481529))) (.lf 597386582 600683493)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_135 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 400605863 418831527) (.lf 443002596 463823978)) (.spT (.lf 397945990 413169062) (.lf 439112817 456908815))) (.lf 606485360 635070293)) (.spT (.spC (.spT (.lf 395728530 408187294) (.lf 436665964 451683318)) (.spT (.lf 393803780 404150298) (.lf 434542102 446586050))) (.lf 599849666 620248787))) (.spC (.spT (.spC (.spT (.lf 391828398 400065253) (.lf 433296198 442379335)) (.spT (.lf 391064600 396769209) (.lf 432451566 439000807))) (.lf 597386582 609225576)) (.spT (.spC (.spT (.lf 391255549 394340889) (.lf 432662724 436593109)) (.spT (.lf 391828398 393013728) (.lf 433296198 434481529))) (.lf 597386582 600683493)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) c4_B2b_sub_135_p0 c4_B2b_sub_135_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) c4_B2b_sub_135_p2 c4_B2b_sub_135_p3))

private theorem c4_B2b_sub_136_p0 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 769208929 811282401) (.lf 848782267 897486850)) (.spT (.lf 760099199 789045645) (.lf 840541662 874413157))) (.lf 1148557147 1215757309)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_136_p1 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 756501869 773813665) (.lf 835661180 855421202)) (.spT (.lf 757164631 763433058) (.lf 837296525 843564952))) (.lf 1143529976 1165061621)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_136 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 769208929 811282401) (.lf 848782267 897486850)) (.spT (.lf 760099199 789045645) (.lf 840541662 874413157))) (.lf 1148557147 1215757309)) (.spT (.spC (.spT (.lf 756501869 773813665) (.lf 835661180 855421202)) (.spT (.lf 757164631 763433058) (.lf 837296525 843564952))) (.lf 1143529976 1165061621))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) c4_B2b_sub_136_p0 c4_B2b_sub_136_p1)

private theorem c4_B2b_sub_137_p0 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩
      (.spC (.spT (.lf 1443530950 1534847094) (.lf 1714964121 1837124943)) (.spT (.lf 1437362015 1467288847) (.lf 1714964121 1754144357))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_137_p1 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spC (.spT (.lf 1965887577 2125830932) (.spC (.lf 2204485966 2397058160) (.lf 2204485966 2397058160))) (.spT (.lf 1973446751 2025171520) (.lf 2217309849 2277231697))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_137 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1443530950 1534847094) (.lf 1714964121 1837124943)) (.spT (.lf 1437362015 1467288847) (.lf 1714964121 1754144357))) (.spC (.spT (.lf 1965887577 2125830932) (.spC (.lf 2204485966 2397058160) (.lf 2204485966 2397058160))) (.spT (.lf 1973446751 2025171520) (.lf 2217309849 2277231697)))) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩) (by decide +kernel) c4_B2b_sub_137_p0 c4_B2b_sub_137_p1)

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 41390649 41390649) (.lf 45818827 46618610)) (.spT (.lf 41359427 41359427) (.lf 45796455 46573865))) (.spC (.spT (.lf 41329265 41329265) (.lf 45774126 46529186)) (.spT (.lf 41300156 41300156) (.lf 45751775 46484485)))) (.spC (.spC (.spT (.lf 41272097 41272097) (.lf 45729457 46439871)) (.spT (.lf 41245082 41245082) (.lf 45729457 46395213))) (.spC (.spT (.lf 41219106 41219106) (.lf 45707139 46350588)) (.spT (.lf 41194165 41194165) (.lf 45684821 46305952))))) (.spC (.spC (.spC (.spT (.lf 41170256 41170256) (.lf 45684821 46283678)) (.spT (.lf 41147372 41147372) (.lf 45662514 46239063))) (.spC (.spT (.lf 41125512 41125512) (.lf 45662514 46194471)) (.spT (.lf 41104670 41104670) (.lf 45640229 46172186)))) (.spC (.spC (.spT (.lf 41084844 41084844) (.lf 45640229 46127615)) (.spT (.lf 41066029 41066029) (.lf 45617955 46083067))) (.spC (.spT (.lf 41048224 41048224) (.lf 45617955 46060792)) (.spT (.lf 41031424 41031424) (.lf 45617955 46038518)))))) (.spC (.spC (.spC (.spC (.spT (.lf 41015627 41015627) (.lf 45595702 45993860)) (.spT (.lf 41000830 41000830) (.lf 45595702 45971586))) (.spC (.spT (.lf 40987031 40987031) (.lf 45595713 45949333)) (.spT (.lf 40974227 40974227) (.lf 45595713 45904806)))) (.spC (.spC (.spT (.lf 40962417 40962417) (.lf 45595713 45882542)) (.spT (.lf 40951597 40951597) (.lf 45595713 45860279))) (.spC (.spT (.lf 40941767 40941767) (.lf 45595713 45838015)) (.spT (.lf 40932925 40932925) (.lf 45595713 45815752))))) (.spC (.spC (.spC (.spT (.lf 40925069 40925069) (.lf 45595680 45793521)) (.spT (.lf 40918197 40918197) (.lf 45617955 45771246))) (.spC (.spT (.lf 40912310 40912310) (.lf 45617955 45748972)) (.spT (.lf 40907405 40907405) (.lf 45617955 45726698)))) (.spC (.spC (.spT (.lf 40903483 40903483) (.lf 45640240 45726676)) (.spT (.lf 40900541 40900541) (.lf 45640240 45704391))) (.spC (.spT (.lf 40898580 40898580) (.lf 45662525 45704401)) (.spT (.lf 40897600 40897600) (.lf 45662525 45682105))))))) = true) ∧
    (evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 71186313 71186313) (.lf 79860451 82828442)) (.spT (.lf 70961271 70961271) (.lf 79704626 82516792))) (.spC (.spT (.lf 70745059 70745059) (.lf 79471268 82205825)) (.spT (.lf 70537507 70537507) (.lf 79316202 81973226)))) (.spC (.spC (.spT (.lf 70338454 70338454) (.lf 79123572 81665198)) (.spT (.lf 70147744 70147744) (.lf 78969110 81394888))) (.spC (.spT (.lf 69965233 69965233) (.lf 78776783 81163909)) (.spT (.lf 69790782 69790782) (.lf 78623072 80894915))))) (.spC (.spC (.spC (.spT (.lf 69624259 69624259) (.lf 78507473 80664470)) (.spT (.lf 69465541 69465541) (.lf 78392640 80434804))) (.spC (.spT (.lf 69314511 69314511) (.lf 78239529 80167047)) (.spT (.lf 69171058 69171058) (.lf 78125032 79976219)))) (.spC (.spC (.spT (.lf 69035078 69035078) (.lf 78011204 79748562)) (.spT (.lf 68906473 68906473) (.lf 77935095 79596345))) (.spC (.spT (.lf 68785151 68785151) (.lf 77821007 79368242)) (.spT (.lf 68671025 68671025) (.lf 77745047 79216322)))))) (.spC (.spC (.spC (.spC (.spT (.lf 68564015 68564015) (.lf 77676316 79072323)) (.spT (.lf 68464046 68464046) (.lf 77600497 78882777))) (.spC (.spT (.lf 68371048 68371048) (.lf 77524752 78731361)) (.spT (.lf 68284955 68284955) (.lf 77486917 78580019)))) (.spC (.spC (.spT (.lf 68205710 68205710) (.lf 77449119 78466513)) (.spT (.lf 68133256 68133256) (.lf 77411320 78353117))) (.spC (.spT (.lf 68067545 68067545) (.lf 77373522 78201905)) (.spT (.lf 68008531 68008531) (.lf 77335741 78088565))))) (.spC (.spC (.spC (.spT (.lf 67956174 67956174) (.lf 77335797 78012857)) (.spT (.lf 67910439 67910439) (.lf 77335797 77899572))) (.spC (.spT (.lf 67871294 67871294) (.lf 77335797 77824049)) (.spT (.lf 67838714 67838714) (.lf 77335797 77710764)))) (.spC (.spC (.spT (.lf 67812676 67812676) (.lf 77335723 77635314)) (.spT (.lf 67793163 67793163) (.lf 77373485 77597553))) (.spC (.spT (.lf 67780162 67780162) (.lf 77411320 77521919)) (.spT (.lf 67773663 67773663) (.lf 77449119 77484120))))))) = true) ∧
    (evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 123380371 127924956) (.lf 172534795 172534795)) (.spT (.lf 122497498 126905557) (.lf 171484949 171484949))) (.spC (.spT (.lf 122021780 126011941) (.lf 143621037 148452728)) (.spT (.lf 121546061 125398975) (.lf 143061111 147472858)))) (.spC (.spC (.spT (.lf 121070327 124647494) (.lf 142501167 146634979)) (.spT (.lf 120993483 124155202) (.lf 142084090 145800826))) (.spC (.spT (.lf 120640389 123388275) (.lf 141669448 144970730)) (.spT (.lf 120404993 122739316) (.lf 141393020 144279659))))) (.spC (.spC (.spC (.spT (.lf 120181127 122245209) (.lf 141130131 143745503)) (.spT (.lf 119788501 121715433) (.lf 140992443 143194751))) (.spC (.spT (.lf 122233282 122233282) (.lf 140786045 142644536)) (.spT (.lf 121997608 121997608) (.lf 140717336 142232279)))) (.spC (.spC (.spT (.lf 121809830 121809830) (.lf 140648693 141820020)) (.spT (.lf 121669438 121669438) (.lf 140648693 141476807))) (.spC (.spT (.lf 121576053 121576053) (.lf 140717336 141202304)) (.spT (.lf 121529423 121529423) (.lf 140854755 140996175)))))) = true) ∧
    (evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 230788777 239952018) (.spT (.lf 216304832 216304832) (.lf 230112638 239050499))) (.lf 329339326 329339326)) (.spT (.spC (.lf 228770216 236623054) (.spT (.lf 213967857 213967857) (.lf 228323399 235952829))) (.lf 325636521 325636521))) (.spC (.spT (.spC (.lf 227430606 234233573) (.spT (.lf 212022944 212022944) (.lf 226986406 233123072))) (.lf 322538914 322538914)) (.spT (.spC (.lf 226103190 231863480) (.lf 225661582 230980264)) (.lf 320009490 320009490)))) (.spC (.spC (.spT (.spC (.lf 225352320 229430547) (.lf 225132249 228990406)) (.lf 318018974 318018974)) (.spT (.spC (.lf 224912822 227951058) (.lf 224693181 227292134)) (.lf 316544918 316544918))) (.spC (.spT (.lf 224392298 226521016) (.lf 315571032 315571032)) (.spT (.lf 225022697 225329585) (.lf 315086704 315086704))))) = true) ∧
    (evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 400605863 418831527) (.lf 443002596 463823978)) (.spT (.lf 397945990 413169062) (.lf 439112817 456908815))) (.lf 606485360 635070293)) (.spT (.spC (.spT (.lf 395728530 408187294) (.lf 436665964 451683318)) (.spT (.lf 393803780 404150298) (.lf 434542102 446586050))) (.lf 599849666 620248787))) (.spC (.spT (.spC (.spT (.lf 391828398 400065253) (.lf 433296198 442379335)) (.spT (.lf 391064600 396769209) (.lf 432451566 439000807))) (.lf 597386582 609225576)) (.spT (.spC (.spT (.lf 391255549 394340889) (.lf 432662724 436593109)) (.spT (.lf 391828398 393013728) (.lf 433296198 434481529))) (.lf 597386582 600683493)))) = true) ∧
    (evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 769208929 811282401) (.lf 848782267 897486850)) (.spT (.lf 760099199 789045645) (.lf 840541662 874413157))) (.lf 1148557147 1215757309)) (.spT (.spC (.spT (.lf 756501869 773813665) (.lf 835661180 855421202)) (.spT (.lf 757164631 763433058) (.lf 837296525 843564952))) (.lf 1143529976 1165061621))) = true) ∧
    (evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1443530950 1534847094) (.lf 1714964121 1837124943)) (.spT (.lf 1437362015 1467288847) (.lf 1714964121 1754144357))) (.spC (.spT (.lf 1965887577 2125830932) (.spC (.lf 2204485966 2397058160) (.lf 2204485966 2397058160))) (.spT (.lf 1973446751 2025171520) (.lf 2217309849 2277231697)))) = true) :=
  ⟨c4_B2b_sub_131, c4_B2b_sub_132, c4_B2b_sub_133, c4_B2b_sub_134, c4_B2b_sub_135, c4_B2b_sub_136, c4_B2b_sub_137⟩

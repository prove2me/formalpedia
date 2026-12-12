-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0b_P10_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:21:55.323438+00:00
-- url     : https://prove2.me/submissions/046e5bb5-9c11-4d53-8a95-96fad3f4ff12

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

private theorem c4_B0b_sub_159_p0 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 36643120 36643120) (.lf 38849440 39458927)) (.spT (.lf 36628677 36628677) (.lf 38830461 39439949))) (.lf 49229853 49229853)) (.spT (.spT (.lf 36607326 36607326) (.lf 38849449 39383105)) (.lf 49210245 49210245))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_159_p1 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩ ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 36579435 36579435) (.lf 38773627 39383254)) (.spT (.lf 36552198 36552198) (.lf 38773627 39364303))) (.lf 49182274 49182274)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_159_p2 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 36525603 36525603) (.lf 38754713 39343025)) (.spT (.lf 36499645 36499645) (.lf 38716830 39305141))) (.lf 49147615 49147615)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_159_p3 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 36474313 36474313) (.lf 38697962 39286366)) (.spT (.lf 36449600 36449600) (.lf 38679039 39267443))) (.lf 49115897 49115897)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_159_p4 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 36425497 36425497) (.lf 38660245 39248762)) (.spT (.lf 36401997 36401997) (.lf 38641340 39210953))) (.lf 49087046 49087046)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_159_p5 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩ ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 36379093 36379093) (.lf 38612825 39189736)) (.spT (.lf 36356776 36356776) (.lf 38593971 39170882))) (.lf 49060992 49060992)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_159_p6 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 36335040 36335040) (.lf 38575127 39152089)) (.spT (.lf 36313876 36313876) (.lf 38556282 39133245))) (.lf 49037664 49037664)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_159_p7 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 36293278 36293278) (.lf 38556300 39114520)) (.spT (.lf 36273240 36273240) (.lf 38537474 39095693))) (.lf 49016999 49016999)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_159_p8 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 36253753 36253753) (.lf 38518666 39076988)) (.spT (.lf 36234812 36234812) (.lf 38499849 39039354))) (.lf 48998933 48998933)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_159_p9 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩ ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 36216409 36216409) (.lf 38476151 39032064)) (.spT (.lf 36198539 36198539) (.lf 38476151 39032064))) (.lf 48983406 48983406)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_159_p10 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 36181195 36181195) (.lf 38457373 39013327)) (.spT (.lf 36164372 36164372) (.lf 38438595 38994549))) (.lf 48970359 48970359)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_159_p11 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 36148061 36148061) (.lf 38433617 38970865)) (.spT (.lf 36132259 36132259) (.lf 38414869 38952117))) (.lf 48959736 48959736)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_159_p12 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 36116959 36116959) (.lf 38414888 38949626)) (.spT (.lf 36102155 36102155) (.lf 38396139 38930878))) (.lf 48951485 48951485)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_159_p13 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩ ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 36087842 36087842) (.lf 38377391 38912171)) (.spT (.lf 36074015 36074015) (.lf 38377391 38912171))) (.lf 48945553 48945553)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_159_p14 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 36060667 36060667) (.lf 38358652 38893432)) (.spT (.lf 36047793 36047793) (.lf 38358652 38874693))) (.lf 48941891 48941891)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_159_p15 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 36035389 36035389) (.lf 38339932 38874753)) (.spT (.lf 36023449 36023449) (.lf 38339932 38856023))) (.lf 48940451 48940451)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_159 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 36643120 36643120) (.lf 38849440 39458927)) (.spT (.lf 36628677 36628677) (.lf 38830461 39439949))) (.lf 49229853 49229853)) (.spT (.spT (.lf 36607326 36607326) (.lf 38849449 39383105)) (.lf 49210245 49210245))) (.spT (.spC (.spT (.lf 36579435 36579435) (.lf 38773627 39383254)) (.spT (.lf 36552198 36552198) (.lf 38773627 39364303))) (.lf 49182274 49182274))) (.spC (.spT (.spC (.spT (.lf 36525603 36525603) (.lf 38754713 39343025)) (.spT (.lf 36499645 36499645) (.lf 38716830 39305141))) (.lf 49147615 49147615)) (.spT (.spC (.spT (.lf 36474313 36474313) (.lf 38697962 39286366)) (.spT (.lf 36449600 36449600) (.lf 38679039 39267443))) (.lf 49115897 49115897)))) (.spC (.spC (.spT (.spC (.spT (.lf 36425497 36425497) (.lf 38660245 39248762)) (.spT (.lf 36401997 36401997) (.lf 38641340 39210953))) (.lf 49087046 49087046)) (.spT (.spC (.spT (.lf 36379093 36379093) (.lf 38612825 39189736)) (.spT (.lf 36356776 36356776) (.lf 38593971 39170882))) (.lf 49060992 49060992))) (.spC (.spT (.spC (.spT (.lf 36335040 36335040) (.lf 38575127 39152089)) (.spT (.lf 36313876 36313876) (.lf 38556282 39133245))) (.lf 49037664 49037664)) (.spT (.spC (.spT (.lf 36293278 36293278) (.lf 38556300 39114520)) (.spT (.lf 36273240 36273240) (.lf 38537474 39095693))) (.lf 49016999 49016999))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 36253753 36253753) (.lf 38518666 39076988)) (.spT (.lf 36234812 36234812) (.lf 38499849 39039354))) (.lf 48998933 48998933)) (.spT (.spC (.spT (.lf 36216409 36216409) (.lf 38476151 39032064)) (.spT (.lf 36198539 36198539) (.lf 38476151 39032064))) (.lf 48983406 48983406))) (.spC (.spT (.spC (.spT (.lf 36181195 36181195) (.lf 38457373 39013327)) (.spT (.lf 36164372 36164372) (.lf 38438595 38994549))) (.lf 48970359 48970359)) (.spT (.spC (.spT (.lf 36148061 36148061) (.lf 38433617 38970865)) (.spT (.lf 36132259 36132259) (.lf 38414869 38952117))) (.lf 48959736 48959736)))) (.spC (.spC (.spT (.spC (.spT (.lf 36116959 36116959) (.lf 38414888 38949626)) (.spT (.lf 36102155 36102155) (.lf 38396139 38930878))) (.lf 48951485 48951485)) (.spT (.spC (.spT (.lf 36087842 36087842) (.lf 38377391 38912171)) (.spT (.lf 36074015 36074015) (.lf 38377391 38912171))) (.lf 48945553 48945553))) (.spC (.spT (.spC (.spT (.lf 36060667 36060667) (.lf 38358652 38893432)) (.spT (.lf 36047793 36047793) (.lf 38358652 38874693))) (.lf 48941891 48941891)) (.spT (.spC (.spT (.lf 36035389 36035389) (.lf 38339932 38874753)) (.spT (.lf 36023449 36023449) (.lf 38339932 38856023))) (.lf 48940451 48940451)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩) (by decide +kernel) c4_B0b_sub_159_p0 c4_B0b_sub_159_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩) (by decide +kernel) c4_B0b_sub_159_p2 c4_B0b_sub_159_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩) (by decide +kernel) c4_B0b_sub_159_p4 c4_B0b_sub_159_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩) (by decide +kernel) c4_B0b_sub_159_p6 c4_B0b_sub_159_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩) (by decide +kernel) c4_B0b_sub_159_p8 c4_B0b_sub_159_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩) (by decide +kernel) c4_B0b_sub_159_p10 c4_B0b_sub_159_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩) (by decide +kernel) c4_B0b_sub_159_p12 c4_B0b_sub_159_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩) (by decide +kernel) c4_B0b_sub_159_p14 c4_B0b_sub_159_p15))))

private theorem c4_B0b_sub_160_p0 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 36011968 36011968) (.lf 38321439 38853908)) (.spT (.lf 36000941 36000941) (.lf 38321439 38835178))) (.lf 48941186 48941186)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_160_p1 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩ ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35990364 35990364) (.lf 38311411 38825150)) (.spT (.lf 35980231 35980231) (.lf 38311411 38825150))) (.lf 48944053 48944053)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_160_p2 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35970538 35970538) (.lf 38292723 38806462)) (.spT (.lf 35961281 35961281) (.lf 38292723 38806462))) (.lf 48949010 48949010)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_160_p3 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35952454 35952454) (.lf 38292723 38806462)) (.spT (.lf 35944054 35944054) (.lf 38292723 38787773))) (.lf 48956014 48956014)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_160_p4 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35936077 35936077) (.lf 38274034 38785246)) (.spT (.lf 35928517 35928517) (.lf 38274034 38766557))) (.lf 48965027 48965027)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_160_p5 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩ ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35921371 35921371) (.lf 38274034 38766557)) (.spT (.lf 35914634 35914634) (.lf 38274034 38766557))) (.lf 48976011 48976011)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_160_p6 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35908304 35908304) (.lf 38274034 38766557)) (.spT (.lf 35902374 35902374) (.lf 38255346 38747869))) (.lf 48988928 48988928)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_160_p7 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35896843 35896843) (.lf 38255346 38747869)) (.spT (.lf 35891706 35891706) (.lf 38255346 38747869))) (.lf 49003744 49003744)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_160_p8 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35886959 35886959) (.lf 38255309 38745272)) (.spT (.lf 35882598 35882598) (.lf 38255309 38745272))) (.lf 49020425 49020425)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_160_p9 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩ ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35878621 35878621) (.lf 38263785 38740152)) (.spT (.lf 35875022 35875022) (.lf 38263785 38740152))) (.lf 49038938 49038938)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_160_p10 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35871800 35871800) (.lf 38268937 38740151)) (.spT (.lf 35868950 35868950) (.lf 38268937 38740151))) (.lf 49059250 49059250)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_160_p11 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35866469 35866469) (.lf 38263803 38734975)) (.spT (.lf 35864355 35864355) (.lf 38263803 38734975))) (.lf 49081333 49081333)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_160_p12 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35862602 35862602) (.lf 38263785 38734967)) (.spT (.lf 35861209 35861209) (.lf 38263785 38734967))) (.lf 49105156 49105156)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_160_p13 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩ ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35860172 35860172) (.lf 38263794 38734935)) (.spT (.lf 35859489 35859489) (.lf 38282478 38734935))) (.lf 49130691 49130691)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_160_p14 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35859155 35859155) (.lf 38282478 38732319)) (.spT (.lf 35859169 35859169) (.lf 38282478 38732319))) (.lf 49157911 49157911)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_160_p15 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35859527 35859527) (.lf 38282478 38732278)) (.spT (.lf 35860226 35860226) (.lf 38301179 38750979))) (.lf 49186790 49186790)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_160 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 36011968 36011968) (.lf 38321439 38853908)) (.spT (.lf 36000941 36000941) (.lf 38321439 38835178))) (.lf 48941186 48941186)) (.spT (.spC (.spT (.lf 35990364 35990364) (.lf 38311411 38825150)) (.spT (.lf 35980231 35980231) (.lf 38311411 38825150))) (.lf 48944053 48944053))) (.spC (.spT (.spC (.spT (.lf 35970538 35970538) (.lf 38292723 38806462)) (.spT (.lf 35961281 35961281) (.lf 38292723 38806462))) (.lf 48949010 48949010)) (.spT (.spC (.spT (.lf 35952454 35952454) (.lf 38292723 38806462)) (.spT (.lf 35944054 35944054) (.lf 38292723 38787773))) (.lf 48956014 48956014)))) (.spC (.spC (.spT (.spC (.spT (.lf 35936077 35936077) (.lf 38274034 38785246)) (.spT (.lf 35928517 35928517) (.lf 38274034 38766557))) (.lf 48965027 48965027)) (.spT (.spC (.spT (.lf 35921371 35921371) (.lf 38274034 38766557)) (.spT (.lf 35914634 35914634) (.lf 38274034 38766557))) (.lf 48976011 48976011))) (.spC (.spT (.spC (.spT (.lf 35908304 35908304) (.lf 38274034 38766557)) (.spT (.lf 35902374 35902374) (.lf 38255346 38747869))) (.lf 48988928 48988928)) (.spT (.spC (.spT (.lf 35896843 35896843) (.lf 38255346 38747869)) (.spT (.lf 35891706 35891706) (.lf 38255346 38747869))) (.lf 49003744 49003744))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 35886959 35886959) (.lf 38255309 38745272)) (.spT (.lf 35882598 35882598) (.lf 38255309 38745272))) (.lf 49020425 49020425)) (.spT (.spC (.spT (.lf 35878621 35878621) (.lf 38263785 38740152)) (.spT (.lf 35875022 35875022) (.lf 38263785 38740152))) (.lf 49038938 49038938))) (.spC (.spT (.spC (.spT (.lf 35871800 35871800) (.lf 38268937 38740151)) (.spT (.lf 35868950 35868950) (.lf 38268937 38740151))) (.lf 49059250 49059250)) (.spT (.spC (.spT (.lf 35866469 35866469) (.lf 38263803 38734975)) (.spT (.lf 35864355 35864355) (.lf 38263803 38734975))) (.lf 49081333 49081333)))) (.spC (.spC (.spT (.spC (.spT (.lf 35862602 35862602) (.lf 38263785 38734967)) (.spT (.lf 35861209 35861209) (.lf 38263785 38734967))) (.lf 49105156 49105156)) (.spT (.spC (.spT (.lf 35860172 35860172) (.lf 38263794 38734935)) (.spT (.lf 35859489 35859489) (.lf 38282478 38734935))) (.lf 49130691 49130691))) (.spC (.spT (.spC (.spT (.lf 35859155 35859155) (.lf 38282478 38732319)) (.spT (.lf 35859169 35859169) (.lf 38282478 38732319))) (.lf 49157911 49157911)) (.spT (.spC (.spT (.lf 35859527 35859527) (.lf 38282478 38732278)) (.spT (.lf 35860226 35860226) (.lf 38301179 38750979))) (.lf 49186790 49186790)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩) (by decide +kernel) c4_B0b_sub_160_p0 c4_B0b_sub_160_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩) (by decide +kernel) c4_B0b_sub_160_p2 c4_B0b_sub_160_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩) (by decide +kernel) c4_B0b_sub_160_p4 c4_B0b_sub_160_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩) (by decide +kernel) c4_B0b_sub_160_p6 c4_B0b_sub_160_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩) (by decide +kernel) c4_B0b_sub_160_p8 c4_B0b_sub_160_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩) (by decide +kernel) c4_B0b_sub_160_p10 c4_B0b_sub_160_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩) (by decide +kernel) c4_B0b_sub_160_p12 c4_B0b_sub_160_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩) (by decide +kernel) c4_B0b_sub_160_p14 c4_B0b_sub_160_p15))))

private theorem c4_B0b_sub_161_p0 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spC (.spT (.lf 59305033 59305033) (.lf 63744038 64904313)) (.spT (.lf 59292581 59292581) (.lf 63744038 64904313))) (.spT (.lf 59275506 59275506) (.lf 63744038 64904313))) (.spC (.lf 83770843 85444733) (.lf 83770843 85444733))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_161_p1 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59255671 59255671) (.lf 63712974 64842184)) (.spT (.lf 59239112 59239112) (.lf 63712974 64842184))) (.spC (.lf 83770843 85444733) (.lf 83770843 85444733))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_161_p2 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59225746 59225746) (.lf 63713004 64837167)) (.spT (.lf 59215495 59215495) (.lf 63713004 64837167))) (.spC (.lf 83811747 85449776) (.lf 83811747 85449776))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_161_p3 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59208286 59208286) (.lf 63713035 64805992)) (.spT (.lf 59204047 59204047) (.lf 63744130 64837087))) (.spC (.lf 83852690 85490860) (.lf 83852690 85490860))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_161_p4 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59202708 59202708) (.lf 63744130 64831959)) (.spT (.lf 59204203 59204203) (.lf 63775255 64831959))) (.spC (.lf 83934578 85537028) (.lf 83934578 85537028))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_161_p5 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59208470 59208470) (.lf 63775255 64826791)) (.spT (.lf 59215448 59215448) (.lf 63806410 64857947))) (.spC (.lf 84016585 85583245) (.lf 84016585 85583245))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_161_p6 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59225077 59225077) (.lf 63806380 64857660)) (.spT (.lf 59237301 59237301) (.lf 63837566 64888846))) (.spC (.lf 84098673 85665579) (.lf 84098673 85665579))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_161_p7 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59252067 59252067) (.lf 63879966 64914697)) (.spT (.lf 59269322 59269322) (.lf 63911127 64914697))) (.spC (.lf 84221924 85753112) (.lf 84221924 85753112))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_161 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 59305033 59305033) (.lf 63744038 64904313)) (.spT (.lf 59292581 59292581) (.lf 63744038 64904313))) (.spT (.lf 59275506 59275506) (.lf 63744038 64904313))) (.spC (.lf 83770843 85444733) (.lf 83770843 85444733))) (.spT (.spC (.spT (.lf 59255671 59255671) (.lf 63712974 64842184)) (.spT (.lf 59239112 59239112) (.lf 63712974 64842184))) (.spC (.lf 83770843 85444733) (.lf 83770843 85444733)))) (.spC (.spT (.spC (.spT (.lf 59225746 59225746) (.lf 63713004 64837167)) (.spT (.lf 59215495 59215495) (.lf 63713004 64837167))) (.spC (.lf 83811747 85449776) (.lf 83811747 85449776))) (.spT (.spC (.spT (.lf 59208286 59208286) (.lf 63713035 64805992)) (.spT (.lf 59204047 59204047) (.lf 63744130 64837087))) (.spC (.lf 83852690 85490860) (.lf 83852690 85490860))))) (.spC (.spC (.spT (.spC (.spT (.lf 59202708 59202708) (.lf 63744130 64831959)) (.spT (.lf 59204203 59204203) (.lf 63775255 64831959))) (.spC (.lf 83934578 85537028) (.lf 83934578 85537028))) (.spT (.spC (.spT (.lf 59208470 59208470) (.lf 63775255 64826791)) (.spT (.lf 59215448 59215448) (.lf 63806410 64857947))) (.spC (.lf 84016585 85583245) (.lf 84016585 85583245)))) (.spC (.spT (.spC (.spT (.lf 59225077 59225077) (.lf 63806380 64857660)) (.spT (.lf 59237301 59237301) (.lf 63837566 64888846))) (.spC (.lf 84098673 85665579) (.lf 84098673 85665579))) (.spT (.spC (.spT (.lf 59252067 59252067) (.lf 63879966 64914697)) (.spT (.lf 59269322 59269322) (.lf 63911127 64914697))) (.spC (.lf 84221924 85753112) (.lf 84221924 85753112)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩) (by decide +kernel) c4_B0b_sub_161_p0 c4_B0b_sub_161_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩) (by decide +kernel) c4_B0b_sub_161_p2 c4_B0b_sub_161_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩) (by decide +kernel) c4_B0b_sub_161_p4 c4_B0b_sub_161_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩) (by decide +kernel) c4_B0b_sub_161_p6 c4_B0b_sub_161_p7)))

private theorem c4_B0b_sub_162_p0 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59289017 59289017) (.lf 63941029 64944431)) (.spT (.lf 59311103 59311103) (.lf 63972235 64975637))) (.spC (.lf 84343576 85875357) (.lf 84343576 85875357))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_162_p1 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59335533 59335533) (.lf 64003487 65001543)) (.spT (.lf 59362265 59362265) (.lf 64034738 65032795))) (.spC (.lf 84612319 86108277) (.lf 84612319 86108277))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_162_p2 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59391253 59391253) (.lf 64097364 65074890)) (.spT (.lf 59422458 59422458) (.lf 64159959 65106188))) (.spC (.lf 84736425 86232738) (.lf 84736425 86232738))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_162_p3 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59455840 59455840) (.lf 64191318 65152221)) (.spT (.lf 59491360 59491360) (.lf 64222677 65183580))) (.spC (.lf 84902087 86362597) (.lf 84902087 86362597))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_162_p4 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59528981 59528981) (.lf 64285029 65225380)) (.spT (.lf 59568669 59568669) (.lf 64347868 65288220))) (.spC (.lf 85213504 86528756) (.lf 85213504 86528756))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_162_p5 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59610388 59610388) (.lf 64390292 65319202)) (.spT (.lf 59654106 59654106) (.lf 64453111 65382022))) (.spC (.lf 85380099 86695636) (.lf 85380099 86695636))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_162_p6 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59699792 59699792) (.lf 64516269 65439475)) (.spT (.lf 59747415 59747415) (.lf 64579243 65502448))) (.spC (.lf 85588893 86868185) (.lf 85588893 86868185))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_162_p7 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59796945 59796945) (.lf 64642401 65533649)) (.spT (.lf 59848355 59848355) (.lf 64705498 65596745))) (.spC (.lf 85756223 87035801) (.lf 85756223 87035801))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_162 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 59289017 59289017) (.lf 63941029 64944431)) (.spT (.lf 59311103 59311103) (.lf 63972235 64975637))) (.spC (.lf 84343576 85875357) (.lf 84343576 85875357))) (.spT (.spC (.spT (.lf 59335533 59335533) (.lf 64003487 65001543)) (.spT (.lf 59362265 59362265) (.lf 64034738 65032795))) (.spC (.lf 84612319 86108277) (.lf 84612319 86108277)))) (.spC (.spT (.spC (.spT (.lf 59391253 59391253) (.lf 64097364 65074890)) (.spT (.lf 59422458 59422458) (.lf 64159959 65106188))) (.spC (.lf 84736425 86232738) (.lf 84736425 86232738))) (.spT (.spC (.spT (.lf 59455840 59455840) (.lf 64191318 65152221)) (.spT (.lf 59491360 59491360) (.lf 64222677 65183580))) (.spC (.lf 84902087 86362597) (.lf 84902087 86362597))))) (.spC (.spC (.spT (.spC (.spT (.lf 59528981 59528981) (.lf 64285029 65225380)) (.spT (.lf 59568669 59568669) (.lf 64347868 65288220))) (.spC (.lf 85213504 86528756) (.lf 85213504 86528756))) (.spT (.spC (.spT (.lf 59610388 59610388) (.lf 64390292 65319202)) (.spT (.lf 59654106 59654106) (.lf 64453111 65382022))) (.spC (.lf 85380099 86695636) (.lf 85380099 86695636)))) (.spC (.spT (.spC (.spT (.lf 59699792 59699792) (.lf 64516269 65439475)) (.spT (.lf 59747415 59747415) (.lf 64579243 65502448))) (.spC (.lf 85588893 86868185) (.lf 85588893 86868185))) (.spT (.spC (.spT (.lf 59796945 59796945) (.lf 64642401 65533649)) (.spT (.lf 59848355 59848355) (.lf 64705498 65596745))) (.spC (.lf 85756223 87035801) (.lf 85756223 87035801)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩) (by decide +kernel) c4_B0b_sub_162_p0 c4_B0b_sub_162_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩) (by decide +kernel) c4_B0b_sub_162_p2 c4_B0b_sub_162_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩) (by decide +kernel) c4_B0b_sub_162_p4 c4_B0b_sub_162_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩) (by decide +kernel) c4_B0b_sub_162_p6 c4_B0b_sub_162_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 36643120 36643120) (.lf 38849440 39458927)) (.spT (.lf 36628677 36628677) (.lf 38830461 39439949))) (.lf 49229853 49229853)) (.spT (.spT (.lf 36607326 36607326) (.lf 38849449 39383105)) (.lf 49210245 49210245))) (.spT (.spC (.spT (.lf 36579435 36579435) (.lf 38773627 39383254)) (.spT (.lf 36552198 36552198) (.lf 38773627 39364303))) (.lf 49182274 49182274))) (.spC (.spT (.spC (.spT (.lf 36525603 36525603) (.lf 38754713 39343025)) (.spT (.lf 36499645 36499645) (.lf 38716830 39305141))) (.lf 49147615 49147615)) (.spT (.spC (.spT (.lf 36474313 36474313) (.lf 38697962 39286366)) (.spT (.lf 36449600 36449600) (.lf 38679039 39267443))) (.lf 49115897 49115897)))) (.spC (.spC (.spT (.spC (.spT (.lf 36425497 36425497) (.lf 38660245 39248762)) (.spT (.lf 36401997 36401997) (.lf 38641340 39210953))) (.lf 49087046 49087046)) (.spT (.spC (.spT (.lf 36379093 36379093) (.lf 38612825 39189736)) (.spT (.lf 36356776 36356776) (.lf 38593971 39170882))) (.lf 49060992 49060992))) (.spC (.spT (.spC (.spT (.lf 36335040 36335040) (.lf 38575127 39152089)) (.spT (.lf 36313876 36313876) (.lf 38556282 39133245))) (.lf 49037664 49037664)) (.spT (.spC (.spT (.lf 36293278 36293278) (.lf 38556300 39114520)) (.spT (.lf 36273240 36273240) (.lf 38537474 39095693))) (.lf 49016999 49016999))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 36253753 36253753) (.lf 38518666 39076988)) (.spT (.lf 36234812 36234812) (.lf 38499849 39039354))) (.lf 48998933 48998933)) (.spT (.spC (.spT (.lf 36216409 36216409) (.lf 38476151 39032064)) (.spT (.lf 36198539 36198539) (.lf 38476151 39032064))) (.lf 48983406 48983406))) (.spC (.spT (.spC (.spT (.lf 36181195 36181195) (.lf 38457373 39013327)) (.spT (.lf 36164372 36164372) (.lf 38438595 38994549))) (.lf 48970359 48970359)) (.spT (.spC (.spT (.lf 36148061 36148061) (.lf 38433617 38970865)) (.spT (.lf 36132259 36132259) (.lf 38414869 38952117))) (.lf 48959736 48959736)))) (.spC (.spC (.spT (.spC (.spT (.lf 36116959 36116959) (.lf 38414888 38949626)) (.spT (.lf 36102155 36102155) (.lf 38396139 38930878))) (.lf 48951485 48951485)) (.spT (.spC (.spT (.lf 36087842 36087842) (.lf 38377391 38912171)) (.spT (.lf 36074015 36074015) (.lf 38377391 38912171))) (.lf 48945553 48945553))) (.spC (.spT (.spC (.spT (.lf 36060667 36060667) (.lf 38358652 38893432)) (.spT (.lf 36047793 36047793) (.lf 38358652 38874693))) (.lf 48941891 48941891)) (.spT (.spC (.spT (.lf 36035389 36035389) (.lf 38339932 38874753)) (.spT (.lf 36023449 36023449) (.lf 38339932 38856023))) (.lf 48940451 48940451)))))) = true) ∧
    (evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 36011968 36011968) (.lf 38321439 38853908)) (.spT (.lf 36000941 36000941) (.lf 38321439 38835178))) (.lf 48941186 48941186)) (.spT (.spC (.spT (.lf 35990364 35990364) (.lf 38311411 38825150)) (.spT (.lf 35980231 35980231) (.lf 38311411 38825150))) (.lf 48944053 48944053))) (.spC (.spT (.spC (.spT (.lf 35970538 35970538) (.lf 38292723 38806462)) (.spT (.lf 35961281 35961281) (.lf 38292723 38806462))) (.lf 48949010 48949010)) (.spT (.spC (.spT (.lf 35952454 35952454) (.lf 38292723 38806462)) (.spT (.lf 35944054 35944054) (.lf 38292723 38787773))) (.lf 48956014 48956014)))) (.spC (.spC (.spT (.spC (.spT (.lf 35936077 35936077) (.lf 38274034 38785246)) (.spT (.lf 35928517 35928517) (.lf 38274034 38766557))) (.lf 48965027 48965027)) (.spT (.spC (.spT (.lf 35921371 35921371) (.lf 38274034 38766557)) (.spT (.lf 35914634 35914634) (.lf 38274034 38766557))) (.lf 48976011 48976011))) (.spC (.spT (.spC (.spT (.lf 35908304 35908304) (.lf 38274034 38766557)) (.spT (.lf 35902374 35902374) (.lf 38255346 38747869))) (.lf 48988928 48988928)) (.spT (.spC (.spT (.lf 35896843 35896843) (.lf 38255346 38747869)) (.spT (.lf 35891706 35891706) (.lf 38255346 38747869))) (.lf 49003744 49003744))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 35886959 35886959) (.lf 38255309 38745272)) (.spT (.lf 35882598 35882598) (.lf 38255309 38745272))) (.lf 49020425 49020425)) (.spT (.spC (.spT (.lf 35878621 35878621) (.lf 38263785 38740152)) (.spT (.lf 35875022 35875022) (.lf 38263785 38740152))) (.lf 49038938 49038938))) (.spC (.spT (.spC (.spT (.lf 35871800 35871800) (.lf 38268937 38740151)) (.spT (.lf 35868950 35868950) (.lf 38268937 38740151))) (.lf 49059250 49059250)) (.spT (.spC (.spT (.lf 35866469 35866469) (.lf 38263803 38734975)) (.spT (.lf 35864355 35864355) (.lf 38263803 38734975))) (.lf 49081333 49081333)))) (.spC (.spC (.spT (.spC (.spT (.lf 35862602 35862602) (.lf 38263785 38734967)) (.spT (.lf 35861209 35861209) (.lf 38263785 38734967))) (.lf 49105156 49105156)) (.spT (.spC (.spT (.lf 35860172 35860172) (.lf 38263794 38734935)) (.spT (.lf 35859489 35859489) (.lf 38282478 38734935))) (.lf 49130691 49130691))) (.spC (.spT (.spC (.spT (.lf 35859155 35859155) (.lf 38282478 38732319)) (.spT (.lf 35859169 35859169) (.lf 38282478 38732319))) (.lf 49157911 49157911)) (.spT (.spC (.spT (.lf 35859527 35859527) (.lf 38282478 38732278)) (.spT (.lf 35860226 35860226) (.lf 38301179 38750979))) (.lf 49186790 49186790)))))) = true) ∧
    (evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 59305033 59305033) (.lf 63744038 64904313)) (.spT (.lf 59292581 59292581) (.lf 63744038 64904313))) (.spT (.lf 59275506 59275506) (.lf 63744038 64904313))) (.spC (.lf 83770843 85444733) (.lf 83770843 85444733))) (.spT (.spC (.spT (.lf 59255671 59255671) (.lf 63712974 64842184)) (.spT (.lf 59239112 59239112) (.lf 63712974 64842184))) (.spC (.lf 83770843 85444733) (.lf 83770843 85444733)))) (.spC (.spT (.spC (.spT (.lf 59225746 59225746) (.lf 63713004 64837167)) (.spT (.lf 59215495 59215495) (.lf 63713004 64837167))) (.spC (.lf 83811747 85449776) (.lf 83811747 85449776))) (.spT (.spC (.spT (.lf 59208286 59208286) (.lf 63713035 64805992)) (.spT (.lf 59204047 59204047) (.lf 63744130 64837087))) (.spC (.lf 83852690 85490860) (.lf 83852690 85490860))))) (.spC (.spC (.spT (.spC (.spT (.lf 59202708 59202708) (.lf 63744130 64831959)) (.spT (.lf 59204203 59204203) (.lf 63775255 64831959))) (.spC (.lf 83934578 85537028) (.lf 83934578 85537028))) (.spT (.spC (.spT (.lf 59208470 59208470) (.lf 63775255 64826791)) (.spT (.lf 59215448 59215448) (.lf 63806410 64857947))) (.spC (.lf 84016585 85583245) (.lf 84016585 85583245)))) (.spC (.spT (.spC (.spT (.lf 59225077 59225077) (.lf 63806380 64857660)) (.spT (.lf 59237301 59237301) (.lf 63837566 64888846))) (.spC (.lf 84098673 85665579) (.lf 84098673 85665579))) (.spT (.spC (.spT (.lf 59252067 59252067) (.lf 63879966 64914697)) (.spT (.lf 59269322 59269322) (.lf 63911127 64914697))) (.spC (.lf 84221924 85753112) (.lf 84221924 85753112)))))) = true) ∧
    (evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 59289017 59289017) (.lf 63941029 64944431)) (.spT (.lf 59311103 59311103) (.lf 63972235 64975637))) (.spC (.lf 84343576 85875357) (.lf 84343576 85875357))) (.spT (.spC (.spT (.lf 59335533 59335533) (.lf 64003487 65001543)) (.spT (.lf 59362265 59362265) (.lf 64034738 65032795))) (.spC (.lf 84612319 86108277) (.lf 84612319 86108277)))) (.spC (.spT (.spC (.spT (.lf 59391253 59391253) (.lf 64097364 65074890)) (.spT (.lf 59422458 59422458) (.lf 64159959 65106188))) (.spC (.lf 84736425 86232738) (.lf 84736425 86232738))) (.spT (.spC (.spT (.lf 59455840 59455840) (.lf 64191318 65152221)) (.spT (.lf 59491360 59491360) (.lf 64222677 65183580))) (.spC (.lf 84902087 86362597) (.lf 84902087 86362597))))) (.spC (.spC (.spT (.spC (.spT (.lf 59528981 59528981) (.lf 64285029 65225380)) (.spT (.lf 59568669 59568669) (.lf 64347868 65288220))) (.spC (.lf 85213504 86528756) (.lf 85213504 86528756))) (.spT (.spC (.spT (.lf 59610388 59610388) (.lf 64390292 65319202)) (.spT (.lf 59654106 59654106) (.lf 64453111 65382022))) (.spC (.lf 85380099 86695636) (.lf 85380099 86695636)))) (.spC (.spT (.spC (.spT (.lf 59699792 59699792) (.lf 64516269 65439475)) (.spT (.lf 59747415 59747415) (.lf 64579243 65502448))) (.spC (.lf 85588893 86868185) (.lf 85588893 86868185))) (.spT (.spC (.spT (.lf 59796945 59796945) (.lf 64642401 65533649)) (.spT (.lf 59848355 59848355) (.lf 64705498 65596745))) (.spC (.lf 85756223 87035801) (.lf 85756223 87035801)))))) = true) :=
  ⟨c4_B0b_sub_159, c4_B0b_sub_160, c4_B0b_sub_161, c4_B0b_sub_162⟩

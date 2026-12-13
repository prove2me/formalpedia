-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P04_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:15:23.913724+00:00
-- url     : https://prove2.me/submissions/6c02d43f-144c-44cb-8f2f-e47541e9571a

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

private theorem c4_B0a_sub_71_p0 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211399579033325419355527184384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11250977 11250977) (.lf 13856224 13856224)) (.spT (.lf 11230685 11230685) (.lf 13837233 13837233))) (.spC (.spT (.lf 16461470 16461470) (.lf 17721457 17812144)) (.spT (.lf 16443782 16443782) (.lf 17704159 17794846)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_71_p1 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211399579033325419355527184384, 0, true⟩ ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11210495 11210495) (.lf 13818344 13818344)) (.spT (.lf 11190408 11190408) (.lf 13799556 13799556))) (.spC (.spT (.lf 16426193 16426193) (.lf 17686861 17772436)) (.spT (.lf 16408704 16408704) (.lf 17669606 17755181)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_71_p2 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22967357 22967357) (.lf 28179152 28179152)) (.spT (.lf 22938683 22938683) (.lf 28155680 28155680))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_71_p3 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩ ⟨6277101735386680763835789423211438264659553087489117782016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11170421 11170421) (.lf 13780867 13780867)) (.spT (.lf 11150535 11150535) (.lf 13762278 13762278))) (.spC (.spT (.lf 16391313 16391313) (.lf 17657649 17743306)) (.spT (.lf 16374020 16374020) (.lf 17640431 17726088)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_71_p4 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211438264659553087489117782016, 0, true⟩ ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11130749 11130749) (.lf 13743787 13743787)) (.spT (.lf 11111062 11111062) (.lf 13725393 13725393))) (.spC (.spT (.lf 16356824 16356824) (.lf 17623212 17708831)) (.spT (.lf 16339724 16339724) (.lf 17606035 17691654)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_71_p5 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩ ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22910390 22910390) (.lf 28132579 28132579)) (.spT (.lf 22882474 22882474) (.lf 28109843 28109843))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_71_p6 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423211476950285780755622708379648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11091473 11091473) (.lf 13707096 13707096)) (.spT (.lf 11071981 11071981) (.lf 13688896 13688896))) (.spC (.spT (.lf 16322720 16322720) (.lf 17588808 17674476)) (.spT (.lf 16305811 16305811) (.lf 17571674 17657341)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_71_p7 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211476950285780755622708379648, 0, true⟩ ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11052587 11052587) (.lf 13670791 13670791)) (.spT (.lf 11033288 11033288) (.lf 13652781 13652781))) (.spC (.spT (.lf 16288996 16288996) (.lf 17552903 17640071)) (.spT (.lf 16272274 16272274) (.lf 17535754 17622921)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_71_p8 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22854927 22854927) (.lf 28087466 28087466)) (.spT (.lf 22827745 22827745) (.lf 28065443 28065443))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_71_p9 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩ ⟨6277101735386680763835789423211515635912008423756298977280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11014085 11014085) (.lf 13634865 13634865)) (.spT (.lf 10994976 10994976) (.lf 13617042 13617042))) (.spC (.spT (.lf 16255644 16255644) (.lf 17520254 17607942)) (.spT (.lf 16239107 16239107) (.lf 17503144 17590833)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_71_p10 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211515635912008423756298977280, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10975962 10975962) (.lf 13599312 13599312)) (.spT (.lf 10957040 10957040) (.lf 13581673 13581673))) (.spC (.spT (.lf 16222661 16222661) (.lf 17494693 17582340)) (.spT (.lf 16206306 16206306) (.lf 17477625 17565272)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_71_p11 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22800922 22800922) (.lf 28043767 28043767)) (.spT (.lf 22774452 22774452) (.lf 28022435 28022435))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_71 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11250977 11250977) (.lf 13856224 13856224)) (.spT (.lf 11230685 11230685) (.lf 13837233 13837233))) (.spC (.spT (.lf 16461470 16461470) (.lf 17721457 17812144)) (.spT (.lf 16443782 16443782) (.lf 17704159 17794846)))) (.spT (.spC (.spT (.lf 11210495 11210495) (.lf 13818344 13818344)) (.spT (.lf 11190408 11190408) (.lf 13799556 13799556))) (.spC (.spT (.lf 16426193 16426193) (.lf 17686861 17772436)) (.spT (.lf 16408704 16408704) (.lf 17669606 17755181))))) (.spC (.spT (.lf 22967357 22967357) (.lf 28179152 28179152)) (.spT (.lf 22938683 22938683) (.lf 28155680 28155680)))) (.spT (.spC (.spT (.spC (.spT (.lf 11170421 11170421) (.lf 13780867 13780867)) (.spT (.lf 11150535 11150535) (.lf 13762278 13762278))) (.spC (.spT (.lf 16391313 16391313) (.lf 17657649 17743306)) (.spT (.lf 16374020 16374020) (.lf 17640431 17726088)))) (.spT (.spC (.spT (.lf 11130749 11130749) (.lf 13743787 13743787)) (.spT (.lf 11111062 11111062) (.lf 13725393 13725393))) (.spC (.spT (.lf 16356824 16356824) (.lf 17623212 17708831)) (.spT (.lf 16339724 16339724) (.lf 17606035 17691654))))) (.spC (.spT (.lf 22910390 22910390) (.lf 28132579 28132579)) (.spT (.lf 22882474 22882474) (.lf 28109843 28109843))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11091473 11091473) (.lf 13707096 13707096)) (.spT (.lf 11071981 11071981) (.lf 13688896 13688896))) (.spC (.spT (.lf 16322720 16322720) (.lf 17588808 17674476)) (.spT (.lf 16305811 16305811) (.lf 17571674 17657341)))) (.spT (.spC (.spT (.lf 11052587 11052587) (.lf 13670791 13670791)) (.spT (.lf 11033288 11033288) (.lf 13652781 13652781))) (.spC (.spT (.lf 16288996 16288996) (.lf 17552903 17640071)) (.spT (.lf 16272274 16272274) (.lf 17535754 17622921))))) (.spC (.spT (.lf 22854927 22854927) (.lf 28087466 28087466)) (.spT (.lf 22827745 22827745) (.lf 28065443 28065443)))) (.spT (.spC (.spT (.spC (.spT (.lf 11014085 11014085) (.lf 13634865 13634865)) (.spT (.lf 10994976 10994976) (.lf 13617042 13617042))) (.spC (.spT (.lf 16255644 16255644) (.lf 17520254 17607942)) (.spT (.lf 16239107 16239107) (.lf 17503144 17590833)))) (.spT (.spC (.spT (.lf 10975962 10975962) (.lf 13599312 13599312)) (.spT (.lf 10957040 10957040) (.lf 13581673 13581673))) (.spC (.spT (.lf 16222661 16222661) (.lf 17494693 17582340)) (.spT (.lf 16206306 16206306) (.lf 17477625 17565272))))) (.spC (.spT (.lf 22800922 22800922) (.lf 28043767 28043767)) (.spT (.lf 22774452 22774452) (.lf 28022435 28022435)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211399579033325419355527184384, 0, true⟩) (by decide +kernel) c4_B0a_sub_71_p0 c4_B0a_sub_71_p1) c4_B0a_sub_71_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211438264659553087489117782016, 0, true⟩) (by decide +kernel) c4_B0a_sub_71_p3 c4_B0a_sub_71_p4) c4_B0a_sub_71_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211476950285780755622708379648, 0, true⟩) (by decide +kernel) c4_B0a_sub_71_p6 c4_B0a_sub_71_p7) c4_B0a_sub_71_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211515635912008423756298977280, 0, true⟩) (by decide +kernel) c4_B0a_sub_71_p9 c4_B0a_sub_71_p10) c4_B0a_sub_71_p11)))

private theorem c4_B0a_sub_72_p0 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423211554321538236091889889574912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10938212 10938212) (.lf 13564126 13564126)) (.spT (.lf 10919475 10919475) (.lf 13546670 13546670))) (.spC (.spT (.lf 16190041 16190041) (.lf 17460730 17544205)) (.spT (.lf 16173865 16173865) (.lf 17443695 17527170)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_72_p1 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211554321538236091889889574912, 0, true⟩ ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10900829 10900829) (.lf 13529304 13529304)) (.spT (.lf 10882274 10882274) (.lf 13512027 13512027))) (.spC (.spT (.lf 16157778 16157778) (.lf 17424903 17509680)) (.spT (.lf 16141779 16141779) (.lf 17407853 17492630)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_72_p2 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22748330 22748330) (.lf 28001440 28001440)) (.spT (.lf 22722551 22722551) (.lf 27980778 27980778))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_72_p3 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩ ⟨6277101735386680763835789423211593007164463760023480172544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10863809 10863809) (.lf 13494838 13494838)) (.spT (.lf 10845433 10845433) (.lf 13477738 13477738))) (.spC (.spT (.lf 16125867 16125867) (.lf 17399411 17484249)) (.spT (.lf 16110042 16110042) (.lf 17390903 17475740)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_72_p4 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211593007164463760023480172544, 0, true⟩ ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10827146 10827146) (.lf 13460725 13460725)) (.spT (.lf 10808947 10808947) (.lf 13443798 13443798))) (.spC (.spT (.lf 16094303 16094303) (.lf 17365440 17450236)) (.spT (.lf 16078649 16078649) (.lf 17356953 17441749)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_72_p5 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩ ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22697110 22697110) (.lf 27960444 27960444)) (.spT (.lf 22672003 22672003) (.lf 27940432 27940432))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_72_p6 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423211631692790691428157070770176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10790836 10790836) (.lf 13426958 13426958)) (.spT (.lf 10772811 10772811) (.lf 13410203 13410203))) (.spC (.spT (.lf 16063081 16063081) (.lf 17336438 17421313)) (.spT (.lf 16047596 16047596) (.lf 17327969 17412844)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_72_p7 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211631692790691428157070770176, 0, true⟩ ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10754872 10754872) (.lf 13393534 13393534)) (.spT (.lf 10737019 10737019) (.lf 13376948 13376948))) (.spC (.spT (.lf 16032196 16032196) (.lf 17311064 17395906)) (.spT (.lf 16016878 16016878) (.lf 17294158 17379001)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_72_p8 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22647223 22647223) (.lf 27920738 27920738)) (.spT (.lf 22622766 22622766) (.lf 27901358 27901358))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_72_p9 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩ ⟨6277101735386680763835789423211670378416919096290661367808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10719250 10719250) (.lf 13360446 13360446)) (.spT (.lf 10701566 10701566) (.lf 13344028 13344028))) (.spC (.spT (.lf 16001642 16001642) (.lf 17277315 17360366)) (.spT (.lf 15986489 15986489) (.lf 17268883 17351934)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_72_p10 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211670378416919096290661367808, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10683966 10683966) (.lf 13327691 13327691)) (.spT (.lf 10666449 10666449) (.lf 13311437 13311437))) (.spC (.spT (.lf 15971417 15971417) (.lf 17251936 17338815)) (.spT (.lf 15956425 15956425) (.lf 17235113 17321992)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_72_p11 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22598628 22598628) (.lf 27882286 27882286)) (.spT (.lf 22574804 22574804) (.lf 27863518 27863518))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_72 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10938212 10938212) (.lf 13564126 13564126)) (.spT (.lf 10919475 10919475) (.lf 13546670 13546670))) (.spC (.spT (.lf 16190041 16190041) (.lf 17460730 17544205)) (.spT (.lf 16173865 16173865) (.lf 17443695 17527170)))) (.spT (.spC (.spT (.lf 10900829 10900829) (.lf 13529304 13529304)) (.spT (.lf 10882274 10882274) (.lf 13512027 13512027))) (.spC (.spT (.lf 16157778 16157778) (.lf 17424903 17509680)) (.spT (.lf 16141779 16141779) (.lf 17407853 17492630))))) (.spC (.spT (.lf 22748330 22748330) (.lf 28001440 28001440)) (.spT (.lf 22722551 22722551) (.lf 27980778 27980778)))) (.spT (.spC (.spT (.spC (.spT (.lf 10863809 10863809) (.lf 13494838 13494838)) (.spT (.lf 10845433 10845433) (.lf 13477738 13477738))) (.spC (.spT (.lf 16125867 16125867) (.lf 17399411 17484249)) (.spT (.lf 16110042 16110042) (.lf 17390903 17475740)))) (.spT (.spC (.spT (.lf 10827146 10827146) (.lf 13460725 13460725)) (.spT (.lf 10808947 10808947) (.lf 13443798 13443798))) (.spC (.spT (.lf 16094303 16094303) (.lf 17365440 17450236)) (.spT (.lf 16078649 16078649) (.lf 17356953 17441749))))) (.spC (.spT (.lf 22697110 22697110) (.lf 27960444 27960444)) (.spT (.lf 22672003 22672003) (.lf 27940432 27940432))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10790836 10790836) (.lf 13426958 13426958)) (.spT (.lf 10772811 10772811) (.lf 13410203 13410203))) (.spC (.spT (.lf 16063081 16063081) (.lf 17336438 17421313)) (.spT (.lf 16047596 16047596) (.lf 17327969 17412844)))) (.spT (.spC (.spT (.lf 10754872 10754872) (.lf 13393534 13393534)) (.spT (.lf 10737019 10737019) (.lf 13376948 13376948))) (.spC (.spT (.lf 16032196 16032196) (.lf 17311064 17395906)) (.spT (.lf 16016878 16016878) (.lf 17294158 17379001))))) (.spC (.spT (.lf 22647223 22647223) (.lf 27920738 27920738)) (.spT (.lf 22622766 22622766) (.lf 27901358 27901358)))) (.spT (.spC (.spT (.spC (.spT (.lf 10719250 10719250) (.lf 13360446 13360446)) (.spT (.lf 10701566 10701566) (.lf 13344028 13344028))) (.spC (.spT (.lf 16001642 16001642) (.lf 17277315 17360366)) (.spT (.lf 15986489 15986489) (.lf 17268883 17351934)))) (.spT (.spC (.spT (.lf 10683966 10683966) (.lf 13327691 13327691)) (.spT (.lf 10666449 10666449) (.lf 13311437 13311437))) (.spC (.spT (.lf 15971417 15971417) (.lf 17251936 17338815)) (.spT (.lf 15956425 15956425) (.lf 17235113 17321992))))) (.spC (.spT (.lf 22598628 22598628) (.lf 27882286 27882286)) (.spT (.lf 22574804 22574804) (.lf 27863518 27863518)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211554321538236091889889574912, 0, true⟩) (by decide +kernel) c4_B0a_sub_72_p0 c4_B0a_sub_72_p1) c4_B0a_sub_72_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211593007164463760023480172544, 0, true⟩) (by decide +kernel) c4_B0a_sub_72_p3 c4_B0a_sub_72_p4) c4_B0a_sub_72_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211631692790691428157070770176, 0, true⟩) (by decide +kernel) c4_B0a_sub_72_p6 c4_B0a_sub_72_p7) c4_B0a_sub_72_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211670378416919096290661367808, 0, true⟩) (by decide +kernel) c4_B0a_sub_72_p9 c4_B0a_sub_72_p10) c4_B0a_sub_72_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11250977 11250977) (.lf 13856224 13856224)) (.spT (.lf 11230685 11230685) (.lf 13837233 13837233))) (.spC (.spT (.lf 16461470 16461470) (.lf 17721457 17812144)) (.spT (.lf 16443782 16443782) (.lf 17704159 17794846)))) (.spT (.spC (.spT (.lf 11210495 11210495) (.lf 13818344 13818344)) (.spT (.lf 11190408 11190408) (.lf 13799556 13799556))) (.spC (.spT (.lf 16426193 16426193) (.lf 17686861 17772436)) (.spT (.lf 16408704 16408704) (.lf 17669606 17755181))))) (.spC (.spT (.lf 22967357 22967357) (.lf 28179152 28179152)) (.spT (.lf 22938683 22938683) (.lf 28155680 28155680)))) (.spT (.spC (.spT (.spC (.spT (.lf 11170421 11170421) (.lf 13780867 13780867)) (.spT (.lf 11150535 11150535) (.lf 13762278 13762278))) (.spC (.spT (.lf 16391313 16391313) (.lf 17657649 17743306)) (.spT (.lf 16374020 16374020) (.lf 17640431 17726088)))) (.spT (.spC (.spT (.lf 11130749 11130749) (.lf 13743787 13743787)) (.spT (.lf 11111062 11111062) (.lf 13725393 13725393))) (.spC (.spT (.lf 16356824 16356824) (.lf 17623212 17708831)) (.spT (.lf 16339724 16339724) (.lf 17606035 17691654))))) (.spC (.spT (.lf 22910390 22910390) (.lf 28132579 28132579)) (.spT (.lf 22882474 22882474) (.lf 28109843 28109843))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11091473 11091473) (.lf 13707096 13707096)) (.spT (.lf 11071981 11071981) (.lf 13688896 13688896))) (.spC (.spT (.lf 16322720 16322720) (.lf 17588808 17674476)) (.spT (.lf 16305811 16305811) (.lf 17571674 17657341)))) (.spT (.spC (.spT (.lf 11052587 11052587) (.lf 13670791 13670791)) (.spT (.lf 11033288 11033288) (.lf 13652781 13652781))) (.spC (.spT (.lf 16288996 16288996) (.lf 17552903 17640071)) (.spT (.lf 16272274 16272274) (.lf 17535754 17622921))))) (.spC (.spT (.lf 22854927 22854927) (.lf 28087466 28087466)) (.spT (.lf 22827745 22827745) (.lf 28065443 28065443)))) (.spT (.spC (.spT (.spC (.spT (.lf 11014085 11014085) (.lf 13634865 13634865)) (.spT (.lf 10994976 10994976) (.lf 13617042 13617042))) (.spC (.spT (.lf 16255644 16255644) (.lf 17520254 17607942)) (.spT (.lf 16239107 16239107) (.lf 17503144 17590833)))) (.spT (.spC (.spT (.lf 10975962 10975962) (.lf 13599312 13599312)) (.spT (.lf 10957040 10957040) (.lf 13581673 13581673))) (.spC (.spT (.lf 16222661 16222661) (.lf 17494693 17582340)) (.spT (.lf 16206306 16206306) (.lf 17477625 17565272))))) (.spC (.spT (.lf 22800922 22800922) (.lf 28043767 28043767)) (.spT (.lf 22774452 22774452) (.lf 28022435 28022435)))))) = true) ∧
    (evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10938212 10938212) (.lf 13564126 13564126)) (.spT (.lf 10919475 10919475) (.lf 13546670 13546670))) (.spC (.spT (.lf 16190041 16190041) (.lf 17460730 17544205)) (.spT (.lf 16173865 16173865) (.lf 17443695 17527170)))) (.spT (.spC (.spT (.lf 10900829 10900829) (.lf 13529304 13529304)) (.spT (.lf 10882274 10882274) (.lf 13512027 13512027))) (.spC (.spT (.lf 16157778 16157778) (.lf 17424903 17509680)) (.spT (.lf 16141779 16141779) (.lf 17407853 17492630))))) (.spC (.spT (.lf 22748330 22748330) (.lf 28001440 28001440)) (.spT (.lf 22722551 22722551) (.lf 27980778 27980778)))) (.spT (.spC (.spT (.spC (.spT (.lf 10863809 10863809) (.lf 13494838 13494838)) (.spT (.lf 10845433 10845433) (.lf 13477738 13477738))) (.spC (.spT (.lf 16125867 16125867) (.lf 17399411 17484249)) (.spT (.lf 16110042 16110042) (.lf 17390903 17475740)))) (.spT (.spC (.spT (.lf 10827146 10827146) (.lf 13460725 13460725)) (.spT (.lf 10808947 10808947) (.lf 13443798 13443798))) (.spC (.spT (.lf 16094303 16094303) (.lf 17365440 17450236)) (.spT (.lf 16078649 16078649) (.lf 17356953 17441749))))) (.spC (.spT (.lf 22697110 22697110) (.lf 27960444 27960444)) (.spT (.lf 22672003 22672003) (.lf 27940432 27940432))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10790836 10790836) (.lf 13426958 13426958)) (.spT (.lf 10772811 10772811) (.lf 13410203 13410203))) (.spC (.spT (.lf 16063081 16063081) (.lf 17336438 17421313)) (.spT (.lf 16047596 16047596) (.lf 17327969 17412844)))) (.spT (.spC (.spT (.lf 10754872 10754872) (.lf 13393534 13393534)) (.spT (.lf 10737019 10737019) (.lf 13376948 13376948))) (.spC (.spT (.lf 16032196 16032196) (.lf 17311064 17395906)) (.spT (.lf 16016878 16016878) (.lf 17294158 17379001))))) (.spC (.spT (.lf 22647223 22647223) (.lf 27920738 27920738)) (.spT (.lf 22622766 22622766) (.lf 27901358 27901358)))) (.spT (.spC (.spT (.spC (.spT (.lf 10719250 10719250) (.lf 13360446 13360446)) (.spT (.lf 10701566 10701566) (.lf 13344028 13344028))) (.spC (.spT (.lf 16001642 16001642) (.lf 17277315 17360366)) (.spT (.lf 15986489 15986489) (.lf 17268883 17351934)))) (.spT (.spC (.spT (.lf 10683966 10683966) (.lf 13327691 13327691)) (.spT (.lf 10666449 10666449) (.lf 13311437 13311437))) (.spC (.spT (.lf 15971417 15971417) (.lf 17251936 17338815)) (.spT (.lf 15956425 15956425) (.lf 17235113 17321992))))) (.spC (.spT (.lf 22598628 22598628) (.lf 27882286 27882286)) (.spT (.lf 22574804 22574804) (.lf 27863518 27863518)))))) = true) :=
  ⟨c4_B0a_sub_71, c4_B0a_sub_72⟩

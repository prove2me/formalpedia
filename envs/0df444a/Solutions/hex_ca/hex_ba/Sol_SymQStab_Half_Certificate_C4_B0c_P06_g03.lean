-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0c_P06_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:32:57.203283+00:00
-- url     : https://prove2.me/submissions/a260de3f-7f53-4209-afb9-cbeea12a2bb2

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
import Definitions.hex_a5.hex_b7.Def_YuHalf_Cert_Data_C4_B0c_Base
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

private theorem c4_B0c_sub_102_p0 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.spC (.lf 37510685 38623142) (.lf 37510685 38623142)) (.lf 48601221 48601221)) (.spT (.spC (.lf 37346164 38459353) (.lf 37346164 38459353)) (.lf 48399264 48399264))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_102_p1 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.spC (.lf 37161786 38275703) (.lf 37161786 38275703)) (.lf 48203159 48203159)) (.spT (.spC (.lf 36996330 38110890) (.lf 36996330 38110890)) (.lf 48012699 48012699))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_102_p2 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.spC (.lf 36834466 37949747) (.lf 36798495 37913776)) (.lf 47827690 47827690)) (.spT (.spC (.lf 36690862 37806782) (.spT (.lf 34608478 34608478) (.lf 36655031 37770951))) (.lf 47647944 47647944))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_102_p3 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.spC (.lf 36547816 37664373) (.spT (.lf 34462048 34462048) (.lf 36494280 37610836))) (.lf 47473284 47473284)) (.spT (.spC (.lf 36364834 37482025) (.spT (.lf 34319512 34319512) (.lf 36347078 37446512))) (.lf 47303539 47303539))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_102_p4 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.lf 36223723 37341542) (.spT (.lf 34180742 34180742) (.lf 36188349 37288480))) (.lf 47138548 47138548)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_102_p5 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩ ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34112731 34112731) (.lf 36117780 37218523)) (.spT (.lf 34045616 34045616) (.lf 36064899 37165641))) (.lf 46978155 46978155)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_102_p6 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33979383 33979383) (.lf 35994528 37095966)) (.spT (.lf 33914017 33914017) (.lf 35924295 37025732))) (.lf 46822211 46822211)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_102_p7 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33849504 33849504) (.lf 35854181 36956226)) (.spT (.lf 33785832 33785832) (.lf 35801686 36903731))) (.lf 46670575 46670575)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_102_p8 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33722986 33722986) (.lf 35714665 36817312)) (.spT (.lf 33660955 33660955) (.lf 35679787 36782435))) (.lf 46523111 46523111)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_102_p9 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩ ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33599724 33599724) (.lf 35592772 36696022)) (.spT (.lf 33539282 33539282) (.lf 35523255 36626505))) (.lf 46379688 46379688)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_102_p10 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33479616 33479616) (.lf 35466522 36570306)) (.spT (.lf 33420715 33420715) (.lf 35414595 36518378))) (.lf 46240182 46240182)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_102_p11 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33362567 33362567) (.lf 35345476 36449858)) (.spT (.lf 33305160 33305160) (.lf 35293726 36398108))) (.lf 46104473 46104473)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_102 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 37510685 38623142) (.lf 37510685 38623142)) (.lf 48601221 48601221)) (.spT (.spC (.lf 37346164 38459353) (.lf 37346164 38459353)) (.lf 48399264 48399264))) (.spC (.spT (.spC (.lf 37161786 38275703) (.lf 37161786 38275703)) (.lf 48203159 48203159)) (.spT (.spC (.lf 36996330 38110890) (.lf 36996330 38110890)) (.lf 48012699 48012699)))) (.spC (.spC (.spT (.spC (.lf 36834466 37949747) (.lf 36798495 37913776)) (.lf 47827690 47827690)) (.spT (.spC (.lf 36690862 37806782) (.spT (.lf 34608478 34608478) (.lf 36655031 37770951))) (.lf 47647944 47647944))) (.spC (.spT (.spC (.lf 36547816 37664373) (.spT (.lf 34462048 34462048) (.lf 36494280 37610836))) (.lf 47473284 47473284)) (.spT (.spC (.lf 36364834 37482025) (.spT (.lf 34319512 34319512) (.lf 36347078 37446512))) (.lf 47303539 47303539))))) (.spC (.spC (.spC (.spT (.spC (.lf 36223723 37341542) (.spT (.lf 34180742 34180742) (.lf 36188349 37288480))) (.lf 47138548 47138548)) (.spT (.spC (.spT (.lf 34112731 34112731) (.lf 36117780 37218523)) (.spT (.lf 34045616 34045616) (.lf 36064899 37165641))) (.lf 46978155 46978155))) (.spC (.spT (.spC (.spT (.lf 33979383 33979383) (.lf 35994528 37095966)) (.spT (.lf 33914017 33914017) (.lf 35924295 37025732))) (.lf 46822211 46822211)) (.spT (.spC (.spT (.lf 33849504 33849504) (.lf 35854181 36956226)) (.spT (.lf 33785832 33785832) (.lf 35801686 36903731))) (.lf 46670575 46670575)))) (.spC (.spC (.spT (.spC (.spT (.lf 33722986 33722986) (.lf 35714665 36817312)) (.spT (.lf 33660955 33660955) (.lf 35679787 36782435))) (.lf 46523111 46523111)) (.spT (.spC (.spT (.lf 33599724 33599724) (.lf 35592772 36696022)) (.spT (.lf 33539282 33539282) (.lf 35523255 36626505))) (.lf 46379688 46379688))) (.spC (.spT (.spC (.spT (.lf 33479616 33479616) (.lf 35466522 36570306)) (.spT (.lf 33420715 33420715) (.lf 35414595 36518378))) (.lf 46240182 46240182)) (.spT (.spC (.spT (.lf 33362567 33362567) (.lf 35345476 36449858)) (.spT (.lf 33305160 33305160) (.lf 35293726 36398108))) (.lf 46104473 46104473)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩) (by decide +kernel) c4_B0c_sub_102_p0 c4_B0c_sub_102_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩) (by decide +kernel) c4_B0c_sub_102_p2 c4_B0c_sub_102_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩) (by decide +kernel) c4_B0c_sub_102_p4 c4_B0c_sub_102_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩) (by decide +kernel) c4_B0c_sub_102_p6 c4_B0c_sub_102_p7)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩) (by decide +kernel) c4_B0c_sub_102_p8 c4_B0c_sub_102_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩) (by decide +kernel) c4_B0c_sub_102_p10 c4_B0c_sub_102_p11))))

private theorem c4_B0c_sub_103_p0 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33248483 33248483) (.lf 35221866 36326774)) (.spT (.lf 33192526 33192526) (.lf 35187469 36292378))) (.lf 45972447 45972447)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_103_p1 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩ ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33137277 33137277) (.lf 35113934 36219371)) (.spT (.lf 33082726 33082726) (.lf 35062547 36167985))) (.lf 45843993 45843993)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_103_p2 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33028863 33028863) (.lf 34994132 36100135)) (.spT (.lf 32975677 32975677) (.lf 34942896 36048899))) (.lf 45719006 45719006)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_103_p3 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 32923159 32923159) (.lf 34891760 36008029)) (.spT (.lf 32871298 32871298) (.lf 34840674 35939914))) (.lf 45597384 45597384)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_103_p4 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 32820086 32820086) (.lf 34789659 35906145)) (.spT (.lf 32769513 32769513) (.lf 34721710 35838197))) (.lf 45479031 45479031)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_103_p5 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩ ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 32719570 32719570) (.lf 34670997 35788016)) (.spT (.lf 32670248 32670248) (.lf 34620185 35737203))) (.lf 45363852 45363852)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_103_p6 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 32621538 32621538) (.lf 34569595 35687144)) (.spT (.lf 32573431 32573431) (.lf 34535819 35653368))) (.lf 45251758 45251758)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_103_p7 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 32525920 32525920) (.lf 34485304 35603382)) (.spT (.lf 32478994 32478994) (.lf 34434788 35552866))) (.lf 45142662 45142662)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_103_p8 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 32432648 32432648) (.lf 34384957 35503285)) (.spT (.lf 32386872 32386872) (.lf 34334564 35452892))) (.lf 45036480 45036480)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_103_p9 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 32341658 32341658) (.lf 34284375 35403142)) (.spT (.lf 32297000 32297000) (.lf 34250862 35369628))) (.lf 44933133 44933133)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_103_p10 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 32252889 32252889) (.lf 34200673 35319822)) (.spT (.lf 32209317 32209317) (.lf 34150525 35269674))) (.lf 44832544 44832544)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_103_p11 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 32166279 32166279) (.lf 34107694 35210530)) (.spT (.lf 32123766 32123766) (.lf 34057781 35177255))) (.lf 44734638 44734638)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_103_p12 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 32081771 32081771) (.lf 34024535 35127959)) (.spT (.lf 32040288 32040288) (.lf 33974743 35094765))) (.lf 44639343 44639343)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_103_p13 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩ ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 31999310 31999310) (.lf 33941549 35061918)) (.spT (.lf 31958831 31958831) (.lf 33891854 35012223))) (.lf 44546591 44546591)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_103_p14 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 31918843 31918843) (.lf 33858829 34981998)) (.spT (.lf 31879340 31879340) (.lf 33809255 34932424))) (.lf 44456315 44456315)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_103_p15 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 31840316 31840316) (.lf 33776286 34899929)) (.spT (.lf 31801765 31801765) (.lf 33726834 34850476))) (.lf 44368451 44368451)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_103 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 33248483 33248483) (.lf 35221866 36326774)) (.spT (.lf 33192526 33192526) (.lf 35187469 36292378))) (.lf 45972447 45972447)) (.spT (.spC (.spT (.lf 33137277 33137277) (.lf 35113934 36219371)) (.spT (.lf 33082726 33082726) (.lf 35062547 36167985))) (.lf 45843993 45843993))) (.spC (.spT (.spC (.spT (.lf 33028863 33028863) (.lf 34994132 36100135)) (.spT (.lf 32975677 32975677) (.lf 34942896 36048899))) (.lf 45719006 45719006)) (.spT (.spC (.spT (.lf 32923159 32923159) (.lf 34891760 36008029)) (.spT (.lf 32871298 32871298) (.lf 34840674 35939914))) (.lf 45597384 45597384)))) (.spC (.spC (.spT (.spC (.spT (.lf 32820086 32820086) (.lf 34789659 35906145)) (.spT (.lf 32769513 32769513) (.lf 34721710 35838197))) (.lf 45479031 45479031)) (.spT (.spC (.spT (.lf 32719570 32719570) (.lf 34670997 35788016)) (.spT (.lf 32670248 32670248) (.lf 34620185 35737203))) (.lf 45363852 45363852))) (.spC (.spT (.spC (.spT (.lf 32621538 32621538) (.lf 34569595 35687144)) (.spT (.lf 32573431 32573431) (.lf 34535819 35653368))) (.lf 45251758 45251758)) (.spT (.spC (.spT (.lf 32525920 32525920) (.lf 34485304 35603382)) (.spT (.lf 32478994 32478994) (.lf 34434788 35552866))) (.lf 45142662 45142662))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 32432648 32432648) (.lf 34384957 35503285)) (.spT (.lf 32386872 32386872) (.lf 34334564 35452892))) (.lf 45036480 45036480)) (.spT (.spC (.spT (.lf 32341658 32341658) (.lf 34284375 35403142)) (.spT (.lf 32297000 32297000) (.lf 34250862 35369628))) (.lf 44933133 44933133))) (.spC (.spT (.spC (.spT (.lf 32252889 32252889) (.lf 34200673 35319822)) (.spT (.lf 32209317 32209317) (.lf 34150525 35269674))) (.lf 44832544 44832544)) (.spT (.spC (.spT (.lf 32166279 32166279) (.lf 34107694 35210530)) (.spT (.lf 32123766 32123766) (.lf 34057781 35177255))) (.lf 44734638 44734638)))) (.spC (.spC (.spT (.spC (.spT (.lf 32081771 32081771) (.lf 34024535 35127959)) (.spT (.lf 32040288 32040288) (.lf 33974743 35094765))) (.lf 44639343 44639343)) (.spT (.spC (.spT (.lf 31999310 31999310) (.lf 33941549 35061918)) (.spT (.lf 31958831 31958831) (.lf 33891854 35012223))) (.lf 44546591 44546591))) (.spC (.spT (.spC (.spT (.lf 31918843 31918843) (.lf 33858829 34981998)) (.spT (.lf 31879340 31879340) (.lf 33809255 34932424))) (.lf 44456315 44456315)) (.spT (.spC (.spT (.lf 31840316 31840316) (.lf 33776286 34899929)) (.spT (.lf 31801765 31801765) (.lf 33726834 34850476))) (.lf 44368451 44368451)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩) (by decide +kernel) c4_B0c_sub_103_p0 c4_B0c_sub_103_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩) (by decide +kernel) c4_B0c_sub_103_p2 c4_B0c_sub_103_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩) (by decide +kernel) c4_B0c_sub_103_p4 c4_B0c_sub_103_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩) (by decide +kernel) c4_B0c_sub_103_p6 c4_B0c_sub_103_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩) (by decide +kernel) c4_B0c_sub_103_p8 c4_B0c_sub_103_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩) (by decide +kernel) c4_B0c_sub_103_p10 c4_B0c_sub_103_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩) (by decide +kernel) c4_B0c_sub_103_p12 c4_B0c_sub_103_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩) (by decide +kernel) c4_B0c_sub_103_p14 c4_B0c_sub_103_p15))))

private theorem c4_B0c_sub_104_p0 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 31763680 31763680) (.lf 33698172 34818756)) (.spT (.lf 31726057 31726057) (.lf 33665264 34769394))) (.lf 44282937 44282937)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_104_p1 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 31688888 31688888) (.lf 33632420 34736927)) (.spT (.lf 31652168 31652168) (.lf 33583153 34687661))) (.lf 44199713 44199713)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_104_p2 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 31615892 31615892) (.lf 33550405 34655252)) (.spT (.lf 31580054 31580054) (.lf 33517625 34622472))) (.lf 44118722 44118722)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_104_p3 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 31544648 31544648) (.lf 33484941 34571408)) (.spT (.lf 31509669 31509669) (.lf 33452225 34555050))) (.lf 44039908 44039908)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_104_p4 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 31475112 31475112) (.lf 33419556 34506426)) (.spT (.lf 31440972 31440972) (.lf 33386904 34473773))) (.lf 43963217 43963217)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_104_p5 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 31407243 31407243) (.lf 33344768 34422783)) (.spT (.lf 31373920 31373920) (.lf 33312236 34390251))) (.lf 43888597 43888597)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_104_p6 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 31340999 31340999) (.lf 33279705 34358074)) (.spT (.lf 31308474 31308474) (.lf 33247237 34325606))) (.lf 43815998 43815998)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_104_p7 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 31276342 31276342) (.lf 33231003 34291020)) (.spT (.lf 31244597 31244597) (.lf 33198582 34258599))) (.lf 43745372 43745372)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_104_p8 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 31213234 31213234) (.lf 33166267 34226527)) (.spT (.lf 31182249 31182249) (.lf 33133909 34194170))) (.lf 43676671 43676671)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_104_p9 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 31151638 31151638) (.lf 33101552 34152515)) (.spT (.lf 31121395 31121395) (.lf 33069242 34120205))) (.lf 43609850 43609850)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_104_p10 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 31091518 31091518) (.lf 33053158 34095402)) (.spT (.lf 31062001 31062001) (.lf 33004764 34063139))) (.lf 43544865 43544865)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_104_p11 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 31032841 31032841) (.lf 32988656 34021630)) (.spT (.lf 31004033 31004033) (.lf 32956441 33989414))) (.lf 43481674 43481674)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_104_p12 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 30975573 30975573) (.lf 32924264 33971282)) (.spT (.lf 30947458 30947458) (.lf 32908180 33939114))) (.lf 43420236 43420236)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_104_p13 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 30919682 30919682) (.lf 32892143 33916777)) (.spT (.lf 30892243 30892243) (.lf 32860021 33884656))) (.lf 43360510 43360510)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_104_p14 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 30865137 30865137) (.lf 32827979 33852875)) (.spT (.lf 30838360 30838360) (.lf 32811941 33836838))) (.lf 43302458 43302458)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_104_p15 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 30811908 30811908) (.lf 32763900 33793207)) (.spT (.lf 30785777 30785777) (.lf 32747887 33761180))) (.lf 43246043 43246043)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_104 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 31763680 31763680) (.lf 33698172 34818756)) (.spT (.lf 31726057 31726057) (.lf 33665264 34769394))) (.lf 44282937 44282937)) (.spT (.spC (.spT (.lf 31688888 31688888) (.lf 33632420 34736927)) (.spT (.lf 31652168 31652168) (.lf 33583153 34687661))) (.lf 44199713 44199713))) (.spC (.spT (.spC (.spT (.lf 31615892 31615892) (.lf 33550405 34655252)) (.spT (.lf 31580054 31580054) (.lf 33517625 34622472))) (.lf 44118722 44118722)) (.spT (.spC (.spT (.lf 31544648 31544648) (.lf 33484941 34571408)) (.spT (.lf 31509669 31509669) (.lf 33452225 34555050))) (.lf 44039908 44039908)))) (.spC (.spC (.spT (.spC (.spT (.lf 31475112 31475112) (.lf 33419556 34506426)) (.spT (.lf 31440972 31440972) (.lf 33386904 34473773))) (.lf 43963217 43963217)) (.spT (.spC (.spT (.lf 31407243 31407243) (.lf 33344768 34422783)) (.spT (.lf 31373920 31373920) (.lf 33312236 34390251))) (.lf 43888597 43888597))) (.spC (.spT (.spC (.spT (.lf 31340999 31340999) (.lf 33279705 34358074)) (.spT (.lf 31308474 31308474) (.lf 33247237 34325606))) (.lf 43815998 43815998)) (.spT (.spC (.spT (.lf 31276342 31276342) (.lf 33231003 34291020)) (.spT (.lf 31244597 31244597) (.lf 33198582 34258599))) (.lf 43745372 43745372))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 31213234 31213234) (.lf 33166267 34226527)) (.spT (.lf 31182249 31182249) (.lf 33133909 34194170))) (.lf 43676671 43676671)) (.spT (.spC (.spT (.lf 31151638 31151638) (.lf 33101552 34152515)) (.spT (.lf 31121395 31121395) (.lf 33069242 34120205))) (.lf 43609850 43609850))) (.spC (.spT (.spC (.spT (.lf 31091518 31091518) (.lf 33053158 34095402)) (.spT (.lf 31062001 31062001) (.lf 33004764 34063139))) (.lf 43544865 43544865)) (.spT (.spC (.spT (.lf 31032841 31032841) (.lf 32988656 34021630)) (.spT (.lf 31004033 31004033) (.lf 32956441 33989414))) (.lf 43481674 43481674)))) (.spC (.spC (.spT (.spC (.spT (.lf 30975573 30975573) (.lf 32924264 33971282)) (.spT (.lf 30947458 30947458) (.lf 32908180 33939114))) (.lf 43420236 43420236)) (.spT (.spC (.spT (.lf 30919682 30919682) (.lf 32892143 33916777)) (.spT (.lf 30892243 30892243) (.lf 32860021 33884656))) (.lf 43360510 43360510))) (.spC (.spT (.spC (.spT (.lf 30865137 30865137) (.lf 32827979 33852875)) (.spT (.lf 30838360 30838360) (.lf 32811941 33836838))) (.lf 43302458 43302458)) (.spT (.spC (.spT (.lf 30811908 30811908) (.lf 32763900 33793207)) (.spT (.lf 30785777 30785777) (.lf 32747887 33761180))) (.lf 43246043 43246043)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩) (by decide +kernel) c4_B0c_sub_104_p0 c4_B0c_sub_104_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩) (by decide +kernel) c4_B0c_sub_104_p2 c4_B0c_sub_104_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩) (by decide +kernel) c4_B0c_sub_104_p4 c4_B0c_sub_104_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩) (by decide +kernel) c4_B0c_sub_104_p6 c4_B0c_sub_104_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩) (by decide +kernel) c4_B0c_sub_104_p8 c4_B0c_sub_104_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩) (by decide +kernel) c4_B0c_sub_104_p10 c4_B0c_sub_104_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩) (by decide +kernel) c4_B0c_sub_104_p12 c4_B0c_sub_104_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩) (by decide +kernel) c4_B0c_sub_104_p14 c4_B0c_sub_104_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 37510685 38623142) (.lf 37510685 38623142)) (.lf 48601221 48601221)) (.spT (.spC (.lf 37346164 38459353) (.lf 37346164 38459353)) (.lf 48399264 48399264))) (.spC (.spT (.spC (.lf 37161786 38275703) (.lf 37161786 38275703)) (.lf 48203159 48203159)) (.spT (.spC (.lf 36996330 38110890) (.lf 36996330 38110890)) (.lf 48012699 48012699)))) (.spC (.spC (.spT (.spC (.lf 36834466 37949747) (.lf 36798495 37913776)) (.lf 47827690 47827690)) (.spT (.spC (.lf 36690862 37806782) (.spT (.lf 34608478 34608478) (.lf 36655031 37770951))) (.lf 47647944 47647944))) (.spC (.spT (.spC (.lf 36547816 37664373) (.spT (.lf 34462048 34462048) (.lf 36494280 37610836))) (.lf 47473284 47473284)) (.spT (.spC (.lf 36364834 37482025) (.spT (.lf 34319512 34319512) (.lf 36347078 37446512))) (.lf 47303539 47303539))))) (.spC (.spC (.spC (.spT (.spC (.lf 36223723 37341542) (.spT (.lf 34180742 34180742) (.lf 36188349 37288480))) (.lf 47138548 47138548)) (.spT (.spC (.spT (.lf 34112731 34112731) (.lf 36117780 37218523)) (.spT (.lf 34045616 34045616) (.lf 36064899 37165641))) (.lf 46978155 46978155))) (.spC (.spT (.spC (.spT (.lf 33979383 33979383) (.lf 35994528 37095966)) (.spT (.lf 33914017 33914017) (.lf 35924295 37025732))) (.lf 46822211 46822211)) (.spT (.spC (.spT (.lf 33849504 33849504) (.lf 35854181 36956226)) (.spT (.lf 33785832 33785832) (.lf 35801686 36903731))) (.lf 46670575 46670575)))) (.spC (.spC (.spT (.spC (.spT (.lf 33722986 33722986) (.lf 35714665 36817312)) (.spT (.lf 33660955 33660955) (.lf 35679787 36782435))) (.lf 46523111 46523111)) (.spT (.spC (.spT (.lf 33599724 33599724) (.lf 35592772 36696022)) (.spT (.lf 33539282 33539282) (.lf 35523255 36626505))) (.lf 46379688 46379688))) (.spC (.spT (.spC (.spT (.lf 33479616 33479616) (.lf 35466522 36570306)) (.spT (.lf 33420715 33420715) (.lf 35414595 36518378))) (.lf 46240182 46240182)) (.spT (.spC (.spT (.lf 33362567 33362567) (.lf 35345476 36449858)) (.spT (.lf 33305160 33305160) (.lf 35293726 36398108))) (.lf 46104473 46104473)))))) = true) ∧
    (evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 33248483 33248483) (.lf 35221866 36326774)) (.spT (.lf 33192526 33192526) (.lf 35187469 36292378))) (.lf 45972447 45972447)) (.spT (.spC (.spT (.lf 33137277 33137277) (.lf 35113934 36219371)) (.spT (.lf 33082726 33082726) (.lf 35062547 36167985))) (.lf 45843993 45843993))) (.spC (.spT (.spC (.spT (.lf 33028863 33028863) (.lf 34994132 36100135)) (.spT (.lf 32975677 32975677) (.lf 34942896 36048899))) (.lf 45719006 45719006)) (.spT (.spC (.spT (.lf 32923159 32923159) (.lf 34891760 36008029)) (.spT (.lf 32871298 32871298) (.lf 34840674 35939914))) (.lf 45597384 45597384)))) (.spC (.spC (.spT (.spC (.spT (.lf 32820086 32820086) (.lf 34789659 35906145)) (.spT (.lf 32769513 32769513) (.lf 34721710 35838197))) (.lf 45479031 45479031)) (.spT (.spC (.spT (.lf 32719570 32719570) (.lf 34670997 35788016)) (.spT (.lf 32670248 32670248) (.lf 34620185 35737203))) (.lf 45363852 45363852))) (.spC (.spT (.spC (.spT (.lf 32621538 32621538) (.lf 34569595 35687144)) (.spT (.lf 32573431 32573431) (.lf 34535819 35653368))) (.lf 45251758 45251758)) (.spT (.spC (.spT (.lf 32525920 32525920) (.lf 34485304 35603382)) (.spT (.lf 32478994 32478994) (.lf 34434788 35552866))) (.lf 45142662 45142662))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 32432648 32432648) (.lf 34384957 35503285)) (.spT (.lf 32386872 32386872) (.lf 34334564 35452892))) (.lf 45036480 45036480)) (.spT (.spC (.spT (.lf 32341658 32341658) (.lf 34284375 35403142)) (.spT (.lf 32297000 32297000) (.lf 34250862 35369628))) (.lf 44933133 44933133))) (.spC (.spT (.spC (.spT (.lf 32252889 32252889) (.lf 34200673 35319822)) (.spT (.lf 32209317 32209317) (.lf 34150525 35269674))) (.lf 44832544 44832544)) (.spT (.spC (.spT (.lf 32166279 32166279) (.lf 34107694 35210530)) (.spT (.lf 32123766 32123766) (.lf 34057781 35177255))) (.lf 44734638 44734638)))) (.spC (.spC (.spT (.spC (.spT (.lf 32081771 32081771) (.lf 34024535 35127959)) (.spT (.lf 32040288 32040288) (.lf 33974743 35094765))) (.lf 44639343 44639343)) (.spT (.spC (.spT (.lf 31999310 31999310) (.lf 33941549 35061918)) (.spT (.lf 31958831 31958831) (.lf 33891854 35012223))) (.lf 44546591 44546591))) (.spC (.spT (.spC (.spT (.lf 31918843 31918843) (.lf 33858829 34981998)) (.spT (.lf 31879340 31879340) (.lf 33809255 34932424))) (.lf 44456315 44456315)) (.spT (.spC (.spT (.lf 31840316 31840316) (.lf 33776286 34899929)) (.spT (.lf 31801765 31801765) (.lf 33726834 34850476))) (.lf 44368451 44368451)))))) = true) ∧
    (evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 31763680 31763680) (.lf 33698172 34818756)) (.spT (.lf 31726057 31726057) (.lf 33665264 34769394))) (.lf 44282937 44282937)) (.spT (.spC (.spT (.lf 31688888 31688888) (.lf 33632420 34736927)) (.spT (.lf 31652168 31652168) (.lf 33583153 34687661))) (.lf 44199713 44199713))) (.spC (.spT (.spC (.spT (.lf 31615892 31615892) (.lf 33550405 34655252)) (.spT (.lf 31580054 31580054) (.lf 33517625 34622472))) (.lf 44118722 44118722)) (.spT (.spC (.spT (.lf 31544648 31544648) (.lf 33484941 34571408)) (.spT (.lf 31509669 31509669) (.lf 33452225 34555050))) (.lf 44039908 44039908)))) (.spC (.spC (.spT (.spC (.spT (.lf 31475112 31475112) (.lf 33419556 34506426)) (.spT (.lf 31440972 31440972) (.lf 33386904 34473773))) (.lf 43963217 43963217)) (.spT (.spC (.spT (.lf 31407243 31407243) (.lf 33344768 34422783)) (.spT (.lf 31373920 31373920) (.lf 33312236 34390251))) (.lf 43888597 43888597))) (.spC (.spT (.spC (.spT (.lf 31340999 31340999) (.lf 33279705 34358074)) (.spT (.lf 31308474 31308474) (.lf 33247237 34325606))) (.lf 43815998 43815998)) (.spT (.spC (.spT (.lf 31276342 31276342) (.lf 33231003 34291020)) (.spT (.lf 31244597 31244597) (.lf 33198582 34258599))) (.lf 43745372 43745372))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 31213234 31213234) (.lf 33166267 34226527)) (.spT (.lf 31182249 31182249) (.lf 33133909 34194170))) (.lf 43676671 43676671)) (.spT (.spC (.spT (.lf 31151638 31151638) (.lf 33101552 34152515)) (.spT (.lf 31121395 31121395) (.lf 33069242 34120205))) (.lf 43609850 43609850))) (.spC (.spT (.spC (.spT (.lf 31091518 31091518) (.lf 33053158 34095402)) (.spT (.lf 31062001 31062001) (.lf 33004764 34063139))) (.lf 43544865 43544865)) (.spT (.spC (.spT (.lf 31032841 31032841) (.lf 32988656 34021630)) (.spT (.lf 31004033 31004033) (.lf 32956441 33989414))) (.lf 43481674 43481674)))) (.spC (.spC (.spT (.spC (.spT (.lf 30975573 30975573) (.lf 32924264 33971282)) (.spT (.lf 30947458 30947458) (.lf 32908180 33939114))) (.lf 43420236 43420236)) (.spT (.spC (.spT (.lf 30919682 30919682) (.lf 32892143 33916777)) (.spT (.lf 30892243 30892243) (.lf 32860021 33884656))) (.lf 43360510 43360510))) (.spC (.spT (.spC (.spT (.lf 30865137 30865137) (.lf 32827979 33852875)) (.spT (.lf 30838360 30838360) (.lf 32811941 33836838))) (.lf 43302458 43302458)) (.spT (.spC (.spT (.lf 30811908 30811908) (.lf 32763900 33793207)) (.spT (.lf 30785777 30785777) (.lf 32747887 33761180))) (.lf 43246043 43246043)))))) = true) :=
  ⟨c4_B0c_sub_102, c4_B0c_sub_103, c4_B0c_sub_104⟩

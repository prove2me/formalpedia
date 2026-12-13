-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2b_P01_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:22:04.140635+00:00
-- url     : https://prove2.me/submissions/1c0b0687-ae8c-464d-95ca-e7eecf64f180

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

private theorem c4_B2b_sub_20_p0 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 58363023 58363023) (.lf 59552401 74567430)) (.spT (.lf 58060925 58060925) (.lf 59378101 74218830))) (.spC (.spT (.lf 57782267 57782267) (.lf 59146606 73871587)) (.spT (.lf 57524931 57524931) (.lf 58973663 73583348)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_20_p1 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 57287040 57287040) (.lf 58801331 73295885)) (.spT (.lf 57066928 57066928) (.lf 58686597 73066416))) (.spC (.spT (.lf 56863108 56863108) (.lf 58515054 72837730)) (.spT (.lf 56674253 56674253) (.lf 58400878 72580834)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_20_p2 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 56499171 56499171) (.lf 58288020 72383607)) (.spT (.lf 56336791 56336791) (.lf 58202720 72213008))) (.spC (.spT (.lf 56186148 56186148) (.lf 58089071 72014059)) (.spT (.lf 56046367 56046367) (.lf 58032371 71872309)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_20_p3 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 55916659 55916659) (.lf 57947817 71702926)) (.spT (.lf 55796305 55796305) (.lf 57891283 71561590))) (.spC (.spT (.lf 55684652 55684652) (.lf 57806537 71420419)) (.spT (.lf 55581102 55581102) (.lf 57750112 71307571)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_20_p4 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 55485112 55485112) (.lf 57727177 71202561)) (.spT (.lf 55396183 55396183) (.lf 57670830 71089868))) (.spC (.spT (.lf 55313858 55313858) (.lf 57642698 71005458)) (.spT (.lf 55237716 55237716) (.lf 57614566 70921062)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_20_p5 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 55167371 55167371) (.lf 57586420 70836569)) (.spT (.lf 55102466 55102466) (.lf 57558315 70752255))) (.spC (.spT (.lf 55042673 55042673) (.lf 57530211 70667928)) (.spT (.lf 54987687 54987687) (.lf 57530211 70611746)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_20_p6 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 54937227 54937227) (.lf 57502270 70556098)) (.spT (.lf 54891032 54891032) (.lf 57502270 70499944))) (.spC (.spT (.lf 54848861 54848861) (.lf 57502270 70443789)) (.spT (.lf 54810487 54810487) (.lf 57502270 70415712)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_20_p7 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 54775701 54775701) (.lf 57502270 70359557)) (.spT (.lf 54744309 54744309) (.lf 57502270 70331480))) (.spC (.spT (.lf 54716127 54716127) (.lf 57502270 70303403)) (.spT (.lf 54690988 54690988) (.lf 57530348 70275325)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_20 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 58363023 58363023) (.lf 59552401 74567430)) (.spT (.lf 58060925 58060925) (.lf 59378101 74218830))) (.spC (.spT (.lf 57782267 57782267) (.lf 59146606 73871587)) (.spT (.lf 57524931 57524931) (.lf 58973663 73583348)))) (.spC (.spC (.spT (.lf 57287040 57287040) (.lf 58801331 73295885)) (.spT (.lf 57066928 57066928) (.lf 58686597 73066416))) (.spC (.spT (.lf 56863108 56863108) (.lf 58515054 72837730)) (.spT (.lf 56674253 56674253) (.lf 58400878 72580834))))) (.spC (.spC (.spC (.spT (.lf 56499171 56499171) (.lf 58288020 72383607)) (.spT (.lf 56336791 56336791) (.lf 58202720 72213008))) (.spC (.spT (.lf 56186148 56186148) (.lf 58089071 72014059)) (.spT (.lf 56046367 56046367) (.lf 58032371 71872309)))) (.spC (.spC (.spT (.lf 55916659 55916659) (.lf 57947817 71702926)) (.spT (.lf 55796305 55796305) (.lf 57891283 71561590))) (.spC (.spT (.lf 55684652 55684652) (.lf 57806537 71420419)) (.spT (.lf 55581102 55581102) (.lf 57750112 71307571)))))) (.spC (.spC (.spC (.spC (.spT (.lf 55485112 55485112) (.lf 57727177 71202561)) (.spT (.lf 55396183 55396183) (.lf 57670830 71089868))) (.spC (.spT (.lf 55313858 55313858) (.lf 57642698 71005458)) (.spT (.lf 55237716 55237716) (.lf 57614566 70921062)))) (.spC (.spC (.spT (.lf 55167371 55167371) (.lf 57586420 70836569)) (.spT (.lf 55102466 55102466) (.lf 57558315 70752255))) (.spC (.spT (.lf 55042673 55042673) (.lf 57530211 70667928)) (.spT (.lf 54987687 54987687) (.lf 57530211 70611746))))) (.spC (.spC (.spC (.spT (.lf 54937227 54937227) (.lf 57502270 70556098)) (.spT (.lf 54891032 54891032) (.lf 57502270 70499944))) (.spC (.spT (.lf 54848861 54848861) (.lf 57502270 70443789)) (.spT (.lf 54810487 54810487) (.lf 57502270 70415712)))) (.spC (.spC (.spT (.lf 54775701 54775701) (.lf 57502270 70359557)) (.spT (.lf 54744309 54744309) (.lf 57502270 70331480))) (.spC (.spT (.lf 54716127 54716127) (.lf 57502270 70303403)) (.spT (.lf 54690988 54690988) (.lf 57530348 70275325))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩) (by decide +kernel) c4_B2b_sub_20_p0 c4_B2b_sub_20_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩) (by decide +kernel) c4_B2b_sub_20_p2 c4_B2b_sub_20_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩) (by decide +kernel) c4_B2b_sub_20_p4 c4_B2b_sub_20_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩) (by decide +kernel) c4_B2b_sub_20_p6 c4_B2b_sub_20_p7)))

private theorem c4_B2b_sub_21_p0 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 102082077 102082077) (.lf 105579501 133881906)) (.spT (.lf 101727806 101727806) (.lf 105476497 133418387))) (.spC (.spT (.lf 101454300 101454300) (.lf 105373593 133006922)) (.spT (.lf 101247628 101247628) (.lf 105373593 132749662)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_21_p1 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 101096748 101096748) (.lf 105373292 132544155)) (.spT (.lf 100992807 100992807) (.lf 105476296 132389649))) (.spC (.spT (.lf 100928629 100928629) (.lf 105579376 132286519)) (.spT (.lf 100898346 100898346) (.lf 105682531 132234942)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_21_p2 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 100897116 100897116) (.lf 105835054 132181094)) (.spT (.lf 100920911 100920911) (.lf 105990237 132181094))) (.spC (.spT (.lf 100966360 100966360) (.lf 106197325 132232721)) (.spT (.lf 101030620 101030620) (.lf 106353040 132284626)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_21_p3 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 101111283 101111283) (.lf 106612973 132388335)) (.spT (.lf 101206294 101206294) (.lf 106769297 132440443))) (.spC (.spT (.lf 101313892 101313892) (.lf 107030245 132596971)) (.spT (.lf 101432561 101432561) (.lf 107239493 132701595)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_21 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 102082077 102082077) (.lf 105579501 133881906)) (.spT (.lf 101727806 101727806) (.lf 105476497 133418387))) (.spC (.spT (.lf 101454300 101454300) (.lf 105373593 133006922)) (.spT (.lf 101247628 101247628) (.lf 105373593 132749662)))) (.spC (.spC (.spT (.lf 101096748 101096748) (.lf 105373292 132544155)) (.spT (.lf 100992807 100992807) (.lf 105476296 132389649))) (.spC (.spT (.lf 100928629 100928629) (.lf 105579376 132286519)) (.spT (.lf 100898346 100898346) (.lf 105682531 132234942))))) (.spC (.spC (.spC (.spT (.lf 100897116 100897116) (.lf 105835054 132181094)) (.spT (.lf 100920911 100920911) (.lf 105990237 132181094))) (.spC (.spT (.lf 100966360 100966360) (.lf 106197325 132232721)) (.spT (.lf 101030620 101030620) (.lf 106353040 132284626)))) (.spC (.spC (.spT (.lf 101111283 101111283) (.lf 106612973 132388335)) (.spT (.lf 101206294 101206294) (.lf 106769297 132440443))) (.spC (.spT (.lf 101313892 101313892) (.lf 107030245 132596971)) (.spT (.lf 101432561 101432561) (.lf 107239493 132701595)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩) (by decide +kernel) c4_B2b_sub_21_p0 c4_B2b_sub_21_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩) (by decide +kernel) c4_B2b_sub_21_p2 c4_B2b_sub_21_p3))

private theorem c4_B2b_sub_22_p0 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 166566300 214682514) (.lf 196502179 255364606)) (.spT (.lf 167299713 214503386) (.lf 197367403 255364606))) (.spC (.spT (.lf 167424512 213892645) (.lf 198429052 255748773)) (.spT (.lf 168408398 214229717) (.lf 199595138 256331816)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_22_p1 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 169395656 214757907) (.lf 200765222 257106821)) (.spT (.lf 170558175 216044213) (.lf 202143023 257894136))) (.spC (.spT (.lf 171560493 216788218) (.lf 203330955 258884080)) (.spT (.lf 172736716 217495352) (.lf 204724997 259879824)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_22 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 166566300 214682514) (.lf 196502179 255364606)) (.spT (.lf 167299713 214503386) (.lf 197367403 255364606))) (.spC (.spT (.lf 167424512 213892645) (.lf 198429052 255748773)) (.spT (.lf 168408398 214229717) (.lf 199595138 256331816)))) (.spC (.spC (.spT (.lf 169395656 214757907) (.lf 200765222 257106821)) (.spT (.lf 170558175 216044213) (.lf 202143023 257894136))) (.spC (.spT (.lf 171560493 216788218) (.lf 203330955 258884080)) (.spT (.lf 172736716 217495352) (.lf 204724997 259879824))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) c4_B2b_sub_22_p0 c4_B2b_sub_22_p1)

private theorem c4_B2b_sub_23_p0 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 315424104 424475885) (.lf 315424104 424475885)) (.lf 373835975 510633395)) (.spT (.spC (.lf 320391413 426798562) (.lf 320391413 426798562)) (.lf 379723156 514312883))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_23_p1 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.lf 325437568 429896924) (.lf 385703784 518789593)) (.spT (.lf 330562569 433432226) (.lf 391777859 523724779))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_23 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 315424104 424475885) (.lf 315424104 424475885)) (.lf 373835975 510633395)) (.spT (.spC (.lf 320391413 426798562) (.lf 320391413 426798562)) (.lf 379723156 514312883))) (.spC (.spT (.lf 325437568 429896924) (.lf 385703784 518789593)) (.spT (.lf 330562569 433432226) (.lf 391777859 523724779)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) c4_B2b_sub_23_p0 c4_B2b_sub_23_p1)

theorem c4_B2b_sub_24 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 604063119 878988658) (.lf 604063119 878988658)) (.lf 712627458 1073847729)) (.spT (.spC (.lf 622796375 891850132) (.lf 622796375 891850132)) (.lf 738129038 1093682291))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_25 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1140858136 1953963677) (.lf 1140858136 1953963677)) (.lf 1339723315 2445893332)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_bot_s0_3 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 64)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 64)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 58363023 58363023) (.lf 59552401 74567430)) (.spT (.lf 58060925 58060925) (.lf 59378101 74218830))) (.spC (.spT (.lf 57782267 57782267) (.lf 59146606 73871587)) (.spT (.lf 57524931 57524931) (.lf 58973663 73583348)))) (.spC (.spC (.spT (.lf 57287040 57287040) (.lf 58801331 73295885)) (.spT (.lf 57066928 57066928) (.lf 58686597 73066416))) (.spC (.spT (.lf 56863108 56863108) (.lf 58515054 72837730)) (.spT (.lf 56674253 56674253) (.lf 58400878 72580834))))) (.spC (.spC (.spC (.spT (.lf 56499171 56499171) (.lf 58288020 72383607)) (.spT (.lf 56336791 56336791) (.lf 58202720 72213008))) (.spC (.spT (.lf 56186148 56186148) (.lf 58089071 72014059)) (.spT (.lf 56046367 56046367) (.lf 58032371 71872309)))) (.spC (.spC (.spT (.lf 55916659 55916659) (.lf 57947817 71702926)) (.spT (.lf 55796305 55796305) (.lf 57891283 71561590))) (.spC (.spT (.lf 55684652 55684652) (.lf 57806537 71420419)) (.spT (.lf 55581102 55581102) (.lf 57750112 71307571)))))) (.spC (.spC (.spC (.spC (.spT (.lf 55485112 55485112) (.lf 57727177 71202561)) (.spT (.lf 55396183 55396183) (.lf 57670830 71089868))) (.spC (.spT (.lf 55313858 55313858) (.lf 57642698 71005458)) (.spT (.lf 55237716 55237716) (.lf 57614566 70921062)))) (.spC (.spC (.spT (.lf 55167371 55167371) (.lf 57586420 70836569)) (.spT (.lf 55102466 55102466) (.lf 57558315 70752255))) (.spC (.spT (.lf 55042673 55042673) (.lf 57530211 70667928)) (.spT (.lf 54987687 54987687) (.lf 57530211 70611746))))) (.spC (.spC (.spC (.spT (.lf 54937227 54937227) (.lf 57502270 70556098)) (.spT (.lf 54891032 54891032) (.lf 57502270 70499944))) (.spC (.spT (.lf 54848861 54848861) (.lf 57502270 70443789)) (.spT (.lf 54810487 54810487) (.lf 57502270 70415712)))) (.spC (.spC (.spT (.lf 54775701 54775701) (.lf 57502270 70359557)) (.spT (.lf 54744309 54744309) (.lf 57502270 70331480))) (.spC (.spT (.lf 54716127 54716127) (.lf 57502270 70303403)) (.spT (.lf 54690988 54690988) (.lf 57530348 70275325))))))) = true) ∧
    (evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 102082077 102082077) (.lf 105579501 133881906)) (.spT (.lf 101727806 101727806) (.lf 105476497 133418387))) (.spC (.spT (.lf 101454300 101454300) (.lf 105373593 133006922)) (.spT (.lf 101247628 101247628) (.lf 105373593 132749662)))) (.spC (.spC (.spT (.lf 101096748 101096748) (.lf 105373292 132544155)) (.spT (.lf 100992807 100992807) (.lf 105476296 132389649))) (.spC (.spT (.lf 100928629 100928629) (.lf 105579376 132286519)) (.spT (.lf 100898346 100898346) (.lf 105682531 132234942))))) (.spC (.spC (.spC (.spT (.lf 100897116 100897116) (.lf 105835054 132181094)) (.spT (.lf 100920911 100920911) (.lf 105990237 132181094))) (.spC (.spT (.lf 100966360 100966360) (.lf 106197325 132232721)) (.spT (.lf 101030620 101030620) (.lf 106353040 132284626)))) (.spC (.spC (.spT (.lf 101111283 101111283) (.lf 106612973 132388335)) (.spT (.lf 101206294 101206294) (.lf 106769297 132440443))) (.spC (.spT (.lf 101313892 101313892) (.lf 107030245 132596971)) (.spT (.lf 101432561 101432561) (.lf 107239493 132701595)))))) = true) ∧
    (evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 166566300 214682514) (.lf 196502179 255364606)) (.spT (.lf 167299713 214503386) (.lf 197367403 255364606))) (.spC (.spT (.lf 167424512 213892645) (.lf 198429052 255748773)) (.spT (.lf 168408398 214229717) (.lf 199595138 256331816)))) (.spC (.spC (.spT (.lf 169395656 214757907) (.lf 200765222 257106821)) (.spT (.lf 170558175 216044213) (.lf 202143023 257894136))) (.spC (.spT (.lf 171560493 216788218) (.lf 203330955 258884080)) (.spT (.lf 172736716 217495352) (.lf 204724997 259879824))))) = true) ∧
    (evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 315424104 424475885) (.lf 315424104 424475885)) (.lf 373835975 510633395)) (.spT (.spC (.lf 320391413 426798562) (.lf 320391413 426798562)) (.lf 379723156 514312883))) (.spC (.spT (.lf 325437568 429896924) (.lf 385703784 518789593)) (.spT (.lf 330562569 433432226) (.lf 391777859 523724779)))) = true) ∧
    (evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 604063119 878988658) (.lf 604063119 878988658)) (.lf 712627458 1073847729)) (.spT (.spC (.lf 622796375 891850132) (.lf 622796375 891850132)) (.lf 738129038 1093682291))) = true) ∧
    (evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1140858136 1953963677) (.lf 1140858136 1953963677)) (.lf 1339723315 2445893332)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 64)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 64)) (B.zero)))) = true) :=
  ⟨c4_B2b_sub_20, c4_B2b_sub_21, c4_B2b_sub_22, c4_B2b_sub_23, c4_B2b_sub_24, c4_B2b_sub_25, c4_B2b_bot_s0_3⟩

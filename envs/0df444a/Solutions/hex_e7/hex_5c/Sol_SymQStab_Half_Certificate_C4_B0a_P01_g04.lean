-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P01_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:30:04.581146+00:00
-- url     : https://prove2.me/submissions/623b8ca5-90ef-4283-9482-5943ebf375d1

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

private theorem c4_B0a_sub_33_p0 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 175211643 183951191) (.lf 175211643 183951191)) (.lf 245610336 245610336)) (.spT (.spC (.lf 175296778 183733602) (.spT (.lf 162746761 162746761) (.lf 175468301 183905126))) (.lf 246467832 246467832))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_33_p1 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 162905719 162905719) (.lf 175685093 184131767)) (.spT (.lf 163105980 163105980) (.lf 176027893 184303167))) (.lf 247536901 247536901)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_33_p2 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 163340535 163340535) (.lf 176372959 184702740)) (.spT (.lf 163603693 163603693) (.lf 176717269 184960973))) (.lf 248742378 248742378)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_33_p3 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 163890801 163890801) (.lf 177056244 185336783)) (.spT (.lf 164198024 164198024) (.lf 177402395 185682934))) (.lf 250036301 250036301)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_33_p4 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 164522177 164522177) (.lf 177923317 186116724)) (.spT (.lf 164860606 164860606) (.lf 178271163 186464571))) (.lf 251387090 251387090)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_33_p5 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 165211081 165211081) (.lf 178795671 186865777)) (.spT (.lf 165571719 165571719) (.lf 179145565 187303144))) (.lf 252773426 252773426)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_33_p6 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 165940928 165940928) (.lf 179670406 187723425)) (.spT (.lf 166317351 166317351) (.lf 180022011 188162932))) (.lf 254180643 254180643)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_33 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 175211643 183951191) (.lf 175211643 183951191)) (.lf 245610336 245610336)) (.spT (.spC (.lf 175296778 183733602) (.spT (.lf 162746761 162746761) (.lf 175468301 183905126))) (.lf 246467832 246467832))) (.spC (.spT (.spC (.spT (.lf 162905719 162905719) (.lf 175685093 184131767)) (.spT (.lf 163105980 163105980) (.lf 176027893 184303167))) (.lf 247536901 247536901)) (.spT (.spC (.spT (.lf 163340535 163340535) (.lf 176372959 184702740)) (.spT (.lf 163603693 163603693) (.lf 176717269 184960973))) (.lf 248742378 248742378)))) (.spC (.spC (.spT (.spC (.spT (.lf 163890801 163890801) (.lf 177056244 185336783)) (.spT (.lf 164198024 164198024) (.lf 177402395 185682934))) (.lf 250036301 250036301)) (.spT (.spC (.spT (.lf 164522177 164522177) (.lf 177923317 186116724)) (.spT (.lf 164860606 164860606) (.lf 178271163 186464571))) (.lf 251387090 251387090))) (.spC (.spT (.spC (.spT (.lf 165211081 165211081) (.lf 178795671 186865777)) (.spT (.lf 165571719 165571719) (.lf 179145565 187303144))) (.lf 252773426 252773426)) (.spT (.spC (.spT (.lf 165940928 165940928) (.lf 179670406 187723425)) (.spT (.lf 166317351 166317351) (.lf 180022011 188162932))) (.lf 254180643 254180643))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩) (by decide +kernel) c4_B0a_sub_33_p0 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩) (by decide +kernel) c4_B0a_sub_33_p1 c4_B0a_sub_33_p2)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩) (by decide +kernel) c4_B0a_sub_33_p3 c4_B0a_sub_33_p4) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩) (by decide +kernel) c4_B0a_sub_33_p5 c4_B0a_sub_33_p6)))

private theorem c4_B0a_sub_34_p0 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 300046077 326113238) (.lf 330373314 362247819)) (.spT (.lf 301156833 327028461) (.lf 332310988 364024020))) (.spC (.lf 451645355 512327801) (.lf 451645355 512327801))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_34_p1 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 302780105 328708282) (.lf 334102185 365903252)) (.spT (.lf 304855973 330416655) (.lf 336392798 367866634))) (.spC (.lf 457637701 518138082) (.lf 457637701 518138082))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_34_p2 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 306798244 332263669) (.lf 338535994 369952247)) (.spT (.lf 308752373 334179895) (.lf 340692274 372108527))) (.spC (.lf 465510797 526021474) (.lf 465510797 526021474))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_34_p3 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 310757767 335992547) (.lf 342905123 374167531)) (.spT (.lf 312734211 337930654) (.lf 345086026 376348435))) (.lf 470324687 531249796)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_34 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 300046077 326113238) (.lf 330373314 362247819)) (.spT (.lf 301156833 327028461) (.lf 332310988 364024020))) (.spC (.lf 451645355 512327801) (.lf 451645355 512327801))) (.spT (.spC (.spT (.lf 302780105 328708282) (.lf 334102185 365903252)) (.spT (.lf 304855973 330416655) (.lf 336392798 367866634))) (.spC (.lf 457637701 518138082) (.lf 457637701 518138082)))) (.spC (.spT (.spC (.spT (.lf 306798244 332263669) (.lf 338535994 369952247)) (.spT (.lf 308752373 334179895) (.lf 340692274 372108527))) (.spC (.lf 465510797 526021474) (.lf 465510797 526021474))) (.spT (.spC (.spT (.lf 310757767 335992547) (.lf 342905123 374167531)) (.spT (.lf 312734211 337930654) (.lf 345086026 376348435))) (.lf 470324687 531249796)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩) (by decide +kernel) c4_B0a_sub_34_p0 c4_B0a_sub_34_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩) (by decide +kernel) c4_B0a_sub_34_p2 c4_B0a_sub_34_p3))

private theorem c4_B0a_sub_35_p0 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 569476915 669332768) (.lf 625691374 749988297)) (.spT (.lf 578445055 677300172) (.lf 635544782 759225866))) (.spC (.lf 854385783 1096600067) (.lf 854385783 1096600067))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_35_p1 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 585033849 686013889) (.lf 645554592 769229911)) (.spT (.lf 593671160 694316132) (.lf 655085418 778760737))) (.spC (.lf 881509141 1125753065) (.lf 881509141 1125753065))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_35 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 569476915 669332768) (.lf 625691374 749988297)) (.spT (.lf 578445055 677300172) (.lf 635544782 759225866))) (.spC (.lf 854385783 1096600067) (.lf 854385783 1096600067))) (.spT (.spC (.spT (.lf 585033849 686013889) (.lf 645554592 769229911)) (.spT (.lf 593671160 694316132) (.lf 655085418 778760737))) (.spC (.lf 881509141 1125753065) (.lf 881509141 1125753065)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) c4_B0a_sub_35_p0 c4_B0a_sub_35_p1)

theorem c4_B0a_sub_36 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 1066110788 1473975427) (.lf 1066110788 1473975427)) (.lf 1171349192 1679876653)) (.spT (.lf 1099888555 1509284430) (.lf 1312313384 1934134086))) (.spC (.lf 1590711141 2634267162) (.spT (.lf 1519207904 2409553970) (.lf 1617119432 2662228881)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_bot_s0_3 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 64)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 64)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B0a_sub_38_p0 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208923698954754658805728935936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spC (.spT (.lf 16104600 16104600) (.lf 18265856 18351655)) (.spT (.lf 16057865 16057865) (.lf 18221327 18298220))) (.spT (.lf 15988436 15988436) (.lf 18159064 18235957))) (.spC (.lf 26957001 27122133) (.lf 26957001 27122133))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_38_p1 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423208923698954754658805728935936, 0, true⟩ ⟨6277101735386680763835789423208943041767868492872524234752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15897098 15897098) (.lf 18071041 18148256)) (.spT (.lf 15807142 15807142) (.lf 17982933 18060148))) (.spC (.lf 26804128 27012735) (.lf 26804128 27012735))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_38_p2 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423208943041767868492872524234752, 0, true⟩ ⟨6277101735386680763835789423208962384580982326939319533568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15718536 15718536) (.lf 17886956 17966526)) (.spT (.lf 15631251 15631251) (.lf 17799957 17879528))) (.spC (.lf 26595664 26814348) (.spT (.lf 24489400 24489400) (.lf 26621636 26788376)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_38_p3 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423208962384580982326939319533568, 0, true⟩ ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15545257 15545257) (.lf 19978422 19978422)) (.spT (.lf 15460525 15460525) (.lf 19897768 19897768))) (.spC (.spT (.lf 24411587 24411587) (.lf 26539530 26707969)) (.spT (.lf 24335011 24335011) (.lf 26474831 26643270)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_38_p4 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423209001070207209995072910131200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15377028 15377028) (.lf 19818335 19818335)) (.spT (.lf 15294738 15294738) (.lf 19740098 19740098))) (.spC (.spT (.lf 24259643 24259643) (.lf 26396872 26567239)) (.spT (.lf 24185459 24185459) (.lf 26319763 26490130)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_38_p5 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209001070207209995072910131200, 0, true⟩ ⟨6277101735386680763835789423209020413020323829139705430016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15213630 15213630) (.lf 19663031 19663031)) (.spT (.lf 15133679 15133679) (.lf 19587107 19587107))) (.spC (.spT (.lf 24112431 24112431) (.lf 26251303 26421177)) (.spT (.lf 24040534 24040534) (.lf 26174469 26344344)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_38_p6 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209020413020323829139705430016, 0, true⟩ ⟨6277101735386680763835789423209039755833437663206500728832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15054859 15054859) (.lf 19512302 19512302)) (.spT (.lf 14977148 14977148) (.lf 19438594 19438594))) (.spC (.spT (.lf 23969745 23969745) (.lf 26123493 26278077)) (.spT (.lf 23900039 23900039) (.lf 26047183 26214485)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_38_p7 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209039755833437663206500728832, 0, true⟩ ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14900520 14900520) (.lf 19365957 19365957)) (.spT (.lf 14824955 14824955) (.lf 19294371 19294371))) (.spC (.spT (.lf 23831394 23831394) (.lf 25974075 26135302)) (.spT (.lf 23763787 23763787) (.lf 25897756 26058983)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_38 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 16104600 16104600) (.lf 18265856 18351655)) (.spT (.lf 16057865 16057865) (.lf 18221327 18298220))) (.spT (.lf 15988436 15988436) (.lf 18159064 18235957))) (.spC (.lf 26957001 27122133) (.lf 26957001 27122133))) (.spT (.spC (.spT (.lf 15897098 15897098) (.lf 18071041 18148256)) (.spT (.lf 15807142 15807142) (.lf 17982933 18060148))) (.spC (.lf 26804128 27012735) (.lf 26804128 27012735)))) (.spC (.spT (.spC (.spT (.lf 15718536 15718536) (.lf 17886956 17966526)) (.spT (.lf 15631251 15631251) (.lf 17799957 17879528))) (.spC (.lf 26595664 26814348) (.spT (.lf 24489400 24489400) (.lf 26621636 26788376)))) (.spT (.spC (.spT (.lf 15545257 15545257) (.lf 19978422 19978422)) (.spT (.lf 15460525 15460525) (.lf 19897768 19897768))) (.spC (.spT (.lf 24411587 24411587) (.lf 26539530 26707969)) (.spT (.lf 24335011 24335011) (.lf 26474831 26643270)))))) (.spC (.spC (.spT (.spC (.spT (.lf 15377028 15377028) (.lf 19818335 19818335)) (.spT (.lf 15294738 15294738) (.lf 19740098 19740098))) (.spC (.spT (.lf 24259643 24259643) (.lf 26396872 26567239)) (.spT (.lf 24185459 24185459) (.lf 26319763 26490130)))) (.spT (.spC (.spT (.lf 15213630 15213630) (.lf 19663031 19663031)) (.spT (.lf 15133679 15133679) (.lf 19587107 19587107))) (.spC (.spT (.lf 24112431 24112431) (.lf 26251303 26421177)) (.spT (.lf 24040534 24040534) (.lf 26174469 26344344))))) (.spC (.spT (.spC (.spT (.lf 15054859 15054859) (.lf 19512302 19512302)) (.spT (.lf 14977148 14977148) (.lf 19438594 19438594))) (.spC (.spT (.lf 23969745 23969745) (.lf 26123493 26278077)) (.spT (.lf 23900039 23900039) (.lf 26047183 26214485)))) (.spT (.spC (.spT (.lf 14900520 14900520) (.lf 19365957 19365957)) (.spT (.lf 14824955 14824955) (.lf 19294371 19294371))) (.spC (.spT (.lf 23831394 23831394) (.lf 25974075 26135302)) (.spT (.lf 23763787 23763787) (.lf 25897756 26058983))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208943041767868492872524234752, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208923698954754658805728935936, 0, true⟩) (by decide +kernel) c4_B0a_sub_38_p0 c4_B0a_sub_38_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208962384580982326939319533568, 0, true⟩) (by decide +kernel) c4_B0a_sub_38_p2 c4_B0a_sub_38_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209020413020323829139705430016, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209001070207209995072910131200, 0, true⟩) (by decide +kernel) c4_B0a_sub_38_p4 c4_B0a_sub_38_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209039755833437663206500728832, 0, true⟩) (by decide +kernel) c4_B0a_sub_38_p6 c4_B0a_sub_38_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 175211643 183951191) (.lf 175211643 183951191)) (.lf 245610336 245610336)) (.spT (.spC (.lf 175296778 183733602) (.spT (.lf 162746761 162746761) (.lf 175468301 183905126))) (.lf 246467832 246467832))) (.spC (.spT (.spC (.spT (.lf 162905719 162905719) (.lf 175685093 184131767)) (.spT (.lf 163105980 163105980) (.lf 176027893 184303167))) (.lf 247536901 247536901)) (.spT (.spC (.spT (.lf 163340535 163340535) (.lf 176372959 184702740)) (.spT (.lf 163603693 163603693) (.lf 176717269 184960973))) (.lf 248742378 248742378)))) (.spC (.spC (.spT (.spC (.spT (.lf 163890801 163890801) (.lf 177056244 185336783)) (.spT (.lf 164198024 164198024) (.lf 177402395 185682934))) (.lf 250036301 250036301)) (.spT (.spC (.spT (.lf 164522177 164522177) (.lf 177923317 186116724)) (.spT (.lf 164860606 164860606) (.lf 178271163 186464571))) (.lf 251387090 251387090))) (.spC (.spT (.spC (.spT (.lf 165211081 165211081) (.lf 178795671 186865777)) (.spT (.lf 165571719 165571719) (.lf 179145565 187303144))) (.lf 252773426 252773426)) (.spT (.spC (.spT (.lf 165940928 165940928) (.lf 179670406 187723425)) (.spT (.lf 166317351 166317351) (.lf 180022011 188162932))) (.lf 254180643 254180643))))) = true) ∧
    (evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 300046077 326113238) (.lf 330373314 362247819)) (.spT (.lf 301156833 327028461) (.lf 332310988 364024020))) (.spC (.lf 451645355 512327801) (.lf 451645355 512327801))) (.spT (.spC (.spT (.lf 302780105 328708282) (.lf 334102185 365903252)) (.spT (.lf 304855973 330416655) (.lf 336392798 367866634))) (.spC (.lf 457637701 518138082) (.lf 457637701 518138082)))) (.spC (.spT (.spC (.spT (.lf 306798244 332263669) (.lf 338535994 369952247)) (.spT (.lf 308752373 334179895) (.lf 340692274 372108527))) (.spC (.lf 465510797 526021474) (.lf 465510797 526021474))) (.spT (.spC (.spT (.lf 310757767 335992547) (.lf 342905123 374167531)) (.spT (.lf 312734211 337930654) (.lf 345086026 376348435))) (.lf 470324687 531249796)))) = true) ∧
    (evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 569476915 669332768) (.lf 625691374 749988297)) (.spT (.lf 578445055 677300172) (.lf 635544782 759225866))) (.spC (.lf 854385783 1096600067) (.lf 854385783 1096600067))) (.spT (.spC (.spT (.lf 585033849 686013889) (.lf 645554592 769229911)) (.spT (.lf 593671160 694316132) (.lf 655085418 778760737))) (.spC (.lf 881509141 1125753065) (.lf 881509141 1125753065)))) = true) ∧
    (evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 1066110788 1473975427) (.lf 1066110788 1473975427)) (.lf 1171349192 1679876653)) (.spT (.lf 1099888555 1509284430) (.lf 1312313384 1934134086))) (.spC (.lf 1590711141 2634267162) (.spT (.lf 1519207904 2409553970) (.lf 1617119432 2662228881)))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 64)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 64)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 16104600 16104600) (.lf 18265856 18351655)) (.spT (.lf 16057865 16057865) (.lf 18221327 18298220))) (.spT (.lf 15988436 15988436) (.lf 18159064 18235957))) (.spC (.lf 26957001 27122133) (.lf 26957001 27122133))) (.spT (.spC (.spT (.lf 15897098 15897098) (.lf 18071041 18148256)) (.spT (.lf 15807142 15807142) (.lf 17982933 18060148))) (.spC (.lf 26804128 27012735) (.lf 26804128 27012735)))) (.spC (.spT (.spC (.spT (.lf 15718536 15718536) (.lf 17886956 17966526)) (.spT (.lf 15631251 15631251) (.lf 17799957 17879528))) (.spC (.lf 26595664 26814348) (.spT (.lf 24489400 24489400) (.lf 26621636 26788376)))) (.spT (.spC (.spT (.lf 15545257 15545257) (.lf 19978422 19978422)) (.spT (.lf 15460525 15460525) (.lf 19897768 19897768))) (.spC (.spT (.lf 24411587 24411587) (.lf 26539530 26707969)) (.spT (.lf 24335011 24335011) (.lf 26474831 26643270)))))) (.spC (.spC (.spT (.spC (.spT (.lf 15377028 15377028) (.lf 19818335 19818335)) (.spT (.lf 15294738 15294738) (.lf 19740098 19740098))) (.spC (.spT (.lf 24259643 24259643) (.lf 26396872 26567239)) (.spT (.lf 24185459 24185459) (.lf 26319763 26490130)))) (.spT (.spC (.spT (.lf 15213630 15213630) (.lf 19663031 19663031)) (.spT (.lf 15133679 15133679) (.lf 19587107 19587107))) (.spC (.spT (.lf 24112431 24112431) (.lf 26251303 26421177)) (.spT (.lf 24040534 24040534) (.lf 26174469 26344344))))) (.spC (.spT (.spC (.spT (.lf 15054859 15054859) (.lf 19512302 19512302)) (.spT (.lf 14977148 14977148) (.lf 19438594 19438594))) (.spC (.spT (.lf 23969745 23969745) (.lf 26123493 26278077)) (.spT (.lf 23900039 23900039) (.lf 26047183 26214485)))) (.spT (.spC (.spT (.lf 14900520 14900520) (.lf 19365957 19365957)) (.spT (.lf 14824955 14824955) (.lf 19294371 19294371))) (.spC (.spT (.lf 23831394 23831394) (.lf 25974075 26135302)) (.spT (.lf 23763787 23763787) (.lf 25897756 26058983))))))) = true) :=
  ⟨c4_B0a_sub_33, c4_B0a_sub_34, c4_B0a_sub_35, c4_B0a_sub_36, c4_B0a_bot_s0_3, c4_B0a_sub_38⟩

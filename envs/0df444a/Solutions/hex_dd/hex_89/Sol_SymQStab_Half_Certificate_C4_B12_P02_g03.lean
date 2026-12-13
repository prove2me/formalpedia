-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B12_P02_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:33:42.949901+00:00
-- url     : https://prove2.me/submissions/f0de6a15-e200-4091-b0c6-079616a50e51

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
import Definitions.hex_b9.hex_4d.Def_YuHalf_Cert_Data_C4_B12_Base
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

private theorem c4_B12_sub_72_p0 :
    evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 38201871 54035599) (.lf 38201871 54035599)) (.spC (.lf 38239214 53792869) (.lf 38239214 53792869))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_72_p1 :
    evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 38276557 53549884) (.lf 38276557 53549884)) (.spC (.lf 38351389 53325388) (.spT (.lf 33857085 47126995) (.lf 38351389 53269210)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_72_p2 :
    evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33873376 47011936) (.lf 38369841 53157106)) (.spT (.lf 33906471 46912210) (.lf 38407330 53063384))) (.spC (.spT (.lf 33923019 46815394) (.lf 38426075 52969570)) (.spT (.lf 33972759 46712465) (.lf 38482418 52875665)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_72_p3 :
    evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33989332 46615378) (.lf 38501190 52781584)) (.spT (.lf 34039145 46512298) (.lf 38557616 52687541))) (.spC (.spT (.lf 34055790 46433916) (.lf 38576470 52612178)) (.spT (.lf 34105725 46330584) (.lf 38633034 52517905)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_72_p4 :
    evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34138149 46248038) (.lf 38669762 52441242)) (.spT (.lf 34188181 46163397) (.lf 38726435 52365678))) (.spC (.spT (.lf 34204858 46084734) (.lf 38745326 52290040)) (.spT (.lf 34255012 46018824) (.lf 38802137 52233229)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_72_p5 :
    evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34288407 45937082) (.lf 38839965 52157545)) (.spT (.lf 34338683 45852027) (.lf 38896915 52081611))) (.spC (.spT (.lf 34236796 45785901) (.lf 38953865 52024606)) (.spT (.lf 34286996 45719636) (.lf 39010982 51967489)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_72_p6 :
    evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34337299 45652957) (.lf 39068216 51909976)) (.spT (.lf 34387647 45586498) (.lf 39125500 51852691))) (.spC (.spT (.lf 34438036 45519966) (.lf 39182832 51795341)) (.spT (.lf 34488507 45472486) (.lf 39240257 51757058)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_72_p7 :
    evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34538921 45405911) (.lf 39297617 51699670)) (.spT (.lf 34589564 45358269) (.lf 39355238 51661256))) (.spC (.spT (.lf 34640307 45291270) (.lf 39412972 51603503)) (.spT (.lf 34708030 45240402) (.lf 39490025 51564977)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_72 :
    evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 38201871 54035599) (.lf 38201871 54035599)) (.spC (.lf 38239214 53792869) (.lf 38239214 53792869))) (.spC (.spC (.lf 38276557 53549884) (.lf 38276557 53549884)) (.spC (.lf 38351389 53325388) (.spT (.lf 33857085 47126995) (.lf 38351389 53269210))))) (.spC (.spC (.spC (.spT (.lf 33873376 47011936) (.lf 38369841 53157106)) (.spT (.lf 33906471 46912210) (.lf 38407330 53063384))) (.spC (.spT (.lf 33923019 46815394) (.lf 38426075 52969570)) (.spT (.lf 33972759 46712465) (.lf 38482418 52875665)))) (.spC (.spC (.spT (.lf 33989332 46615378) (.lf 38501190 52781584)) (.spT (.lf 34039145 46512298) (.lf 38557616 52687541))) (.spC (.spT (.lf 34055790 46433916) (.lf 38576470 52612178)) (.spT (.lf 34105725 46330584) (.lf 38633034 52517905)))))) (.spC (.spC (.spC (.spC (.spT (.lf 34138149 46248038) (.lf 38669762 52441242)) (.spT (.lf 34188181 46163397) (.lf 38726435 52365678))) (.spC (.spT (.lf 34204858 46084734) (.lf 38745326 52290040)) (.spT (.lf 34255012 46018824) (.lf 38802137 52233229)))) (.spC (.spC (.spT (.lf 34288407 45937082) (.lf 38839965 52157545)) (.spT (.lf 34338683 45852027) (.lf 38896915 52081611))) (.spC (.spT (.lf 34236796 45785901) (.lf 38953865 52024606)) (.spT (.lf 34286996 45719636) (.lf 39010982 51967489))))) (.spC (.spC (.spC (.spT (.lf 34337299 45652957) (.lf 39068216 51909976)) (.spT (.lf 34387647 45586498) (.lf 39125500 51852691))) (.spC (.spT (.lf 34438036 45519966) (.lf 39182832 51795341)) (.spT (.lf 34488507 45472486) (.lf 39240257 51757058)))) (.spC (.spC (.spT (.lf 34538921 45405911) (.lf 39297617 51699670)) (.spT (.lf 34589564 45358269) (.lf 39355238 51661256))) (.spC (.spT (.lf 34640307 45291270) (.lf 39412972 51603503)) (.spT (.lf 34708030 45240402) (.lf 39490025 51564977))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩) (by decide +kernel) c4_B12_sub_72_p0 c4_B12_sub_72_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩) (by decide +kernel) c4_B12_sub_72_p2 c4_B12_sub_72_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩) (by decide +kernel) c4_B12_sub_72_p4 c4_B12_sub_72_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩) (by decide +kernel) c4_B12_sub_72_p6 c4_B12_sub_72_p7)))

private theorem c4_B12_sub_73_p0 :
    evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 55492909 78777112) (.lf 64281379 91080969)) (.spT (.lf 55628589 78464128) (.lf 64438546 90798068))) (.spC (.spT (.lf 55845995 78227201) (.lf 64690383 90609345)) (.spT (.lf 56009766 77969564) (.lf 64880091 90388019)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_73_p1 :
    evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 56175046 77710156) (.lf 65071546 90165256)) (.spT (.lf 56394909 77534066) (.lf 65326230 90037915))) (.spC (.spT (.lf 56587855 77555829) (.lf 65549732 89846404)) (.spT (.lf 56781554 77385544) (.lf 65774108 89718189)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_73_p2 :
    evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 56998699 77206580) (.lf 66025642 89586387)) (.spT (.lf 57147970 77081409) (.lf 66348664 89521783))) (.spC (.spT (.lf 57371534 76935613) (.lf 66608221 89424655)) (.spT (.lf 57596080 76919574) (.lf 66868919 89326893)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_73_p3 :
    evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 57850948 76799362) (.lf 67164819 89261585)) (.spT (.lf 58105798 76810471) (.lf 67460700 89195834))) (.spC (.spT (.lf 58257560 76749642) (.lf 67790616 89195576)) (.spT (.lf 58485574 76634599) (.lf 68055941 89129244)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_73 :
    evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 55492909 78777112) (.lf 64281379 91080969)) (.spT (.lf 55628589 78464128) (.lf 64438546 90798068))) (.spC (.spT (.lf 55845995 78227201) (.lf 64690383 90609345)) (.spT (.lf 56009766 77969564) (.lf 64880091 90388019)))) (.spC (.spC (.spT (.lf 56175046 77710156) (.lf 65071546 90165256)) (.spT (.lf 56394909 77534066) (.lf 65326230 90037915))) (.spC (.spT (.lf 56587855 77555829) (.lf 65549732 89846404)) (.spT (.lf 56781554 77385544) (.lf 65774108 89718189))))) (.spC (.spC (.spC (.spT (.lf 56998699 77206580) (.lf 66025642 89586387)) (.spT (.lf 57147970 77081409) (.lf 66348664 89521783))) (.spC (.spT (.lf 57371534 76935613) (.lf 66608221 89424655)) (.spT (.lf 57596080 76919574) (.lf 66868919 89326893)))) (.spC (.spC (.spT (.lf 57850948 76799362) (.lf 67164819 89261585)) (.spT (.lf 58105798 76810471) (.lf 67460700 89195834))) (.spC (.spT (.lf 58257560 76749642) (.lf 67790616 89195576)) (.spT (.lf 58485574 76634599) (.lf 68055941 89129244)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) c4_B12_sub_73_p0 c4_B12_sub_73_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) c4_B12_sub_73_p2 c4_B12_sub_73_p3))

private theorem c4_B12_sub_74_p0 :
    evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 99039208 140399146) (.lf 116302923 164931793)) (.spT (.lf 100012088 139815417) (.lf 117445388 164589054))) (.spC (.spT (.lf 100892851 139253158) (.lf 118479679 164244965)) (.spT (.lf 101882968 139242712) (.lf 119642384 164012424)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_74_p1 :
    evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 102877610 139343673) (.lf 120810405 163883286)) (.spT (.lf 103512240 139078510) (.lf 122115822 163883286))) (.spC (.spT (.lf 104528616 138953746) (.lf 123314865 164002078)) (.spT (.lf 106248158 139754369) (.lf 124768479 164123212)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_74 :
    evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 99039208 140399146) (.lf 116302923 164931793)) (.spT (.lf 100012088 139815417) (.lf 117445388 164589054))) (.spC (.spT (.lf 100892851 139253158) (.lf 118479679 164244965)) (.spT (.lf 101882968 139242712) (.lf 119642384 164012424)))) (.spC (.spC (.spT (.lf 102877610 139343673) (.lf 120810405 163883286)) (.spT (.lf 103512240 139078510) (.lf 122115822 163883286))) (.spC (.spT (.lf 104528616 138953746) (.lf 123314865 164002078)) (.spT (.lf 106248158 139754369) (.lf 124768479 164123212))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) c4_B12_sub_74_p0 c4_B12_sub_74_p1)

theorem c4_B12_sub_75 :
    evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 186220872 263550607) (.lf 220706219 312692226)) (.spT (.lf 189893868 262805380) (.lf 225059399 312256908))) (.spC (.spT (.lf 194385772 263194980) (.lf 230383138 312691357)) (.spT (.lf 198535073 263853034) (.lf 235846769 313601962)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_76 :
    evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 361390124 509690656) (.lf 361390124 509690656)) (.lf 428314221 606730597)) (.spT (.spC (.lf 377482661 510777086) (.lf 377482661 510777086)) (.lf 519367096 706962971))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_77 :
    evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.lf 707274966 995056114) (.lf 707274966 995056114)) (.spC (.lf 965954237 1374888967) (.lf 965954237 1374888967))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_78 :
    evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1207036163 1739117246) (.lf 1320518195 1914498569)) (.lf 1756652645 2592929935)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_bot_s1_3 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 4)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 4)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 38201871 54035599) (.lf 38201871 54035599)) (.spC (.lf 38239214 53792869) (.lf 38239214 53792869))) (.spC (.spC (.lf 38276557 53549884) (.lf 38276557 53549884)) (.spC (.lf 38351389 53325388) (.spT (.lf 33857085 47126995) (.lf 38351389 53269210))))) (.spC (.spC (.spC (.spT (.lf 33873376 47011936) (.lf 38369841 53157106)) (.spT (.lf 33906471 46912210) (.lf 38407330 53063384))) (.spC (.spT (.lf 33923019 46815394) (.lf 38426075 52969570)) (.spT (.lf 33972759 46712465) (.lf 38482418 52875665)))) (.spC (.spC (.spT (.lf 33989332 46615378) (.lf 38501190 52781584)) (.spT (.lf 34039145 46512298) (.lf 38557616 52687541))) (.spC (.spT (.lf 34055790 46433916) (.lf 38576470 52612178)) (.spT (.lf 34105725 46330584) (.lf 38633034 52517905)))))) (.spC (.spC (.spC (.spC (.spT (.lf 34138149 46248038) (.lf 38669762 52441242)) (.spT (.lf 34188181 46163397) (.lf 38726435 52365678))) (.spC (.spT (.lf 34204858 46084734) (.lf 38745326 52290040)) (.spT (.lf 34255012 46018824) (.lf 38802137 52233229)))) (.spC (.spC (.spT (.lf 34288407 45937082) (.lf 38839965 52157545)) (.spT (.lf 34338683 45852027) (.lf 38896915 52081611))) (.spC (.spT (.lf 34236796 45785901) (.lf 38953865 52024606)) (.spT (.lf 34286996 45719636) (.lf 39010982 51967489))))) (.spC (.spC (.spC (.spT (.lf 34337299 45652957) (.lf 39068216 51909976)) (.spT (.lf 34387647 45586498) (.lf 39125500 51852691))) (.spC (.spT (.lf 34438036 45519966) (.lf 39182832 51795341)) (.spT (.lf 34488507 45472486) (.lf 39240257 51757058)))) (.spC (.spC (.spT (.lf 34538921 45405911) (.lf 39297617 51699670)) (.spT (.lf 34589564 45358269) (.lf 39355238 51661256))) (.spC (.spT (.lf 34640307 45291270) (.lf 39412972 51603503)) (.spT (.lf 34708030 45240402) (.lf 39490025 51564977))))))) = true) ∧
    (evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 55492909 78777112) (.lf 64281379 91080969)) (.spT (.lf 55628589 78464128) (.lf 64438546 90798068))) (.spC (.spT (.lf 55845995 78227201) (.lf 64690383 90609345)) (.spT (.lf 56009766 77969564) (.lf 64880091 90388019)))) (.spC (.spC (.spT (.lf 56175046 77710156) (.lf 65071546 90165256)) (.spT (.lf 56394909 77534066) (.lf 65326230 90037915))) (.spC (.spT (.lf 56587855 77555829) (.lf 65549732 89846404)) (.spT (.lf 56781554 77385544) (.lf 65774108 89718189))))) (.spC (.spC (.spC (.spT (.lf 56998699 77206580) (.lf 66025642 89586387)) (.spT (.lf 57147970 77081409) (.lf 66348664 89521783))) (.spC (.spT (.lf 57371534 76935613) (.lf 66608221 89424655)) (.spT (.lf 57596080 76919574) (.lf 66868919 89326893)))) (.spC (.spC (.spT (.lf 57850948 76799362) (.lf 67164819 89261585)) (.spT (.lf 58105798 76810471) (.lf 67460700 89195834))) (.spC (.spT (.lf 58257560 76749642) (.lf 67790616 89195576)) (.spT (.lf 58485574 76634599) (.lf 68055941 89129244)))))) = true) ∧
    (evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 99039208 140399146) (.lf 116302923 164931793)) (.spT (.lf 100012088 139815417) (.lf 117445388 164589054))) (.spC (.spT (.lf 100892851 139253158) (.lf 118479679 164244965)) (.spT (.lf 101882968 139242712) (.lf 119642384 164012424)))) (.spC (.spC (.spT (.lf 102877610 139343673) (.lf 120810405 163883286)) (.spT (.lf 103512240 139078510) (.lf 122115822 163883286))) (.spC (.spT (.lf 104528616 138953746) (.lf 123314865 164002078)) (.spT (.lf 106248158 139754369) (.lf 124768479 164123212))))) = true) ∧
    (evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 186220872 263550607) (.lf 220706219 312692226)) (.spT (.lf 189893868 262805380) (.lf 225059399 312256908))) (.spC (.spT (.lf 194385772 263194980) (.lf 230383138 312691357)) (.spT (.lf 198535073 263853034) (.lf 235846769 313601962)))) = true) ∧
    (evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 361390124 509690656) (.lf 361390124 509690656)) (.lf 428314221 606730597)) (.spT (.spC (.lf 377482661 510777086) (.lf 377482661 510777086)) (.lf 519367096 706962971))) = true) ∧
    (evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.lf 707274966 995056114) (.lf 707274966 995056114)) (.spC (.lf 965954237 1374888967) (.lf 965954237 1374888967))) = true) ∧
    (evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1207036163 1739117246) (.lf 1320518195 1914498569)) (.lf 1756652645 2592929935)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 4)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 4)) (B.ofRat 1 16)))) = true) :=
  ⟨c4_B12_sub_72, c4_B12_sub_73, c4_B12_sub_74, c4_B12_sub_75, c4_B12_sub_76, c4_B12_sub_77, c4_B12_sub_78, c4_B12_bot_s1_3⟩

-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P12_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:34:09.152128+00:00
-- url     : https://prove2.me/submissions/95a2dec8-95e0-4640-9268-d7242e04ef8a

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

private theorem c4_B0a_sub_173_p0 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59016537 59016537) (.lf 69316811 69316811)) (.spT (.lf 59038521 59038521) (.lf 69357925 69357925))) (.spC (.spT (.lf 79617085 79617085) (.lf 84266445 85252448)) (.spT (.lf 79677330 79677330) (.lf 84348817 85334820)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_173_p1 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59062839 59062839) (.lf 69401629 69401629)) (.spT (.lf 59089448 59089448) (.lf 69447873 69447873))) (.spC (.spT (.lf 79740418 79740418) (.lf 84390003 85376279)) (.spT (.lf 79806298 79806298) (.lf 84472495 85458771)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_173_p2 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59118303 59118303) (.lf 69496612 69496612)) (.spT (.lf 59149365 59149365) (.lf 69547802 69547802))) (.spC (.spT (.lf 79874922 79874922) (.lf 84554988 85541537)) (.spT (.lf 79946240 79946240) (.lf 84637602 85624150)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_173_p3 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59182593 59182593) (.lf 69601401 69601401)) (.spT (.lf 59217950 59217950) (.lf 69657366 69657366))) (.spC (.spT (.lf 80020208 80020208) (.lf 84720296 85670897)) (.spT (.lf 80096782 80096782) (.lf 84844459 85795060)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_173_p4 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59255398 59255398) (.lf 69715659 69715659)) (.spT (.lf 59294903 59294903) (.lf 69776241 69776241))) (.spC (.spT (.lf 80175919 80175919) (.lf 84927175 85867970)) (.spT (.lf 80257580 80257580) (.lf 85010112 85950906)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_173_p5 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59336431 59336431) (.lf 69839077 69839077)) (.spT (.lf 59379948 59379948) (.lf 69904131 69904131))) (.spC (.spT (.lf 80341724 80341724) (.lf 85155927 86065638)) (.spT (.lf 80428314 80428314) (.lf 85197548 86148880)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_173_p6 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59425424 59425424) (.lf 69971369 69971369)) (.spT (.lf 59472828 59472828) (.lf 70040759 70040759))) (.spC (.spT (.lf 80517315 80517315) (.lf 85322390 86237584)) (.spT (.lf 80608691 80608691) (.lf 85405834 86321029)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_173_p7 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59522131 59522131) (.lf 70112269 70112269)) (.spT (.lf 59573304 59573304) (.lf 70185870 70185870))) (.spC (.spT (.lf 80702408 80702408) (.lf 85530920 86446482)) (.spT (.lf 80798436 80798436) (.lf 85614528 86530090)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_173 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 59016537 59016537) (.lf 69316811 69316811)) (.spT (.lf 59038521 59038521) (.lf 69357925 69357925))) (.spC (.spT (.lf 79617085 79617085) (.lf 84266445 85252448)) (.spT (.lf 79677330 79677330) (.lf 84348817 85334820)))) (.spT (.spC (.spT (.lf 59062839 59062839) (.lf 69401629 69401629)) (.spT (.lf 59089448 59089448) (.lf 69447873 69447873))) (.spC (.spT (.lf 79740418 79740418) (.lf 84390003 85376279)) (.spT (.lf 79806298 79806298) (.lf 84472495 85458771))))) (.spC (.spT (.spC (.spT (.lf 59118303 59118303) (.lf 69496612 69496612)) (.spT (.lf 59149365 59149365) (.lf 69547802 69547802))) (.spC (.spT (.lf 79874922 79874922) (.lf 84554988 85541537)) (.spT (.lf 79946240 79946240) (.lf 84637602 85624150)))) (.spT (.spC (.spT (.lf 59182593 59182593) (.lf 69601401 69601401)) (.spT (.lf 59217950 59217950) (.lf 69657366 69657366))) (.spC (.spT (.lf 80020208 80020208) (.lf 84720296 85670897)) (.spT (.lf 80096782 80096782) (.lf 84844459 85795060)))))) (.spC (.spC (.spT (.spC (.spT (.lf 59255398 59255398) (.lf 69715659 69715659)) (.spT (.lf 59294903 59294903) (.lf 69776241 69776241))) (.spC (.spT (.lf 80175919 80175919) (.lf 84927175 85867970)) (.spT (.lf 80257580 80257580) (.lf 85010112 85950906)))) (.spT (.spC (.spT (.lf 59336431 59336431) (.lf 69839077 69839077)) (.spT (.lf 59379948 59379948) (.lf 69904131 69904131))) (.spC (.spT (.lf 80341724 80341724) (.lf 85155927 86065638)) (.spT (.lf 80428314 80428314) (.lf 85197548 86148880))))) (.spC (.spT (.spC (.spT (.lf 59425424 59425424) (.lf 69971369 69971369)) (.spT (.lf 59472828 59472828) (.lf 70040759 70040759))) (.spC (.spT (.lf 80517315 80517315) (.lf 85322390 86237584)) (.spT (.lf 80608691 80608691) (.lf 85405834 86321029)))) (.spT (.spC (.spT (.lf 59522131 59522131) (.lf 70112269 70112269)) (.spT (.lf 59573304 59573304) (.lf 70185870 70185870))) (.spC (.spT (.lf 80702408 80702408) (.lf 85530920 86446482)) (.spT (.lf 80798436 80798436) (.lf 85614528 86530090))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩) (by decide +kernel) c4_B0a_sub_173_p0 c4_B0a_sub_173_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩) (by decide +kernel) c4_B0a_sub_173_p2 c4_B0a_sub_173_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩) (by decide +kernel) c4_B0a_sub_173_p4 c4_B0a_sub_173_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩) (by decide +kernel) c4_B0a_sub_173_p6 c4_B0a_sub_173_p7)))

private theorem c4_B0a_sub_174_p0 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 104192376 104192376) (.lf 124271562 124271562)) (.spT (.lf 104285672 104285672) (.lf 124423881 124423881))) (.spC (.spT (.lf 144350749 144350749) (.lf 152767104 155893356)) (.spT (.lf 144562090 144562090) (.lf 153065769 156117355)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_174_p1 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 104397759 104397759) (.lf 124597620 124597620)) (.spT (.lf 104527779 104527779) (.lf 124791813 124791813))) (.spC (.spT (.lf 144797481 144797481) (.lf 153290206 156353311)) (.spT (.lf 145055848 145055848) (.lf 153664632 156652853)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_174_p2 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 104674943 104674943) (.lf 125005576 125005576)) (.spT (.lf 104838525 104838525) (.lf 125238093 125238093))) (.spC (.spT (.lf 145336208 145336208) (.lf 153965057 156890500)) (.spT (.lf 145637660 145637660) (.lf 154265770 157266391)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_174_p3 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 105017859 105017859) (.lf 125488616 125488616)) (.spT (.lf 105212328 105212328) (.lf 125756456 125756456))) (.spC (.spT (.lf 145959373 145959373) (.lf 154718679 157581432)) (.spT (.lf 146300585 146300585) (.lf 155020864 157959163)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_174_p4 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 105421366 105421366) (.lf 126040981 126040981)) (.spT (.lf 105644453 105644453) (.lf 126341605 126341605))) (.spC (.spT (.lf 146660595 146660595) (.lf 155510153 158309151)) (.spT (.lf 147038757 147038757) (.lf 155890188 158689186)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_174_p5 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 105881105 105881105) (.lf 126657791 126657791)) (.spT (.lf 106130878 106130878) (.lf 126989043 126989043))) (.spC (.spT (.lf 147434477 147434477) (.lf 156424023 159150120)) (.spT (.lf 147847207 147847207) (.lf 156806291 159532388)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_174_p6 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 106393363 106393363) (.lf 127334904 127334904)) (.spT (.lf 106668181 106668181) (.lf 127694954 127694954))) (.spC (.spT (.lf 148276445 148276445) (.lf 157341480 160014418)) (.spT (.lf 148721727 148721727) (.lf 157802892 160475830)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_174_p7 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 106954984 106954984) (.lf 128068805 128068805)) (.spT (.lf 107253449 107253449) (.lf 128456099 128456099))) (.spC (.spT (.lf 149182626 149182626) (.lf 158379844 160979023)) (.spT (.lf 149658750 149658750) (.lf 158844756 161443934)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_174 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 104192376 104192376) (.lf 124271562 124271562)) (.spT (.lf 104285672 104285672) (.lf 124423881 124423881))) (.spC (.spT (.lf 144350749 144350749) (.lf 152767104 155893356)) (.spT (.lf 144562090 144562090) (.lf 153065769 156117355)))) (.spT (.spC (.spT (.lf 104397759 104397759) (.lf 124597620 124597620)) (.spT (.lf 104527779 104527779) (.lf 124791813 124791813))) (.spC (.spT (.lf 144797481 144797481) (.lf 153290206 156353311)) (.spT (.lf 145055848 145055848) (.lf 153664632 156652853))))) (.spC (.spT (.spC (.spT (.lf 104674943 104674943) (.lf 125005576 125005576)) (.spT (.lf 104838525 104838525) (.lf 125238093 125238093))) (.spC (.spT (.lf 145336208 145336208) (.lf 153965057 156890500)) (.spT (.lf 145637660 145637660) (.lf 154265770 157266391)))) (.spT (.spC (.spT (.lf 105017859 105017859) (.lf 125488616 125488616)) (.spT (.lf 105212328 105212328) (.lf 125756456 125756456))) (.spC (.spT (.lf 145959373 145959373) (.lf 154718679 157581432)) (.spT (.lf 146300585 146300585) (.lf 155020864 157959163)))))) (.spC (.spC (.spT (.spC (.spT (.lf 105421366 105421366) (.lf 126040981 126040981)) (.spT (.lf 105644453 105644453) (.lf 126341605 126341605))) (.spC (.spT (.lf 146660595 146660595) (.lf 155510153 158309151)) (.spT (.lf 147038757 147038757) (.lf 155890188 158689186)))) (.spT (.spC (.spT (.lf 105881105 105881105) (.lf 126657791 126657791)) (.spT (.lf 106130878 106130878) (.lf 126989043 126989043))) (.spC (.spT (.lf 147434477 147434477) (.lf 156424023 159150120)) (.spT (.lf 147847207 147847207) (.lf 156806291 159532388))))) (.spC (.spT (.spC (.spT (.lf 106393363 106393363) (.lf 127334904 127334904)) (.spT (.lf 106668181 106668181) (.lf 127694954 127694954))) (.spC (.spT (.lf 148276445 148276445) (.lf 157341480 160014418)) (.spT (.lf 148721727 148721727) (.lf 157802892 160475830)))) (.spT (.spC (.spT (.lf 106954984 106954984) (.lf 128068805 128068805)) (.spT (.lf 107253449 107253449) (.lf 128456099 128456099))) (.spC (.spT (.lf 149182626 149182626) (.lf 158379844 160979023)) (.spT (.lf 149658750 149658750) (.lf 158844756 161443934))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩) (by decide +kernel) c4_B0a_sub_174_p0 c4_B0a_sub_174_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩) (by decide +kernel) c4_B0a_sub_174_p2 c4_B0a_sub_174_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩) (by decide +kernel) c4_B0a_sub_174_p4 c4_B0a_sub_174_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩) (by decide +kernel) c4_B0a_sub_174_p6 c4_B0a_sub_174_p7)))

private theorem c4_B0a_sub_175_p0 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩
      (.spC (.spT (.spC (.lf 192314837 196996282) (.lf 192314837 196996282)) (.lf 234940973 234940973)) (.spT (.spC (.lf 192860450 197538651) (.lf 192860450 197538651)) (.lf 235966229 235966229))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_175_p1 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.lf 275157698 275157698) (.lf 289821663 299826897)) (.spT (.lf 276429507 276429507) (.lf 291524827 301246200))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_175_p2 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩
      (.spC (.spT (.spC (.lf 193923460 198498583) (.lf 193923460 198498583)) (.lf 237126010 237126010)) (.spT (.spC (.lf 195293119 199655180) (.lf 195293119 199655180)) (.lf 238409873 238409873))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_175_p3 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.lf 277855636 277855636) (.lf 292950822 302492003)) (.spT (.lf 279424222 279424222) (.lf 294961269 304215243))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_175_p4 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 196202111 200537911) (.lf 239809032 239809032)) (.spT (.lf 197567777 201687183) (.lf 241316082 241316082))) (.spC (.spT (.lf 281125293 281125293) (.lf 296974233 305965326)) (.spT (.lf 282950453 282950453) (.lf 299008303 307708815)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_175_p5 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 200956927 200956927) (.lf 242924782 242924782)) (.spT (.lf 202313846 202313846) (.lf 244629876 244629876))) (.spC (.spT (.lf 284892637 284892637) (.lf 301209829 309725010)) (.spT (.lf 286945906 286945906) (.lf 303422438 311790111)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_175 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.lf 192314837 196996282) (.lf 192314837 196996282)) (.lf 234940973 234940973)) (.spT (.spC (.lf 192860450 197538651) (.lf 192860450 197538651)) (.lf 235966229 235966229))) (.spC (.spT (.lf 275157698 275157698) (.lf 289821663 299826897)) (.spT (.lf 276429507 276429507) (.lf 291524827 301246200)))) (.spT (.spC (.spT (.spC (.lf 193923460 198498583) (.lf 193923460 198498583)) (.lf 237126010 237126010)) (.spT (.spC (.lf 195293119 199655180) (.lf 195293119 199655180)) (.lf 238409873 238409873))) (.spC (.spT (.lf 277855636 277855636) (.lf 292950822 302492003)) (.spT (.lf 279424222 279424222) (.lf 294961269 304215243))))) (.spC (.spT (.spC (.spT (.lf 196202111 200537911) (.lf 239809032 239809032)) (.spT (.lf 197567777 201687183) (.lf 241316082 241316082))) (.spC (.spT (.lf 281125293 281125293) (.lf 296974233 305965326)) (.spT (.lf 282950453 282950453) (.lf 299008303 307708815)))) (.spT (.spC (.spT (.lf 200956927 200956927) (.lf 242924782 242924782)) (.spT (.lf 202313846 202313846) (.lf 244629876 244629876))) (.spC (.spT (.lf 284892637 284892637) (.lf 301209829 309725010)) (.spT (.lf 286945906 286945906) (.lf 303422438 311790111)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) c4_B0a_sub_175_p0 c4_B0a_sub_175_p1) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) c4_B0a_sub_175_p2 c4_B0a_sub_175_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) c4_B0a_sub_175_p4 c4_B0a_sub_175_p5))

private theorem c4_B0a_sub_176_p0 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩
      (.spC (.spT (.spC (.lf 368402265 384039942) (.lf 368402265 384039942)) (.spC (.lf 445417393 467406833) (.lf 445417393 467406833))) (.spT (.spC (.lf 373120717 387716455) (.lf 373120717 387716455)) (.lf 450318107 471346960))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_176_p1 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.lf 520525950 550586800) (.lf 595822157 635704250)) (.spT (.lf 528278323 556911329) (.lf 604536072 642010557))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_176_p2 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩
      (.spC (.spT (.spC (.lf 377525177 392091086) (.lf 377525177 392091086)) (.lf 457433314 477706947)) (.spT (.spC (.lf 383458775 396747935) (.lf 383458775 396747935)) (.lf 464622836 483709428))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_176_p3 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.lf 536067220 563240535) (.lf 612327829 648472980)) (.spT (.lf 545028029 570432560) (.lf 583795713 613761148))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_176 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.lf 368402265 384039942) (.lf 368402265 384039942)) (.spC (.lf 445417393 467406833) (.lf 445417393 467406833))) (.spT (.spC (.lf 373120717 387716455) (.lf 373120717 387716455)) (.lf 450318107 471346960))) (.spC (.spT (.lf 520525950 550586800) (.lf 595822157 635704250)) (.spT (.lf 528278323 556911329) (.lf 604536072 642010557)))) (.spT (.spC (.spT (.spC (.lf 377525177 392091086) (.lf 377525177 392091086)) (.lf 457433314 477706947)) (.spT (.spC (.lf 383458775 396747935) (.lf 383458775 396747935)) (.lf 464622836 483709428))) (.spC (.spT (.lf 536067220 563240535) (.lf 612327829 648472980)) (.spT (.lf 545028029 570432560) (.lf 583795713 613761148))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩) (by decide +kernel) c4_B0a_sub_176_p0 c4_B0a_sub_176_p1) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩) (by decide +kernel) c4_B0a_sub_176_p2 c4_B0a_sub_176_p3))

private theorem c4_B0a_sub_177_p0 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩
      (.spT (.spC (.spT (.lf 670073152 719902371) (.lf 707376194 762731789)) (.spT (.lf 678959191 726283083) (.lf 716756919 769680474))) (.spC (.lf 857228193 935730099) (.lf 857228193 935730099))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_177_p1 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩
      (.spT (.spC (.spT (.lf 690687120 735376440) (.lf 727637460 778011448)) (.lf 734089418 783029637)) (.spC (.lf 884387898 957059456) (.lf 884387898 957059456))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_177_p2 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 999125303 1107178437) (.lf 999125303 1107178437)) (.lf 1139170063 1280666722)) (.spT (.lf 1033000143 1131000313) (.lf 1175334192 1303526433))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_177 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.spC (.spT (.lf 670073152 719902371) (.lf 707376194 762731789)) (.spT (.lf 678959191 726283083) (.lf 716756919 769680474))) (.spC (.lf 857228193 935730099) (.lf 857228193 935730099))) (.spT (.spC (.spT (.lf 690687120 735376440) (.lf 727637460 778011448)) (.lf 734089418 783029637)) (.spC (.lf 884387898 957059456) (.lf 884387898 957059456)))) (.spC (.spT (.spC (.lf 999125303 1107178437) (.lf 999125303 1107178437)) (.lf 1139170063 1280666722)) (.spT (.lf 1033000143 1131000313) (.lf 1175334192 1303526433)))) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) c4_B0a_sub_177_p0 c4_B0a_sub_177_p1) c4_B0a_sub_177_p2)

private theorem c4_B0a_sub_178_p0 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩
      (.spT (.spC (.spT (.lf 1273421112 1451340830) (.lf 1404162499 1623919461)) (.spT (.lf 1315151893 1477803302) (.lf 1447477237 1647935888))) (.spC (.spT (.lf 1529918116 1792318926) (.lf 1654301703 1966455948)) (.spT (.lf 1578486945 1814826432) (.lf 1642653081 1904659023)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_178_p1 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1770032834 2133477334) (.lf 1884228501 2301202220)) (.spT (.lf 1826113082 2159885082) (.lf 1943926830 2321878985))) (.spC (.spT (.lf 1999016469 2471325661) (.lf 2098967292 2631246979)) (.spT (.lf 2054102237 2485006059) (.lf 2165469226 2649994190)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_178 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spC (.spT (.lf 1273421112 1451340830) (.lf 1404162499 1623919461)) (.spT (.lf 1315151893 1477803302) (.lf 1447477237 1647935888))) (.spC (.spT (.lf 1529918116 1792318926) (.lf 1654301703 1966455948)) (.spT (.lf 1578486945 1814826432) (.lf 1642653081 1904659023)))) (.spT (.spC (.spT (.lf 1770032834 2133477334) (.lf 1884228501 2301202220)) (.spT (.lf 1826113082 2159885082) (.lf 1943926830 2321878985))) (.spC (.spT (.lf 1999016469 2471325661) (.lf 2098967292 2631246979)) (.spT (.lf 2054102237 2485006059) (.lf 2165469226 2649994190))))) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩) (by decide +kernel) c4_B0a_sub_178_p0 c4_B0a_sub_178_p1)

theorem c4_B0a_bot_s1_3 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 4)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 4)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 59016537 59016537) (.lf 69316811 69316811)) (.spT (.lf 59038521 59038521) (.lf 69357925 69357925))) (.spC (.spT (.lf 79617085 79617085) (.lf 84266445 85252448)) (.spT (.lf 79677330 79677330) (.lf 84348817 85334820)))) (.spT (.spC (.spT (.lf 59062839 59062839) (.lf 69401629 69401629)) (.spT (.lf 59089448 59089448) (.lf 69447873 69447873))) (.spC (.spT (.lf 79740418 79740418) (.lf 84390003 85376279)) (.spT (.lf 79806298 79806298) (.lf 84472495 85458771))))) (.spC (.spT (.spC (.spT (.lf 59118303 59118303) (.lf 69496612 69496612)) (.spT (.lf 59149365 59149365) (.lf 69547802 69547802))) (.spC (.spT (.lf 79874922 79874922) (.lf 84554988 85541537)) (.spT (.lf 79946240 79946240) (.lf 84637602 85624150)))) (.spT (.spC (.spT (.lf 59182593 59182593) (.lf 69601401 69601401)) (.spT (.lf 59217950 59217950) (.lf 69657366 69657366))) (.spC (.spT (.lf 80020208 80020208) (.lf 84720296 85670897)) (.spT (.lf 80096782 80096782) (.lf 84844459 85795060)))))) (.spC (.spC (.spT (.spC (.spT (.lf 59255398 59255398) (.lf 69715659 69715659)) (.spT (.lf 59294903 59294903) (.lf 69776241 69776241))) (.spC (.spT (.lf 80175919 80175919) (.lf 84927175 85867970)) (.spT (.lf 80257580 80257580) (.lf 85010112 85950906)))) (.spT (.spC (.spT (.lf 59336431 59336431) (.lf 69839077 69839077)) (.spT (.lf 59379948 59379948) (.lf 69904131 69904131))) (.spC (.spT (.lf 80341724 80341724) (.lf 85155927 86065638)) (.spT (.lf 80428314 80428314) (.lf 85197548 86148880))))) (.spC (.spT (.spC (.spT (.lf 59425424 59425424) (.lf 69971369 69971369)) (.spT (.lf 59472828 59472828) (.lf 70040759 70040759))) (.spC (.spT (.lf 80517315 80517315) (.lf 85322390 86237584)) (.spT (.lf 80608691 80608691) (.lf 85405834 86321029)))) (.spT (.spC (.spT (.lf 59522131 59522131) (.lf 70112269 70112269)) (.spT (.lf 59573304 59573304) (.lf 70185870 70185870))) (.spC (.spT (.lf 80702408 80702408) (.lf 85530920 86446482)) (.spT (.lf 80798436 80798436) (.lf 85614528 86530090))))))) = true) ∧
    (evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 104192376 104192376) (.lf 124271562 124271562)) (.spT (.lf 104285672 104285672) (.lf 124423881 124423881))) (.spC (.spT (.lf 144350749 144350749) (.lf 152767104 155893356)) (.spT (.lf 144562090 144562090) (.lf 153065769 156117355)))) (.spT (.spC (.spT (.lf 104397759 104397759) (.lf 124597620 124597620)) (.spT (.lf 104527779 104527779) (.lf 124791813 124791813))) (.spC (.spT (.lf 144797481 144797481) (.lf 153290206 156353311)) (.spT (.lf 145055848 145055848) (.lf 153664632 156652853))))) (.spC (.spT (.spC (.spT (.lf 104674943 104674943) (.lf 125005576 125005576)) (.spT (.lf 104838525 104838525) (.lf 125238093 125238093))) (.spC (.spT (.lf 145336208 145336208) (.lf 153965057 156890500)) (.spT (.lf 145637660 145637660) (.lf 154265770 157266391)))) (.spT (.spC (.spT (.lf 105017859 105017859) (.lf 125488616 125488616)) (.spT (.lf 105212328 105212328) (.lf 125756456 125756456))) (.spC (.spT (.lf 145959373 145959373) (.lf 154718679 157581432)) (.spT (.lf 146300585 146300585) (.lf 155020864 157959163)))))) (.spC (.spC (.spT (.spC (.spT (.lf 105421366 105421366) (.lf 126040981 126040981)) (.spT (.lf 105644453 105644453) (.lf 126341605 126341605))) (.spC (.spT (.lf 146660595 146660595) (.lf 155510153 158309151)) (.spT (.lf 147038757 147038757) (.lf 155890188 158689186)))) (.spT (.spC (.spT (.lf 105881105 105881105) (.lf 126657791 126657791)) (.spT (.lf 106130878 106130878) (.lf 126989043 126989043))) (.spC (.spT (.lf 147434477 147434477) (.lf 156424023 159150120)) (.spT (.lf 147847207 147847207) (.lf 156806291 159532388))))) (.spC (.spT (.spC (.spT (.lf 106393363 106393363) (.lf 127334904 127334904)) (.spT (.lf 106668181 106668181) (.lf 127694954 127694954))) (.spC (.spT (.lf 148276445 148276445) (.lf 157341480 160014418)) (.spT (.lf 148721727 148721727) (.lf 157802892 160475830)))) (.spT (.spC (.spT (.lf 106954984 106954984) (.lf 128068805 128068805)) (.spT (.lf 107253449 107253449) (.lf 128456099 128456099))) (.spC (.spT (.lf 149182626 149182626) (.lf 158379844 160979023)) (.spT (.lf 149658750 149658750) (.lf 158844756 161443934))))))) = true) ∧
    (evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.lf 192314837 196996282) (.lf 192314837 196996282)) (.lf 234940973 234940973)) (.spT (.spC (.lf 192860450 197538651) (.lf 192860450 197538651)) (.lf 235966229 235966229))) (.spC (.spT (.lf 275157698 275157698) (.lf 289821663 299826897)) (.spT (.lf 276429507 276429507) (.lf 291524827 301246200)))) (.spT (.spC (.spT (.spC (.lf 193923460 198498583) (.lf 193923460 198498583)) (.lf 237126010 237126010)) (.spT (.spC (.lf 195293119 199655180) (.lf 195293119 199655180)) (.lf 238409873 238409873))) (.spC (.spT (.lf 277855636 277855636) (.lf 292950822 302492003)) (.spT (.lf 279424222 279424222) (.lf 294961269 304215243))))) (.spC (.spT (.spC (.spT (.lf 196202111 200537911) (.lf 239809032 239809032)) (.spT (.lf 197567777 201687183) (.lf 241316082 241316082))) (.spC (.spT (.lf 281125293 281125293) (.lf 296974233 305965326)) (.spT (.lf 282950453 282950453) (.lf 299008303 307708815)))) (.spT (.spC (.spT (.lf 200956927 200956927) (.lf 242924782 242924782)) (.spT (.lf 202313846 202313846) (.lf 244629876 244629876))) (.spC (.spT (.lf 284892637 284892637) (.lf 301209829 309725010)) (.spT (.lf 286945906 286945906) (.lf 303422438 311790111)))))) = true) ∧
    (evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.lf 368402265 384039942) (.lf 368402265 384039942)) (.spC (.lf 445417393 467406833) (.lf 445417393 467406833))) (.spT (.spC (.lf 373120717 387716455) (.lf 373120717 387716455)) (.lf 450318107 471346960))) (.spC (.spT (.lf 520525950 550586800) (.lf 595822157 635704250)) (.spT (.lf 528278323 556911329) (.lf 604536072 642010557)))) (.spT (.spC (.spT (.spC (.lf 377525177 392091086) (.lf 377525177 392091086)) (.lf 457433314 477706947)) (.spT (.spC (.lf 383458775 396747935) (.lf 383458775 396747935)) (.lf 464622836 483709428))) (.spC (.spT (.lf 536067220 563240535) (.lf 612327829 648472980)) (.spT (.lf 545028029 570432560) (.lf 583795713 613761148))))) = true) ∧
    (evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.spC (.spT (.lf 670073152 719902371) (.lf 707376194 762731789)) (.spT (.lf 678959191 726283083) (.lf 716756919 769680474))) (.spC (.lf 857228193 935730099) (.lf 857228193 935730099))) (.spT (.spC (.spT (.lf 690687120 735376440) (.lf 727637460 778011448)) (.lf 734089418 783029637)) (.spC (.lf 884387898 957059456) (.lf 884387898 957059456)))) (.spC (.spT (.spC (.lf 999125303 1107178437) (.lf 999125303 1107178437)) (.lf 1139170063 1280666722)) (.spT (.lf 1033000143 1131000313) (.lf 1175334192 1303526433)))) = true) ∧
    (evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spC (.spT (.lf 1273421112 1451340830) (.lf 1404162499 1623919461)) (.spT (.lf 1315151893 1477803302) (.lf 1447477237 1647935888))) (.spC (.spT (.lf 1529918116 1792318926) (.lf 1654301703 1966455948)) (.spT (.lf 1578486945 1814826432) (.lf 1642653081 1904659023)))) (.spT (.spC (.spT (.lf 1770032834 2133477334) (.lf 1884228501 2301202220)) (.spT (.lf 1826113082 2159885082) (.lf 1943926830 2321878985))) (.spC (.spT (.lf 1999016469 2471325661) (.lf 2098967292 2631246979)) (.spT (.lf 2054102237 2485006059) (.lf 2165469226 2649994190))))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 4)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 4)) (B.ofRat 1 16)))) = true) :=
  ⟨c4_B0a_sub_173, c4_B0a_sub_174, c4_B0a_sub_175, c4_B0a_sub_176, c4_B0a_sub_177, c4_B0a_sub_178, c4_B0a_bot_s1_3⟩

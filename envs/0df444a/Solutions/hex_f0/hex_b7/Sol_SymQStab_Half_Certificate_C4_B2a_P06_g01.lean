-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2a_P06_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:26:10.062845+00:00
-- url     : https://prove2.me/submissions/3d71a1ef-a3b1-4909-bc9a-8aeff40b58fe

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

private theorem c4_B2a_sub_115_p0 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40708563 40708563) (.lf 43767061 47434745)) (.spT (.lf 40680738 40680738) (.lf 43767061 47413374))) (.spT (.lf 40640329 40640329) (.lf 43724320 47349262))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_115_p1 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.lf 40588882 40588882) (.lf 43702991 47285234)) (.spT (.lf 40540145 40540145) (.lf 43681662 47242576))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_115_p2 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40494050 40494050) (.lf 43660312 47178495)) (.spT (.lf 40450529 40450529) (.lf 43638994 47135858))) (.spC (.spT (.lf 40409518 40409518) (.lf 43617696 47071944)) (.spT (.lf 40370955 40370955) (.lf 43617696 47029328)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_115_p3 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40334781 40334781) (.lf 43596513 46986795)) (.spT (.lf 40300939 40300939) (.lf 43596513 46965518))) (.spC (.spT (.lf 40269373 40269373) (.lf 43575236 46922964)) (.spT (.lf 40240031 40240031) (.lf 43575236 46880410)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_115_p4 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40212863 40212863) (.lf 43575236 46859133)) (.spT (.lf 40187819 40187819) (.lf 43575236 46816579))) (.spC (.spT (.lf 40164852 40164852) (.lf 43575236 46795302)) (.spT (.lf 40143917 40143917) (.lf 43575236 46774025)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_115_p5 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40124970 40124970) (.lf 43575153 46731720)) (.spT (.lf 40107970 40107970) (.lf 43575153 46710443))) (.spC (.spT (.lf 40092875 40092875) (.lf 43596430 46710454)) (.spT (.lf 40079648 40079648) (.lf 43596430 46689166)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_115_p6 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40068251 40068251) (.lf 43617738 46667858)) (.spT (.lf 40058646 40058646) (.lf 43617738 46646560))) (.spC (.spT (.lf 40050800 40050800) (.lf 43639035 46646550)) (.spT (.lf 40044679 40044679) (.lf 43660354 46625232)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_115_p7 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40040250 40040250) (.lf 43681527 46625211)) (.spT (.lf 40037482 40037482) (.lf 43702856 46625211))) (.spC (.spT (.lf 40036344 40036344) (.lf 43724205 46625211)) (.spT (.lf 40036809 40036809) (.lf 43745555 46625211)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_115_p8 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40038847 40038847) (.lf 43766947 46625211)) (.spT (.lf 40042431 40042431) (.lf 43788328 46625211))) (.spC (.spT (.lf 40047536 40047536) (.lf 43831111 46625211)) (.spT (.lf 40054136 40054136) (.lf 43852512 46625211)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_115 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spC (.spT (.lf 40708563 40708563) (.lf 43767061 47434745)) (.spT (.lf 40680738 40680738) (.lf 43767061 47413374))) (.spT (.lf 40640329 40640329) (.lf 43724320 47349262))) (.spC (.spT (.lf 40588882 40588882) (.lf 43702991 47285234)) (.spT (.lf 40540145 40540145) (.lf 43681662 47242576)))) (.spC (.spC (.spT (.lf 40494050 40494050) (.lf 43660312 47178495)) (.spT (.lf 40450529 40450529) (.lf 43638994 47135858))) (.spC (.spT (.lf 40409518 40409518) (.lf 43617696 47071944)) (.spT (.lf 40370955 40370955) (.lf 43617696 47029328))))) (.spC (.spC (.spC (.spT (.lf 40334781 40334781) (.lf 43596513 46986795)) (.spT (.lf 40300939 40300939) (.lf 43596513 46965518))) (.spC (.spT (.lf 40269373 40269373) (.lf 43575236 46922964)) (.spT (.lf 40240031 40240031) (.lf 43575236 46880410)))) (.spC (.spC (.spT (.lf 40212863 40212863) (.lf 43575236 46859133)) (.spT (.lf 40187819 40187819) (.lf 43575236 46816579))) (.spC (.spT (.lf 40164852 40164852) (.lf 43575236 46795302)) (.spT (.lf 40143917 40143917) (.lf 43575236 46774025)))))) (.spC (.spC (.spC (.spC (.spT (.lf 40124970 40124970) (.lf 43575153 46731720)) (.spT (.lf 40107970 40107970) (.lf 43575153 46710443))) (.spC (.spT (.lf 40092875 40092875) (.lf 43596430 46710454)) (.spT (.lf 40079648 40079648) (.lf 43596430 46689166)))) (.spC (.spC (.spT (.lf 40068251 40068251) (.lf 43617738 46667858)) (.spT (.lf 40058646 40058646) (.lf 43617738 46646560))) (.spC (.spT (.lf 40050800 40050800) (.lf 43639035 46646550)) (.spT (.lf 40044679 40044679) (.lf 43660354 46625232))))) (.spC (.spC (.spC (.spT (.lf 40040250 40040250) (.lf 43681527 46625211)) (.spT (.lf 40037482 40037482) (.lf 43702856 46625211))) (.spC (.spT (.lf 40036344 40036344) (.lf 43724205 46625211)) (.spT (.lf 40036809 40036809) (.lf 43745555 46625211)))) (.spC (.spC (.spT (.lf 40038847 40038847) (.lf 43766947 46625211)) (.spT (.lf 40042431 40042431) (.lf 43788328 46625211))) (.spC (.spT (.lf 40047536 40047536) (.lf 43831111 46625211)) (.spT (.lf 40054136 40054136) (.lf 43852512 46625211))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩) (by decide +kernel) c4_B2a_sub_115_p0 c4_B2a_sub_115_p1) c4_B2a_sub_115_p2) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩) (by decide +kernel) c4_B2a_sub_115_p3 c4_B2a_sub_115_p4)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩) (by decide +kernel) c4_B2a_sub_115_p5 c4_B2a_sub_115_p6) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩) (by decide +kernel) c4_B2a_sub_115_p7 c4_B2a_sub_115_p8)))

private theorem c4_B2a_sub_116_p0 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 63548770 69028233) (.lf 87855067 87855067)) (.spT (.lf 63579799 68951010) (.lf 87890863 87890863))) (.spC (.spT (.lf 63641919 68904315) (.lf 87943543 87943543)) (.spT (.lf 63704100 68893623) (.lf 88012319 88012319)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_116_p1 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 63797311 68877420) (.lf 88096469 88096469)) (.spT (.lf 63890855 68861335) (.lf 88195327 88195327))) (.spC (.spT (.lf 63984399 68881335) (.lf 88308281 88308281)) (.spT (.lf 64109491 68896052) (.lf 88434766 88434766)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_116_p2 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 64233375 68946359) (.lf 88574260 88574260)) (.spT (.lf 64358953 68961133) (.lf 88726283 88726283))) (.spC (.spT (.lf 64484670 69012214) (.lf 88890391 88890391)) (.spT (.lf 64642334 69094685) (.lf 89066173 89066173)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_116_p3 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 64507051 69177111) (.lf 89253249 89253249)) (.spT (.lf 64926951 69228703) (.lf 89451270 89451270))) (.spC (.spT (.lf 64854419 69337668) (.lf 89659911 89659911)) (.spT (.lf 65012987 69420988) (.lf 89878872 89878872)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_116 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 63548770 69028233) (.lf 87855067 87855067)) (.spT (.lf 63579799 68951010) (.lf 87890863 87890863))) (.spC (.spT (.lf 63641919 68904315) (.lf 87943543 87943543)) (.spT (.lf 63704100 68893623) (.lf 88012319 88012319)))) (.spC (.spC (.spT (.lf 63797311 68877420) (.lf 88096469 88096469)) (.spT (.lf 63890855 68861335) (.lf 88195327 88195327))) (.spC (.spT (.lf 63984399 68881335) (.lf 88308281 88308281)) (.spT (.lf 64109491 68896052) (.lf 88434766 88434766))))) (.spC (.spC (.spC (.spT (.lf 64233375 68946359) (.lf 88574260 88574260)) (.spT (.lf 64358953 68961133) (.lf 88726283 88726283))) (.spC (.spT (.lf 64484670 69012214) (.lf 88890391 88890391)) (.spT (.lf 64642334 69094685) (.lf 89066173 89066173)))) (.spC (.spC (.spT (.lf 64507051 69177111) (.lf 89253249 89253249)) (.spT (.lf 64926951 69228703) (.lf 89451270 89451270))) (.spC (.spT (.lf 64854419 69337668) (.lf 89659911 89659911)) (.spT (.lf 65012987 69420988) (.lf 89878872 89878872)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) c4_B2a_sub_116_p0 c4_B2a_sub_116_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) c4_B2a_sub_116_p2 c4_B2a_sub_116_p3))

private theorem c4_B2a_sub_117_p0 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 108827500 108827500) (.lf 113207058 123465162)) (.spT (.lf 108924945 108924945) (.lf 113428382 123520493))) (.lf 161380977 161380977)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_117_p1 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 109042019 109042019) (.lf 113649705 123563163)) (.spT (.lf 109177823 109177823) (.lf 113872112 123674366))) (.lf 161936802 161936802)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_117_p2 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 109331534 109331534) (.lf 114095614 123772806)) (.spT (.lf 109502394 109502394) (.lf 114374986 123884555))) (.lf 162591781 162591781)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_117_p3 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 109689705 109689705) (.lf 114653812 124059402)) (.spT (.lf 109892825 109892825) (.lf 114990698 124227845))) (.lf 163337979 163337979)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_117_p4 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 110111163 110111163) (.lf 115320220 124398858)) (.spT (.lf 110344173 110344173) (.lf 115602591 124568280))) (.lf 164168697 164168697)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_117_p5 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 110591353 110591353) (.lf 115997910 124835037)) (.spT (.lf 110852238 110852238) (.lf 116339080 125062483))) (.lf 165078267 165078267)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_117_p6 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 111126400 111126400) (.lf 116678709 125236159)) (.spT (.lf 111413444 111413444) (.lf 117136722 125579668))) (.lf 166061892 166061892)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_117_p7 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 111713005 111713005) (.lf 117479446 125870583)) (.spT (.lf 112024748 112024748) (.lf 117940601 126101161))) (.lf 167115511 167115511)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_117 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 108827500 108827500) (.lf 113207058 123465162)) (.spT (.lf 108924945 108924945) (.lf 113428382 123520493))) (.lf 161380977 161380977)) (.spT (.spC (.spT (.lf 109042019 109042019) (.lf 113649705 123563163)) (.spT (.lf 109177823 109177823) (.lf 113872112 123674366))) (.lf 161936802 161936802))) (.spC (.spT (.spC (.spT (.lf 109331534 109331534) (.lf 114095614 123772806)) (.spT (.lf 109502394 109502394) (.lf 114374986 123884555))) (.lf 162591781 162591781)) (.spT (.spC (.spT (.lf 109689705 109689705) (.lf 114653812 124059402)) (.spT (.lf 109892825 109892825) (.lf 114990698 124227845))) (.lf 163337979 163337979)))) (.spC (.spC (.spT (.spC (.spT (.lf 110111163 110111163) (.lf 115320220 124398858)) (.spT (.lf 110344173 110344173) (.lf 115602591 124568280))) (.lf 164168697 164168697)) (.spT (.spC (.spT (.lf 110591353 110591353) (.lf 115997910 124835037)) (.spT (.lf 110852238 110852238) (.lf 116339080 125062483))) (.lf 165078267 165078267))) (.spC (.spT (.spC (.spT (.lf 111126400 111126400) (.lf 116678709 125236159)) (.spT (.lf 111413444 111413444) (.lf 117136722 125579668))) (.lf 166061892 166061892)) (.spT (.spC (.spT (.lf 111713005 111713005) (.lf 117479446 125870583)) (.spT (.lf 112024748 112024748) (.lf 117940601 126101161))) (.lf 167115511 167115511))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩) (by decide +kernel) c4_B2a_sub_117_p0 c4_B2a_sub_117_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩) (by decide +kernel) c4_B2a_sub_117_p2 c4_B2a_sub_117_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩) (by decide +kernel) c4_B2a_sub_117_p4 c4_B2a_sub_117_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩) (by decide +kernel) c4_B2a_sub_117_p6 c4_B2a_sub_117_p7)))

private theorem c4_B2a_sub_118_p0 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 203386792 203386792) (.lf 211712158 232843731)) (.spT (.lf 204200137 204200137) (.lf 212747932 233465196))) (.lf 289709759 321436914)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_118_p1 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 205133313 205133313) (.lf 214101051 234215282)) (.spT (.lf 206176901 206176901) (.lf 215569652 235054482))) (.lf 293409392 323730012)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_118_p2 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 207322962 207322962) (.lf 217146568 235995757)) (.spT (.lf 208564793 208564793) (.lf 218636790 237166645))) (.lf 298738169 326883501)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_118_p3 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 209896738 209896738) (.lf 220349958 238331263)) (.spT (.lf 211314021 211314021) (.lf 222079889 239628711))) (.lf 303442708 329625166)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_118 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 203386792 203386792) (.lf 211712158 232843731)) (.spT (.lf 204200137 204200137) (.lf 212747932 233465196))) (.lf 289709759 321436914)) (.spT (.spC (.spT (.lf 205133313 205133313) (.lf 214101051 234215282)) (.spT (.lf 206176901 206176901) (.lf 215569652 235054482))) (.lf 293409392 323730012))) (.spC (.spT (.spC (.spT (.lf 207322962 207322962) (.lf 217146568 235995757)) (.spT (.lf 208564793 208564793) (.lf 218636790 237166645))) (.lf 298738169 326883501)) (.spT (.spC (.spT (.lf 209896738 209896738) (.lf 220349958 238331263)) (.spT (.lf 211314021 211314021) (.lf 222079889 239628711))) (.lf 303442708 329625166)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) c4_B2a_sub_118_p0 c4_B2a_sub_118_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) c4_B2a_sub_118_p2 c4_B2a_sub_118_p3))

private theorem c4_B2a_sub_119_p0 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 367437680 409639541) (.lf 405448474 453985468)) (.spT (.lf 372684205 413003618) (.lf 411237743 457179547))) (.spC (.lf 560265214 633504569) (.lf 560265214 633504569))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_119_p1 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 378631385 416633274) (.lf 417800149 461514150)) (.spT (.lf 384960524 420812848) (.lf 424784026 466443945))) (.spC (.lf 579163049 645124183) (.lf 579163049 645124183))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_119 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 367437680 409639541) (.lf 405448474 453985468)) (.spT (.lf 372684205 413003618) (.lf 411237743 457179547))) (.spC (.lf 560265214 633504569) (.lf 560265214 633504569))) (.spT (.spC (.spT (.lf 378631385 416633274) (.lf 417800149 461514150)) (.spT (.lf 384960524 420812848) (.lf 424784026 466443945))) (.spC (.lf 579163049 645124183) (.lf 579163049 645124183)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) c4_B2a_sub_119_p0 c4_B2a_sub_119_p1)

theorem c4_B2a_sub_120 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 707095901 813536601) (.lf 850343778 990310577)) (.spT (.lf 730993775 827636589) (.lf 806613821 917435393))) (.spC (.lf 1059206039 1259946039) (.lf 1076018834 1268352436))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_121 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spC (.lf 1342344418 1620295217) (.lf 1342344418 1620295217)) (.spC (.lf 1594751060 1970222608) (.lf 1594751060 1970222608))) (.spT (.lf 1819870146 2309876422) (.lf 2034637430 2641446967))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_bot_s1_3 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 4)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 4)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spC (.spT (.lf 40708563 40708563) (.lf 43767061 47434745)) (.spT (.lf 40680738 40680738) (.lf 43767061 47413374))) (.spT (.lf 40640329 40640329) (.lf 43724320 47349262))) (.spC (.spT (.lf 40588882 40588882) (.lf 43702991 47285234)) (.spT (.lf 40540145 40540145) (.lf 43681662 47242576)))) (.spC (.spC (.spT (.lf 40494050 40494050) (.lf 43660312 47178495)) (.spT (.lf 40450529 40450529) (.lf 43638994 47135858))) (.spC (.spT (.lf 40409518 40409518) (.lf 43617696 47071944)) (.spT (.lf 40370955 40370955) (.lf 43617696 47029328))))) (.spC (.spC (.spC (.spT (.lf 40334781 40334781) (.lf 43596513 46986795)) (.spT (.lf 40300939 40300939) (.lf 43596513 46965518))) (.spC (.spT (.lf 40269373 40269373) (.lf 43575236 46922964)) (.spT (.lf 40240031 40240031) (.lf 43575236 46880410)))) (.spC (.spC (.spT (.lf 40212863 40212863) (.lf 43575236 46859133)) (.spT (.lf 40187819 40187819) (.lf 43575236 46816579))) (.spC (.spT (.lf 40164852 40164852) (.lf 43575236 46795302)) (.spT (.lf 40143917 40143917) (.lf 43575236 46774025)))))) (.spC (.spC (.spC (.spC (.spT (.lf 40124970 40124970) (.lf 43575153 46731720)) (.spT (.lf 40107970 40107970) (.lf 43575153 46710443))) (.spC (.spT (.lf 40092875 40092875) (.lf 43596430 46710454)) (.spT (.lf 40079648 40079648) (.lf 43596430 46689166)))) (.spC (.spC (.spT (.lf 40068251 40068251) (.lf 43617738 46667858)) (.spT (.lf 40058646 40058646) (.lf 43617738 46646560))) (.spC (.spT (.lf 40050800 40050800) (.lf 43639035 46646550)) (.spT (.lf 40044679 40044679) (.lf 43660354 46625232))))) (.spC (.spC (.spC (.spT (.lf 40040250 40040250) (.lf 43681527 46625211)) (.spT (.lf 40037482 40037482) (.lf 43702856 46625211))) (.spC (.spT (.lf 40036344 40036344) (.lf 43724205 46625211)) (.spT (.lf 40036809 40036809) (.lf 43745555 46625211)))) (.spC (.spC (.spT (.lf 40038847 40038847) (.lf 43766947 46625211)) (.spT (.lf 40042431 40042431) (.lf 43788328 46625211))) (.spC (.spT (.lf 40047536 40047536) (.lf 43831111 46625211)) (.spT (.lf 40054136 40054136) (.lf 43852512 46625211))))))) = true) ∧
    (evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 63548770 69028233) (.lf 87855067 87855067)) (.spT (.lf 63579799 68951010) (.lf 87890863 87890863))) (.spC (.spT (.lf 63641919 68904315) (.lf 87943543 87943543)) (.spT (.lf 63704100 68893623) (.lf 88012319 88012319)))) (.spC (.spC (.spT (.lf 63797311 68877420) (.lf 88096469 88096469)) (.spT (.lf 63890855 68861335) (.lf 88195327 88195327))) (.spC (.spT (.lf 63984399 68881335) (.lf 88308281 88308281)) (.spT (.lf 64109491 68896052) (.lf 88434766 88434766))))) (.spC (.spC (.spC (.spT (.lf 64233375 68946359) (.lf 88574260 88574260)) (.spT (.lf 64358953 68961133) (.lf 88726283 88726283))) (.spC (.spT (.lf 64484670 69012214) (.lf 88890391 88890391)) (.spT (.lf 64642334 69094685) (.lf 89066173 89066173)))) (.spC (.spC (.spT (.lf 64507051 69177111) (.lf 89253249 89253249)) (.spT (.lf 64926951 69228703) (.lf 89451270 89451270))) (.spC (.spT (.lf 64854419 69337668) (.lf 89659911 89659911)) (.spT (.lf 65012987 69420988) (.lf 89878872 89878872)))))) = true) ∧
    (evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 108827500 108827500) (.lf 113207058 123465162)) (.spT (.lf 108924945 108924945) (.lf 113428382 123520493))) (.lf 161380977 161380977)) (.spT (.spC (.spT (.lf 109042019 109042019) (.lf 113649705 123563163)) (.spT (.lf 109177823 109177823) (.lf 113872112 123674366))) (.lf 161936802 161936802))) (.spC (.spT (.spC (.spT (.lf 109331534 109331534) (.lf 114095614 123772806)) (.spT (.lf 109502394 109502394) (.lf 114374986 123884555))) (.lf 162591781 162591781)) (.spT (.spC (.spT (.lf 109689705 109689705) (.lf 114653812 124059402)) (.spT (.lf 109892825 109892825) (.lf 114990698 124227845))) (.lf 163337979 163337979)))) (.spC (.spC (.spT (.spC (.spT (.lf 110111163 110111163) (.lf 115320220 124398858)) (.spT (.lf 110344173 110344173) (.lf 115602591 124568280))) (.lf 164168697 164168697)) (.spT (.spC (.spT (.lf 110591353 110591353) (.lf 115997910 124835037)) (.spT (.lf 110852238 110852238) (.lf 116339080 125062483))) (.lf 165078267 165078267))) (.spC (.spT (.spC (.spT (.lf 111126400 111126400) (.lf 116678709 125236159)) (.spT (.lf 111413444 111413444) (.lf 117136722 125579668))) (.lf 166061892 166061892)) (.spT (.spC (.spT (.lf 111713005 111713005) (.lf 117479446 125870583)) (.spT (.lf 112024748 112024748) (.lf 117940601 126101161))) (.lf 167115511 167115511))))) = true) ∧
    (evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 203386792 203386792) (.lf 211712158 232843731)) (.spT (.lf 204200137 204200137) (.lf 212747932 233465196))) (.lf 289709759 321436914)) (.spT (.spC (.spT (.lf 205133313 205133313) (.lf 214101051 234215282)) (.spT (.lf 206176901 206176901) (.lf 215569652 235054482))) (.lf 293409392 323730012))) (.spC (.spT (.spC (.spT (.lf 207322962 207322962) (.lf 217146568 235995757)) (.spT (.lf 208564793 208564793) (.lf 218636790 237166645))) (.lf 298738169 326883501)) (.spT (.spC (.spT (.lf 209896738 209896738) (.lf 220349958 238331263)) (.spT (.lf 211314021 211314021) (.lf 222079889 239628711))) (.lf 303442708 329625166)))) = true) ∧
    (evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 367437680 409639541) (.lf 405448474 453985468)) (.spT (.lf 372684205 413003618) (.lf 411237743 457179547))) (.spC (.lf 560265214 633504569) (.lf 560265214 633504569))) (.spT (.spC (.spT (.lf 378631385 416633274) (.lf 417800149 461514150)) (.spT (.lf 384960524 420812848) (.lf 424784026 466443945))) (.spC (.lf 579163049 645124183) (.lf 579163049 645124183)))) = true) ∧
    (evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 707095901 813536601) (.lf 850343778 990310577)) (.spT (.lf 730993775 827636589) (.lf 806613821 917435393))) (.spC (.lf 1059206039 1259946039) (.lf 1076018834 1268352436))) = true) ∧
    (evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spC (.lf 1342344418 1620295217) (.lf 1342344418 1620295217)) (.spC (.lf 1594751060 1970222608) (.lf 1594751060 1970222608))) (.spT (.lf 1819870146 2309876422) (.lf 2034637430 2641446967))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 4)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 4)) (B.ofRat 1 16)))) = true) :=
  ⟨c4_B2a_sub_115, c4_B2a_sub_116, c4_B2a_sub_117, c4_B2a_sub_118, c4_B2a_sub_119, c4_B2a_sub_120, c4_B2a_sub_121, c4_B2a_bot_s1_3⟩

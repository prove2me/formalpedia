-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0b_P10_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:21:55.364244+00:00
-- url     : https://prove2.me/submissions/bd2fded5-c665-46db-916a-eccac3e2004b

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

private theorem c4_B0b_sub_163_p0 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 104673434 104673434) (.lf 124845326 124845326)) (.spT (.lf 104767160 104767160) (.lf 124998348 124998348))) (.spC (.spT (.lf 145017218 145017218) (.lf 152943478 157068460)) (.spT (.lf 145229536 145229536) (.lf 153242487 157292718)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_163_p1 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 104879765 104879765) (.lf 125172889 125172889)) (.spT (.lf 105010385 105010385) (.lf 125367979 125367979))) (.spC (.spT (.lf 145466013 145466013) (.lf 153502884 157519578)) (.spT (.lf 145725573 145725573) (.lf 153803281 157744876)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_163_p2 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 105158229 105158229) (.lf 125582728 125582728)) (.spT (.lf 105322567 105322567) (.lf 125816319 125816319))) (.spC (.spT (.lf 146007228 146007228) (.lf 154142594 158077962)) (.spT (.lf 146310071 146310071) (.lf 154519287 158379316)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_163_p3 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 105502728 105502728) (.lf 126067999 126067999)) (.spT (.lf 105698095 105698095) (.lf 126337076 126337076))) (.spC (.spT (.lf 146633270 146633270) (.lf 154933303 158720652)) (.spT (.lf 146976057 146976057) (.lf 155312113 159099462)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_163_p4 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 105908099 105908099) (.lf 126622914 126622914)) (.spT (.lf 106132215 106132215) (.lf 126924926 126924926))) (.spC (.spT (.lf 147337729 147337729) (.lf 155797147 159487946)) (.spT (.lf 147717637 147717637) (.lf 156178628 159793131)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_163_p5 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 106369959 106369959) (.lf 127242572 127242572)) (.spT (.lf 106620886 106620886) (.lf 127575353 127575353))) (.spC (.spT (.lf 148115184 148115184) (.lf 156600317 160198608)) (.spT (.lf 148529820 148529820) (.lf 157060005 160658296)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_163_p6 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 106884583 106884583) (.lf 127922811 127922811)) (.spT (.lf 107160670 107160670) (.lf 128284524 128284524))) (.spC (.spT (.lf 148961040 148961040) (.lf 157633655 161066097)) (.spT (.lf 149408377 149408377) (.lf 158096830 161606467)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_163_p7 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 107448797 107448797) (.lf 128660101 128660101)) (.spT (.lf 107748640 107748640) (.lf 129049183 129049183))) (.spC (.spT (.lf 149871404 149871404) (.lf 158560004 161996502)) (.spT (.lf 150349727 150349727) (.lf 159181199 162617697)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_163 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 104673434 104673434) (.lf 124845326 124845326)) (.spT (.lf 104767160 104767160) (.lf 124998348 124998348))) (.spC (.spT (.lf 145017218 145017218) (.lf 152943478 157068460)) (.spT (.lf 145229536 145229536) (.lf 153242487 157292718)))) (.spT (.spC (.spT (.lf 104879765 104879765) (.lf 125172889 125172889)) (.spT (.lf 105010385 105010385) (.lf 125367979 125367979))) (.spC (.spT (.lf 145466013 145466013) (.lf 153502884 157519578)) (.spT (.lf 145725573 145725573) (.lf 153803281 157744876))))) (.spC (.spT (.spC (.spT (.lf 105158229 105158229) (.lf 125582728 125582728)) (.spT (.lf 105322567 105322567) (.lf 125816319 125816319))) (.spC (.spT (.lf 146007228 146007228) (.lf 154142594 158077962)) (.spT (.lf 146310071 146310071) (.lf 154519287 158379316)))) (.spT (.spC (.spT (.lf 105502728 105502728) (.lf 126067999 126067999)) (.spT (.lf 105698095 105698095) (.lf 126337076 126337076))) (.spC (.spT (.lf 146633270 146633270) (.lf 154933303 158720652)) (.spT (.lf 146976057 146976057) (.lf 155312113 159099462)))))) (.spC (.spC (.spT (.spC (.spT (.lf 105908099 105908099) (.lf 126622914 126622914)) (.spT (.lf 106132215 106132215) (.lf 126924926 126924926))) (.spC (.spT (.lf 147337729 147337729) (.lf 155797147 159487946)) (.spT (.lf 147717637 147717637) (.lf 156178628 159793131)))) (.spT (.spC (.spT (.lf 106369959 106369959) (.lf 127242572 127242572)) (.spT (.lf 106620886 106620886) (.lf 127575353 127575353))) (.spC (.spT (.lf 148115184 148115184) (.lf 156600317 160198608)) (.spT (.lf 148529820 148529820) (.lf 157060005 160658296))))) (.spC (.spT (.spC (.spT (.lf 106884583 106884583) (.lf 127922811 127922811)) (.spT (.lf 107160670 107160670) (.lf 128284524 128284524))) (.spC (.spT (.lf 148961040 148961040) (.lf 157633655 161066097)) (.spT (.lf 149408377 149408377) (.lf 158096830 161606467)))) (.spT (.spC (.spT (.lf 107448797 107448797) (.lf 128660101 128660101)) (.spT (.lf 107748640 107748640) (.lf 129049183 129049183))) (.spC (.spT (.lf 149871404 149871404) (.lf 158560004 161996502)) (.spT (.lf 150349727 150349727) (.lf 159181199 162617697))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩) (by decide +kernel) c4_B0b_sub_163_p0 c4_B0b_sub_163_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩) (by decide +kernel) c4_B0b_sub_163_p2 c4_B0b_sub_163_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩) (by decide +kernel) c4_B0b_sub_163_p4 c4_B0b_sub_163_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩) (by decide +kernel) c4_B0b_sub_163_p6 c4_B0b_sub_163_p7)))

private theorem c4_B0b_sub_164_p0 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 195623293 195623293) (.lf 236025699 236025699)) (.spT (.lf 196405592 196405592) (.lf 237055689 237055689))) (.spC (.spT (.lf 276428105 276428105) (.lf 290294086 302232350)) (.spT (.lf 277705786 277705786) (.lf 291715703 303369643)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_164_p1 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 197303149 197303149) (.lf 238220824 238220824)) (.spT (.lf 198306902 198306902) (.lf 239510615 239510615))) (.spC (.spT (.lf 279138499 279138499) (.lf 293428346 304683112)) (.spT (.lf 280714328 280714328) (.lf 295154395 306265323)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_164_p2 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 199409216 199409216) (.lf 240916234 240916234)) (.spT (.lf 200603645 200603645) (.lf 242430242 242430242))) (.spC (.spT (.lf 282423253 282423253) (.lf 297314076 308072806)) (.spT (.lf 284256840 284256840) (.lf 299499138 309966526)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_164_p3 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 201884748 201884748) (.lf 244046369 244046369)) (.spT (.lf 203247932 203247932) (.lf 245759336 245759336))) (.spC (.spT (.lf 286207990 286207990) (.lf 301700815 311947392)) (.spT (.lf 288270740 288270740) (.lf 304064779 314015860)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_164 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 195623293 195623293) (.lf 236025699 236025699)) (.spT (.lf 196405592 196405592) (.lf 237055689 237055689))) (.spC (.spT (.lf 276428105 276428105) (.lf 290294086 302232350)) (.spT (.lf 277705786 277705786) (.lf 291715703 303369643)))) (.spT (.spC (.spT (.lf 197303149 197303149) (.lf 238220824 238220824)) (.spT (.lf 198306902 198306902) (.lf 239510615 239510615))) (.spC (.spT (.lf 279138499 279138499) (.lf 293428346 304683112)) (.spT (.lf 280714328 280714328) (.lf 295154395 306265323))))) (.spC (.spT (.spC (.spT (.lf 199409216 199409216) (.lf 240916234 240916234)) (.spT (.lf 200603645 200603645) (.lf 242430242 242430242))) (.spC (.spT (.lf 282423253 282423253) (.lf 297314076 308072806)) (.spT (.lf 284256840 284256840) (.lf 299499138 309966526)))) (.spT (.spC (.spT (.lf 201884748 201884748) (.lf 244046369 244046369)) (.spT (.lf 203247932 203247932) (.lf 245759336 245759336))) (.spC (.spT (.lf 286207990 286207990) (.lf 301700815 311947392)) (.spT (.lf 288270740 288270740) (.lf 304064779 314015860)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) c4_B0b_sub_164_p0 c4_B0b_sub_164_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) c4_B0b_sub_164_p2 c4_B0b_sub_164_p3))

private theorem c4_B0b_sub_165_p0 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩
      (.spC (.spT (.spC (.lf 368802620 386080970) (.lf 368802620 386080970)) (.lf 445106611 471128126)) (.spT (.spC (.lf 372721187 389751299) (.lf 372721187 389751299)) (.lf 450807484 475082715))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_165_p1 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.lf 521671108 554870602) (.lf 558777421 597433725)) (.spT (.lf 527746035 559779048) (.lf 566469539 602928095))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_165_p2 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩
      (.spC (.spT (.spC (.lf 378201368 394880953) (.lf 378201368 394880953)) (.lf 457435779 480650161)) (.spT (.spC (.lf 384998781 399985054) (.lf 384998781 399985054)) (.lf 464653701 486277885))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_165_p3 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.lf 537177463 567195344) (.lf 575386738 609899829)) (.spT (.lf 544478865 573860883) (.lf 584430145 618378022))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_165 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.lf 368802620 386080970) (.lf 368802620 386080970)) (.lf 445106611 471128126)) (.spT (.spC (.lf 372721187 389751299) (.lf 372721187 389751299)) (.lf 450807484 475082715))) (.spC (.spT (.lf 521671108 554870602) (.lf 558777421 597433725)) (.spT (.lf 527746035 559779048) (.lf 566469539 602928095)))) (.spT (.spC (.spT (.spC (.lf 378201368 394880953) (.lf 378201368 394880953)) (.lf 457435779 480650161)) (.spT (.spC (.lf 384998781 399985054) (.lf 384998781 399985054)) (.lf 464653701 486277885))) (.spC (.spT (.lf 537177463 567195344) (.lf 575386738 609899829)) (.spT (.lf 544478865 573860883) (.lf 584430145 618378022))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩) (by decide +kernel) c4_B0b_sub_165_p0 c4_B0b_sub_165_p1) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩) (by decide +kernel) c4_B0b_sub_165_p2 c4_B0b_sub_165_p3))

private theorem c4_B0b_sub_166_p0 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩
      (.spC (.spT (.spC (.lf 707698019 768059742) (.lf 711869127 770840480)) (.spC (.lf 857618194 941903859) (.lf 857618194 941903859))) (.spT (.spC (.lf 728685714 783296462) (.lf 734423397 787599724)) (.spC (.lf 884790256 961708719) (.lf 884790256 961708719)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_166_p1 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 999579862 1115542636) (.lf 999579862 1115542636)) (.lf 1137597165 1287018679)) (.spT (.lf 1033470113 1138346361) (.lf 1175868918 1312029751))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_166 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 707698019 768059742) (.lf 711869127 770840480)) (.spC (.lf 857618194 941903859) (.lf 857618194 941903859))) (.spT (.spC (.lf 728685714 783296462) (.lf 734423397 787599724)) (.spC (.lf 884790256 961708719) (.lf 884790256 961708719)))) (.spC (.spT (.spC (.lf 999579862 1115542636) (.lf 999579862 1115542636)) (.lf 1137597165 1287018679)) (.spT (.lf 1033470113 1138346361) (.lf 1175868918 1312029751)))) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩) (by decide +kernel) c4_B0b_sub_166_p0 c4_B0b_sub_166_p1)

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 104673434 104673434) (.lf 124845326 124845326)) (.spT (.lf 104767160 104767160) (.lf 124998348 124998348))) (.spC (.spT (.lf 145017218 145017218) (.lf 152943478 157068460)) (.spT (.lf 145229536 145229536) (.lf 153242487 157292718)))) (.spT (.spC (.spT (.lf 104879765 104879765) (.lf 125172889 125172889)) (.spT (.lf 105010385 105010385) (.lf 125367979 125367979))) (.spC (.spT (.lf 145466013 145466013) (.lf 153502884 157519578)) (.spT (.lf 145725573 145725573) (.lf 153803281 157744876))))) (.spC (.spT (.spC (.spT (.lf 105158229 105158229) (.lf 125582728 125582728)) (.spT (.lf 105322567 105322567) (.lf 125816319 125816319))) (.spC (.spT (.lf 146007228 146007228) (.lf 154142594 158077962)) (.spT (.lf 146310071 146310071) (.lf 154519287 158379316)))) (.spT (.spC (.spT (.lf 105502728 105502728) (.lf 126067999 126067999)) (.spT (.lf 105698095 105698095) (.lf 126337076 126337076))) (.spC (.spT (.lf 146633270 146633270) (.lf 154933303 158720652)) (.spT (.lf 146976057 146976057) (.lf 155312113 159099462)))))) (.spC (.spC (.spT (.spC (.spT (.lf 105908099 105908099) (.lf 126622914 126622914)) (.spT (.lf 106132215 106132215) (.lf 126924926 126924926))) (.spC (.spT (.lf 147337729 147337729) (.lf 155797147 159487946)) (.spT (.lf 147717637 147717637) (.lf 156178628 159793131)))) (.spT (.spC (.spT (.lf 106369959 106369959) (.lf 127242572 127242572)) (.spT (.lf 106620886 106620886) (.lf 127575353 127575353))) (.spC (.spT (.lf 148115184 148115184) (.lf 156600317 160198608)) (.spT (.lf 148529820 148529820) (.lf 157060005 160658296))))) (.spC (.spT (.spC (.spT (.lf 106884583 106884583) (.lf 127922811 127922811)) (.spT (.lf 107160670 107160670) (.lf 128284524 128284524))) (.spC (.spT (.lf 148961040 148961040) (.lf 157633655 161066097)) (.spT (.lf 149408377 149408377) (.lf 158096830 161606467)))) (.spT (.spC (.spT (.lf 107448797 107448797) (.lf 128660101 128660101)) (.spT (.lf 107748640 107748640) (.lf 129049183 129049183))) (.spC (.spT (.lf 149871404 149871404) (.lf 158560004 161996502)) (.spT (.lf 150349727 150349727) (.lf 159181199 162617697))))))) = true) ∧
    (evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 195623293 195623293) (.lf 236025699 236025699)) (.spT (.lf 196405592 196405592) (.lf 237055689 237055689))) (.spC (.spT (.lf 276428105 276428105) (.lf 290294086 302232350)) (.spT (.lf 277705786 277705786) (.lf 291715703 303369643)))) (.spT (.spC (.spT (.lf 197303149 197303149) (.lf 238220824 238220824)) (.spT (.lf 198306902 198306902) (.lf 239510615 239510615))) (.spC (.spT (.lf 279138499 279138499) (.lf 293428346 304683112)) (.spT (.lf 280714328 280714328) (.lf 295154395 306265323))))) (.spC (.spT (.spC (.spT (.lf 199409216 199409216) (.lf 240916234 240916234)) (.spT (.lf 200603645 200603645) (.lf 242430242 242430242))) (.spC (.spT (.lf 282423253 282423253) (.lf 297314076 308072806)) (.spT (.lf 284256840 284256840) (.lf 299499138 309966526)))) (.spT (.spC (.spT (.lf 201884748 201884748) (.lf 244046369 244046369)) (.spT (.lf 203247932 203247932) (.lf 245759336 245759336))) (.spC (.spT (.lf 286207990 286207990) (.lf 301700815 311947392)) (.spT (.lf 288270740 288270740) (.lf 304064779 314015860)))))) = true) ∧
    (evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.lf 368802620 386080970) (.lf 368802620 386080970)) (.lf 445106611 471128126)) (.spT (.spC (.lf 372721187 389751299) (.lf 372721187 389751299)) (.lf 450807484 475082715))) (.spC (.spT (.lf 521671108 554870602) (.lf 558777421 597433725)) (.spT (.lf 527746035 559779048) (.lf 566469539 602928095)))) (.spT (.spC (.spT (.spC (.lf 378201368 394880953) (.lf 378201368 394880953)) (.lf 457435779 480650161)) (.spT (.spC (.lf 384998781 399985054) (.lf 384998781 399985054)) (.lf 464653701 486277885))) (.spC (.spT (.lf 537177463 567195344) (.lf 575386738 609899829)) (.spT (.lf 544478865 573860883) (.lf 584430145 618378022))))) = true) ∧
    (evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 707698019 768059742) (.lf 711869127 770840480)) (.spC (.lf 857618194 941903859) (.lf 857618194 941903859))) (.spT (.spC (.lf 728685714 783296462) (.lf 734423397 787599724)) (.spC (.lf 884790256 961708719) (.lf 884790256 961708719)))) (.spC (.spT (.spC (.lf 999579862 1115542636) (.lf 999579862 1115542636)) (.lf 1137597165 1287018679)) (.spT (.lf 1033470113 1138346361) (.lf 1175868918 1312029751)))) = true) :=
  ⟨c4_B0b_sub_163, c4_B0b_sub_164, c4_B0b_sub_165, c4_B0b_sub_166⟩

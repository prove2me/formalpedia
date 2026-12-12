-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1a_P09_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:33:34.257976+00:00
-- url     : https://prove2.me/submissions/1f290887-075d-4741-8144-4071fec42136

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
import Definitions.hex_eb.hex_86.Def_YuHalf_Cert_Data_C4_B1a_Base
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

private theorem c4_B1a_sub_174_p0 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16932445 16932445) (.lf 22379190 22379190)) (.spT (.lf 16918679 16918679) (.lf 22360996 22360996))) (.spC (.spT (.lf 27825935 27825935) (.lf 30245622 30706438)) (.spT (.lf 27803313 27803313) (.lf 30216100 30676916)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_174_p1 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩ ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16905048 16905048) (.lf 22342980 22342980)) (.spT (.lf 16891549 16891549) (.lf 22325139 22325139))) (.spC (.spT (.lf 27780912 27780912) (.lf 30201360 30664676)) (.spT (.lf 27758729 27758729) (.lf 30171881 30635197)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_174_p2 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩ ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16878184 16878184) (.lf 22307474 22307474)) (.spT (.lf 16864951 16864951) (.lf 22289984 22289984))) (.spC (.spT (.lf 27736765 27736765) (.lf 30157170 30605632)) (.spT (.lf 27715018 27715018) (.lf 30127734 30576196)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_174_p3 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩ ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16851849 16851849) (.lf 22272668 22272668)) (.spT (.lf 16838877 16838877) (.lf 22255524 22255524))) (.spC (.spT (.lf 27693487 27693487) (.lf 30113016 30549269)) (.spT (.lf 27672171 27672171) (.lf 30098320 30534572)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_174_p4 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16826036 16826036) (.lf 22238552 22238552)) (.spT (.lf 16813325 16813325) (.lf 22221752 22221752))) (.spC (.spT (.lf 27651068 27651068) (.lf 30068876 30505032)) (.spT (.lf 27630179 27630179) (.lf 30039527 30475682)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_174_p5 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩ ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16800742 16800742) (.lf 22205122 22205122)) (.spT (.lf 16788288 16788288) (.lf 22188661 22188661))) (.spC (.spT (.lf 27609501 27609501) (.lf 30024866 30448888)) (.spT (.lf 27589034 27589034) (.lf 30010206 30434227)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_174_p6 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩ ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16775961 16775961) (.lf 22172369 22172369)) (.spT (.lf 16763761 16763761) (.lf 22156245 22156245))) (.spC (.spT (.lf 27568777 27568777) (.lf 29980863 30407385)) (.spT (.lf 27548729 27548729) (.lf 29966224 30378106)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_174_p7 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16751688 16751688) (.lf 22140288 22140288)) (.spT (.lf 16739741 16739741) (.lf 22124498 22124498))) (.spC (.spT (.lf 27528888 27528888) (.lf 29951606 30363369)) (.spT (.lf 27509255 27509255) (.lf 29922371 30334134)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_174 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16932445 16932445) (.lf 22379190 22379190)) (.spT (.lf 16918679 16918679) (.lf 22360996 22360996))) (.spC (.spT (.lf 27825935 27825935) (.lf 30245622 30706438)) (.spT (.lf 27803313 27803313) (.lf 30216100 30676916)))) (.spT (.spC (.spT (.lf 16905048 16905048) (.lf 22342980 22342980)) (.spT (.lf 16891549 16891549) (.lf 22325139 22325139))) (.spC (.spT (.lf 27780912 27780912) (.lf 30201360 30664676)) (.spT (.lf 27758729 27758729) (.lf 30171881 30635197))))) (.spC (.spT (.spC (.spT (.lf 16878184 16878184) (.lf 22307474 22307474)) (.spT (.lf 16864951 16864951) (.lf 22289984 22289984))) (.spC (.spT (.lf 27736765 27736765) (.lf 30157170 30605632)) (.spT (.lf 27715018 27715018) (.lf 30127734 30576196)))) (.spT (.spC (.spT (.lf 16851849 16851849) (.lf 22272668 22272668)) (.spT (.lf 16838877 16838877) (.lf 22255524 22255524))) (.spC (.spT (.lf 27693487 27693487) (.lf 30113016 30549269)) (.spT (.lf 27672171 27672171) (.lf 30098320 30534572)))))) (.spC (.spC (.spT (.spC (.spT (.lf 16826036 16826036) (.lf 22238552 22238552)) (.spT (.lf 16813325 16813325) (.lf 22221752 22221752))) (.spC (.spT (.lf 27651068 27651068) (.lf 30068876 30505032)) (.spT (.lf 27630179 27630179) (.lf 30039527 30475682)))) (.spT (.spC (.spT (.lf 16800742 16800742) (.lf 22205122 22205122)) (.spT (.lf 16788288 16788288) (.lf 22188661 22188661))) (.spC (.spT (.lf 27609501 27609501) (.lf 30024866 30448888)) (.spT (.lf 27589034 27589034) (.lf 30010206 30434227))))) (.spC (.spT (.spC (.spT (.lf 16775961 16775961) (.lf 22172369 22172369)) (.spT (.lf 16763761 16763761) (.lf 22156245 22156245))) (.spC (.spT (.lf 27568777 27568777) (.lf 29980863 30407385)) (.spT (.lf 27548729 27548729) (.lf 29966224 30378106)))) (.spT (.spC (.spT (.lf 16751688 16751688) (.lf 22140288 22140288)) (.spT (.lf 16739741 16739741) (.lf 22124498 22124498))) (.spC (.spT (.lf 27528888 27528888) (.lf 29951606 30363369)) (.spT (.lf 27509255 27509255) (.lf 29922371 30334134))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩) (by decide +kernel) c4_B1a_sub_174_p0 c4_B1a_sub_174_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩) (by decide +kernel) c4_B1a_sub_174_p2 c4_B1a_sub_174_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩) (by decide +kernel) c4_B1a_sub_174_p4 c4_B1a_sub_174_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩) (by decide +kernel) c4_B1a_sub_174_p6 c4_B1a_sub_174_p7)))

private theorem c4_B1a_sub_175_p0 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16727919 16727919) (.lf 22108873 22108873)) (.spT (.lf 16716222 16716222) (.lf 22093413 22093413))) (.spC (.spT (.lf 27489827 27489827) (.lf 29907785 30304967)) (.spT (.lf 27470604 27470604) (.lf 29893189 30290371)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_175_p1 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩ ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16704648 16704648) (.lf 22078117 22078117)) (.spT (.lf 16693199 16693199) (.lf 22062984 22062984))) (.spC (.spT (.lf 27451586 27451586) (.lf 29864011 30263720)) (.spT (.lf 27432770 27432770) (.lf 29864011 30249138)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_175_p2 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩ ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16681873 16681873) (.lf 22048015 22048015)) (.spT (.lf 16670669 16670669) (.lf 22033207 22033207))) (.spC (.spT (.lf 27414157 27414157) (.lf 29820314 30215721)) (.spT (.lf 27395745 27395745) (.lf 29820314 30201160)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_175_p3 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩ ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16659587 16659587) (.lf 22018560 22018560)) (.spT (.lf 16648626 16648626) (.lf 22004074 22004074))) (.spC (.spT (.lf 27377533 27377533) (.lf 29791207 30174578)) (.spT (.lf 27359521 27359521) (.lf 29776661 30160032)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_175_p4 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16637787 16637787) (.lf 21989747 21989747)) (.spT (.lf 16627067 16627067) (.lf 21975580 21975580))) (.spC (.spT (.lf 27341708 27341708) (.lf 29762249 30130976)) (.spT (.lf 27324093 27324093) (.lf 29747724 30116451)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_175_p5 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩ ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16616468 16616468) (.lf 21961571 21961571)) (.spT (.lf 16605988 16605988) (.lf 21947721 21947721))) (.spC (.spT (.lf 27306675 27306675) (.lf 29733198 30089933)) (.spT (.lf 27289453 27289453) (.lf 29718687 30075422)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_175_p6 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩ ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16595628 16595628) (.lf 21934027 21934027)) (.spT (.lf 16585385 16585385) (.lf 21920490 21920490))) (.spC (.spT (.lf 27272426 27272426) (.lf 29689651 30048897)) (.spT (.lf 27255594 27255594) (.lf 29675154 30034400)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_175_p7 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16575261 16575261) (.lf 21907108 21907108)) (.spT (.lf 16565254 16565254) (.lf 21893882 21893882))) (.spC (.spT (.lf 27238956 27238956) (.lf 29660657 30005315)) (.spT (.lf 27222511 27222511) (.lf 29646181 29990839)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_175 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16727919 16727919) (.lf 22108873 22108873)) (.spT (.lf 16716222 16716222) (.lf 22093413 22093413))) (.spC (.spT (.lf 27489827 27489827) (.lf 29907785 30304967)) (.spT (.lf 27470604 27470604) (.lf 29893189 30290371)))) (.spT (.spC (.spT (.lf 16704648 16704648) (.lf 22078117 22078117)) (.spT (.lf 16693199 16693199) (.lf 22062984 22062984))) (.spC (.spT (.lf 27451586 27451586) (.lf 29864011 30263720)) (.spT (.lf 27432770 27432770) (.lf 29864011 30249138))))) (.spC (.spT (.spC (.spT (.lf 16681873 16681873) (.lf 22048015 22048015)) (.spT (.lf 16670669 16670669) (.lf 22033207 22033207))) (.spC (.spT (.lf 27414157 27414157) (.lf 29820314 30215721)) (.spT (.lf 27395745 27395745) (.lf 29820314 30201160)))) (.spT (.spC (.spT (.lf 16659587 16659587) (.lf 22018560 22018560)) (.spT (.lf 16648626 16648626) (.lf 22004074 22004074))) (.spC (.spT (.lf 27377533 27377533) (.lf 29791207 30174578)) (.spT (.lf 27359521 27359521) (.lf 29776661 30160032)))))) (.spC (.spC (.spT (.spC (.spT (.lf 16637787 16637787) (.lf 21989747 21989747)) (.spT (.lf 16627067 16627067) (.lf 21975580 21975580))) (.spC (.spT (.lf 27341708 27341708) (.lf 29762249 30130976)) (.spT (.lf 27324093 27324093) (.lf 29747724 30116451)))) (.spT (.spC (.spT (.lf 16616468 16616468) (.lf 21961571 21961571)) (.spT (.lf 16605988 16605988) (.lf 21947721 21947721))) (.spC (.spT (.lf 27306675 27306675) (.lf 29733198 30089933)) (.spT (.lf 27289453 27289453) (.lf 29718687 30075422))))) (.spC (.spT (.spC (.spT (.lf 16595628 16595628) (.lf 21934027 21934027)) (.spT (.lf 16585385 16585385) (.lf 21920490 21920490))) (.spC (.spT (.lf 27272426 27272426) (.lf 29689651 30048897)) (.spT (.lf 27255594 27255594) (.lf 29675154 30034400)))) (.spT (.spC (.spT (.lf 16575261 16575261) (.lf 21907108 21907108)) (.spT (.lf 16565254 16565254) (.lf 21893882 21893882))) (.spC (.spT (.lf 27238956 27238956) (.lf 29660657 30005315)) (.spT (.lf 27222511 27222511) (.lf 29646181 29990839))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩) (by decide +kernel) c4_B1a_sub_175_p0 c4_B1a_sub_175_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩) (by decide +kernel) c4_B1a_sub_175_p2 c4_B1a_sub_175_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩) (by decide +kernel) c4_B1a_sub_175_p4 c4_B1a_sub_175_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩) (by decide +kernel) c4_B1a_sub_175_p6 c4_B1a_sub_175_p7)))

private theorem c4_B1a_sub_176_p0 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16555364 16555364) (.lf 21880811 21880811)) (.spT (.lf 16545590 16545590) (.lf 21867894 21867894))) (.spC (.spT (.lf 27206258 27206258) (.lf 29618010 29965049)) (.spT (.lf 27190197 27190197) (.lf 29618010 29950587)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_176_p1 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩ ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16535933 16535933) (.lf 21855130 21855130)) (.spT (.lf 16526391 16526391) (.lf 21842519 21842519))) (.spC (.spT (.lf 27174327 27174327) (.lf 29603548 29936064)) (.spT (.lf 27158647 27158647) (.lf 29574652 29907169)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_176_p2 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩ ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16516965 16516965) (.lf 21830060 21830060)) (.spT (.lf 16507653 16507653) (.lf 21817753 21817753))) (.spC (.spT (.lf 27143156 27143156) (.lf 29574652 29895229)) (.spT (.lf 27127853 27127853) (.lf 29545785 29866361)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_176_p3 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩ ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16498456 16498456) (.lf 21805597 21805597)) (.spT (.lf 16489373 16489373) (.lf 21793592 21793592))) (.spC (.spT (.lf 27112739 27112739) (.lf 29531365 29851881)) (.spT (.lf 27097812 27097812) (.lf 29516946 29837462)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_176_p4 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423240626569648328694283223695360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16480403 16480403) (.lf 21781737 21781737)) (.spT (.lf 16471546 16471546) (.lf 21770031 21770031))) (.spC (.spT (.lf 27083071 27083071) (.lf 29502540 29811174)) (.spT (.lf 27068516 27068516) (.lf 29488134 29796768)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_176_p5 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423240626569648328694283223695360, 0, true⟩ ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16462802 16462802) (.lf 21758474 21758474)) (.spT (.lf 16454170 16454170) (.lf 21747066 21747066))) (.spC (.spT (.lf 27054147 27054147) (.lf 29473743 29782317)) (.spT (.lf 27039962 27039962) (.lf 29473743 29767925)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_176_p6 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩ ⟨6277101735386680763835789423240936054658150039351948476416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16445650 16445650) (.lf 21735806 21735806)) (.spT (.lf 16437242 16437242) (.lf 21724693 21724693))) (.spC (.spT (.lf 27025961 27025961) (.lf 29459351 29756032)) (.spT (.lf 27012143 27012143) (.lf 29444974 29727277)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_176_p7 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423240936054658150039351948476416, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16428945 16428945) (.lf 21713726 21713726)) (.spT (.lf 16420758 16420758) (.lf 21702907 21702907))) (.spC (.spT (.lf 26998508 26998508) (.lf 29430597 29712853)) (.spT (.lf 26985055 26985055) (.lf 29416233 29698490)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_176 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16555364 16555364) (.lf 21880811 21880811)) (.spT (.lf 16545590 16545590) (.lf 21867894 21867894))) (.spC (.spT (.lf 27206258 27206258) (.lf 29618010 29965049)) (.spT (.lf 27190197 27190197) (.lf 29618010 29950587)))) (.spT (.spC (.spT (.lf 16535933 16535933) (.lf 21855130 21855130)) (.spT (.lf 16526391 16526391) (.lf 21842519 21842519))) (.spC (.spT (.lf 27174327 27174327) (.lf 29603548 29936064)) (.spT (.lf 27158647 27158647) (.lf 29574652 29907169))))) (.spC (.spT (.spC (.spT (.lf 16516965 16516965) (.lf 21830060 21830060)) (.spT (.lf 16507653 16507653) (.lf 21817753 21817753))) (.spC (.spT (.lf 27143156 27143156) (.lf 29574652 29895229)) (.spT (.lf 27127853 27127853) (.lf 29545785 29866361)))) (.spT (.spC (.spT (.lf 16498456 16498456) (.lf 21805597 21805597)) (.spT (.lf 16489373 16489373) (.lf 21793592 21793592))) (.spC (.spT (.lf 27112739 27112739) (.lf 29531365 29851881)) (.spT (.lf 27097812 27097812) (.lf 29516946 29837462)))))) (.spC (.spC (.spT (.spC (.spT (.lf 16480403 16480403) (.lf 21781737 21781737)) (.spT (.lf 16471546 16471546) (.lf 21770031 21770031))) (.spC (.spT (.lf 27083071 27083071) (.lf 29502540 29811174)) (.spT (.lf 27068516 27068516) (.lf 29488134 29796768)))) (.spT (.spC (.spT (.lf 16462802 16462802) (.lf 21758474 21758474)) (.spT (.lf 16454170 16454170) (.lf 21747066 21747066))) (.spC (.spT (.lf 27054147 27054147) (.lf 29473743 29782317)) (.spT (.lf 27039962 27039962) (.lf 29473743 29767925))))) (.spC (.spT (.spC (.spT (.lf 16445650 16445650) (.lf 21735806 21735806)) (.spT (.lf 16437242 16437242) (.lf 21724693 21724693))) (.spC (.spT (.lf 27025961 27025961) (.lf 29459351 29756032)) (.spT (.lf 27012143 27012143) (.lf 29444974 29727277)))) (.spT (.spC (.spT (.lf 16428945 16428945) (.lf 21713726 21713726)) (.spT (.lf 16420758 16420758) (.lf 21702907 21702907))) (.spC (.spT (.lf 26998508 26998508) (.lf 29430597 29712853)) (.spT (.lf 26985055 26985055) (.lf 29416233 29698490))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩) (by decide +kernel) c4_B1a_sub_176_p0 c4_B1a_sub_176_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩) (by decide +kernel) c4_B1a_sub_176_p2 c4_B1a_sub_176_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240626569648328694283223695360, 0, true⟩) (by decide +kernel) c4_B1a_sub_176_p4 c4_B1a_sub_176_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240936054658150039351948476416, 0, true⟩) (by decide +kernel) c4_B1a_sub_176_p6 c4_B1a_sub_176_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16932445 16932445) (.lf 22379190 22379190)) (.spT (.lf 16918679 16918679) (.lf 22360996 22360996))) (.spC (.spT (.lf 27825935 27825935) (.lf 30245622 30706438)) (.spT (.lf 27803313 27803313) (.lf 30216100 30676916)))) (.spT (.spC (.spT (.lf 16905048 16905048) (.lf 22342980 22342980)) (.spT (.lf 16891549 16891549) (.lf 22325139 22325139))) (.spC (.spT (.lf 27780912 27780912) (.lf 30201360 30664676)) (.spT (.lf 27758729 27758729) (.lf 30171881 30635197))))) (.spC (.spT (.spC (.spT (.lf 16878184 16878184) (.lf 22307474 22307474)) (.spT (.lf 16864951 16864951) (.lf 22289984 22289984))) (.spC (.spT (.lf 27736765 27736765) (.lf 30157170 30605632)) (.spT (.lf 27715018 27715018) (.lf 30127734 30576196)))) (.spT (.spC (.spT (.lf 16851849 16851849) (.lf 22272668 22272668)) (.spT (.lf 16838877 16838877) (.lf 22255524 22255524))) (.spC (.spT (.lf 27693487 27693487) (.lf 30113016 30549269)) (.spT (.lf 27672171 27672171) (.lf 30098320 30534572)))))) (.spC (.spC (.spT (.spC (.spT (.lf 16826036 16826036) (.lf 22238552 22238552)) (.spT (.lf 16813325 16813325) (.lf 22221752 22221752))) (.spC (.spT (.lf 27651068 27651068) (.lf 30068876 30505032)) (.spT (.lf 27630179 27630179) (.lf 30039527 30475682)))) (.spT (.spC (.spT (.lf 16800742 16800742) (.lf 22205122 22205122)) (.spT (.lf 16788288 16788288) (.lf 22188661 22188661))) (.spC (.spT (.lf 27609501 27609501) (.lf 30024866 30448888)) (.spT (.lf 27589034 27589034) (.lf 30010206 30434227))))) (.spC (.spT (.spC (.spT (.lf 16775961 16775961) (.lf 22172369 22172369)) (.spT (.lf 16763761 16763761) (.lf 22156245 22156245))) (.spC (.spT (.lf 27568777 27568777) (.lf 29980863 30407385)) (.spT (.lf 27548729 27548729) (.lf 29966224 30378106)))) (.spT (.spC (.spT (.lf 16751688 16751688) (.lf 22140288 22140288)) (.spT (.lf 16739741 16739741) (.lf 22124498 22124498))) (.spC (.spT (.lf 27528888 27528888) (.lf 29951606 30363369)) (.spT (.lf 27509255 27509255) (.lf 29922371 30334134))))))) = true) ∧
    (evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16727919 16727919) (.lf 22108873 22108873)) (.spT (.lf 16716222 16716222) (.lf 22093413 22093413))) (.spC (.spT (.lf 27489827 27489827) (.lf 29907785 30304967)) (.spT (.lf 27470604 27470604) (.lf 29893189 30290371)))) (.spT (.spC (.spT (.lf 16704648 16704648) (.lf 22078117 22078117)) (.spT (.lf 16693199 16693199) (.lf 22062984 22062984))) (.spC (.spT (.lf 27451586 27451586) (.lf 29864011 30263720)) (.spT (.lf 27432770 27432770) (.lf 29864011 30249138))))) (.spC (.spT (.spC (.spT (.lf 16681873 16681873) (.lf 22048015 22048015)) (.spT (.lf 16670669 16670669) (.lf 22033207 22033207))) (.spC (.spT (.lf 27414157 27414157) (.lf 29820314 30215721)) (.spT (.lf 27395745 27395745) (.lf 29820314 30201160)))) (.spT (.spC (.spT (.lf 16659587 16659587) (.lf 22018560 22018560)) (.spT (.lf 16648626 16648626) (.lf 22004074 22004074))) (.spC (.spT (.lf 27377533 27377533) (.lf 29791207 30174578)) (.spT (.lf 27359521 27359521) (.lf 29776661 30160032)))))) (.spC (.spC (.spT (.spC (.spT (.lf 16637787 16637787) (.lf 21989747 21989747)) (.spT (.lf 16627067 16627067) (.lf 21975580 21975580))) (.spC (.spT (.lf 27341708 27341708) (.lf 29762249 30130976)) (.spT (.lf 27324093 27324093) (.lf 29747724 30116451)))) (.spT (.spC (.spT (.lf 16616468 16616468) (.lf 21961571 21961571)) (.spT (.lf 16605988 16605988) (.lf 21947721 21947721))) (.spC (.spT (.lf 27306675 27306675) (.lf 29733198 30089933)) (.spT (.lf 27289453 27289453) (.lf 29718687 30075422))))) (.spC (.spT (.spC (.spT (.lf 16595628 16595628) (.lf 21934027 21934027)) (.spT (.lf 16585385 16585385) (.lf 21920490 21920490))) (.spC (.spT (.lf 27272426 27272426) (.lf 29689651 30048897)) (.spT (.lf 27255594 27255594) (.lf 29675154 30034400)))) (.spT (.spC (.spT (.lf 16575261 16575261) (.lf 21907108 21907108)) (.spT (.lf 16565254 16565254) (.lf 21893882 21893882))) (.spC (.spT (.lf 27238956 27238956) (.lf 29660657 30005315)) (.spT (.lf 27222511 27222511) (.lf 29646181 29990839))))))) = true) ∧
    (evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16555364 16555364) (.lf 21880811 21880811)) (.spT (.lf 16545590 16545590) (.lf 21867894 21867894))) (.spC (.spT (.lf 27206258 27206258) (.lf 29618010 29965049)) (.spT (.lf 27190197 27190197) (.lf 29618010 29950587)))) (.spT (.spC (.spT (.lf 16535933 16535933) (.lf 21855130 21855130)) (.spT (.lf 16526391 16526391) (.lf 21842519 21842519))) (.spC (.spT (.lf 27174327 27174327) (.lf 29603548 29936064)) (.spT (.lf 27158647 27158647) (.lf 29574652 29907169))))) (.spC (.spT (.spC (.spT (.lf 16516965 16516965) (.lf 21830060 21830060)) (.spT (.lf 16507653 16507653) (.lf 21817753 21817753))) (.spC (.spT (.lf 27143156 27143156) (.lf 29574652 29895229)) (.spT (.lf 27127853 27127853) (.lf 29545785 29866361)))) (.spT (.spC (.spT (.lf 16498456 16498456) (.lf 21805597 21805597)) (.spT (.lf 16489373 16489373) (.lf 21793592 21793592))) (.spC (.spT (.lf 27112739 27112739) (.lf 29531365 29851881)) (.spT (.lf 27097812 27097812) (.lf 29516946 29837462)))))) (.spC (.spC (.spT (.spC (.spT (.lf 16480403 16480403) (.lf 21781737 21781737)) (.spT (.lf 16471546 16471546) (.lf 21770031 21770031))) (.spC (.spT (.lf 27083071 27083071) (.lf 29502540 29811174)) (.spT (.lf 27068516 27068516) (.lf 29488134 29796768)))) (.spT (.spC (.spT (.lf 16462802 16462802) (.lf 21758474 21758474)) (.spT (.lf 16454170 16454170) (.lf 21747066 21747066))) (.spC (.spT (.lf 27054147 27054147) (.lf 29473743 29782317)) (.spT (.lf 27039962 27039962) (.lf 29473743 29767925))))) (.spC (.spT (.spC (.spT (.lf 16445650 16445650) (.lf 21735806 21735806)) (.spT (.lf 16437242 16437242) (.lf 21724693 21724693))) (.spC (.spT (.lf 27025961 27025961) (.lf 29459351 29756032)) (.spT (.lf 27012143 27012143) (.lf 29444974 29727277)))) (.spT (.spC (.spT (.lf 16428945 16428945) (.lf 21713726 21713726)) (.spT (.lf 16420758 16420758) (.lf 21702907 21702907))) (.spC (.spT (.lf 26998508 26998508) (.lf 29430597 29712853)) (.spT (.lf 26985055 26985055) (.lf 29416233 29698490))))))) = true) :=
  ⟨c4_B1a_sub_174, c4_B1a_sub_175, c4_B1a_sub_176⟩

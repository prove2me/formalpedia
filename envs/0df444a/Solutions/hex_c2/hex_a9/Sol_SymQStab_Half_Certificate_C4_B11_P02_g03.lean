-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B11_P02_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:21:18.735827+00:00
-- url     : https://prove2.me/submissions/050011ec-009d-4aeb-94e9-9357069c0e4b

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
import Definitions.hex_b6.hex_bf.Def_YuHalf_Cert_Data_C4_B11_Base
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

private theorem c4_B11_sub_73_p0 :
    evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 38421557 53872159) (.lf 38421557 53872159)) (.spC (.lf 38459096 53628153) (.lf 38459096 53628153))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_73_p1 :
    evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 38496672 53383890) (.spT (.lf 34018532 47174792) (.lf 38534267 53346295))) (.spC (.spT (.lf 34018532 47043184) (.lf 38534267 53214687)) (.spT (.lf 34051770 46943030) (.lf 38571916 53120564)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_73_p2 :
    evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34218906 46827621) (.lf 38590484 53008128)) (.spT (.lf 34101431 46746213) (.lf 38628170 52932756))) (.spC (.spT (.lf 34118099 46630021) (.lf 38647050 52819588)) (.spT (.lf 34151433 46529574) (.lf 38684810 52725188)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_73_p3 :
    evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34168101 46431966) (.lf 38703690 52630604)) (.spT (.lf 34218201 46347210) (.lf 38760440 52554937))) (.spC (.spT (.lf 34251633 46265404) (.lf 38798310 52479196)) (.spT (.lf 34285099 46164564) (.lf 38836218 52384427)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_73_p4 :
    evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34317693 46081363) (.lf 38873139 52307140)) (.spT (.lf 34351223 45999319) (.lf 38911119 52231178))) (.spC (.spT (.lf 34401583 45933138) (.lf 38968165 52174133)) (.spT (.lf 34435178 45850934) (.lf 39006219 52098024)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_73_p5 :
    evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34332833 45784643) (.lf 39063135 52040848)) (.spT (.lf 34383150 45699141) (.lf 39120384 51964515))) (.spC (.spT (.lf 34416793 45635612) (.lf 39158662 51907117)) (.spT (.lf 34467258 45568999) (.lf 39216080 51849699)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_73_p6 :
    evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34501003 45505501) (.lf 39254474 51792351)) (.spT (.lf 34551566 45438758) (.lf 39312004 51734821))) (.spC (.spT (.lf 34602278 45371856) (.lf 39369703 51677160)) (.spT (.lf 34652989 45324149) (.lf 39427401 51638694)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_73_p7 :
    evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34703751 45411251) (.lf 39485157 51580807)) (.spT (.lf 34771565 45360617) (.lf 39562314 51542228))) (.spC (.spT (.lf 34822600 45312880) (.lf 39620380 51503565)) (.spT (.lf 34873634 45265097) (.lf 39678446 51464854)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_73 :
    evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 38421557 53872159) (.lf 38421557 53872159)) (.spC (.lf 38459096 53628153) (.lf 38459096 53628153))) (.spC (.spC (.lf 38496672 53383890) (.spT (.lf 34018532 47174792) (.lf 38534267 53346295))) (.spC (.spT (.lf 34018532 47043184) (.lf 38534267 53214687)) (.spT (.lf 34051770 46943030) (.lf 38571916 53120564))))) (.spC (.spC (.spC (.spT (.lf 34218906 46827621) (.lf 38590484 53008128)) (.spT (.lf 34101431 46746213) (.lf 38628170 52932756))) (.spC (.spT (.lf 34118099 46630021) (.lf 38647050 52819588)) (.spT (.lf 34151433 46529574) (.lf 38684810 52725188)))) (.spC (.spC (.spT (.lf 34168101 46431966) (.lf 38703690 52630604)) (.spT (.lf 34218201 46347210) (.lf 38760440 52554937))) (.spC (.spT (.lf 34251633 46265404) (.lf 38798310 52479196)) (.spT (.lf 34285099 46164564) (.lf 38836218 52384427)))))) (.spC (.spC (.spC (.spC (.spT (.lf 34317693 46081363) (.lf 38873139 52307140)) (.spT (.lf 34351223 45999319) (.lf 38911119 52231178))) (.spC (.spT (.lf 34401583 45933138) (.lf 38968165 52174133)) (.spT (.lf 34435178 45850934) (.lf 39006219 52098024)))) (.spC (.spC (.spT (.lf 34332833 45784643) (.lf 39063135 52040848)) (.spT (.lf 34383150 45699141) (.lf 39120384 51964515))) (.spC (.spT (.lf 34416793 45635612) (.lf 39158662 51907117)) (.spT (.lf 34467258 45568999) (.lf 39216080 51849699))))) (.spC (.spC (.spC (.spT (.lf 34501003 45505501) (.lf 39254474 51792351)) (.spT (.lf 34551566 45438758) (.lf 39312004 51734821))) (.spC (.spT (.lf 34602278 45371856) (.lf 39369703 51677160)) (.spT (.lf 34652989 45324149) (.lf 39427401 51638694)))) (.spC (.spC (.spT (.lf 34703751 45411251) (.lf 39485157 51580807)) (.spT (.lf 34771565 45360617) (.lf 39562314 51542228))) (.spC (.spT (.lf 34822600 45312880) (.lf 39620380 51503565)) (.spT (.lf 34873634 45265097) (.lf 39678446 51464854))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩) (by decide +kernel) c4_B11_sub_73_p0 c4_B11_sub_73_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩) (by decide +kernel) c4_B11_sub_73_p2 c4_B11_sub_73_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩) (by decide +kernel) c4_B11_sub_73_p4 c4_B11_sub_73_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩) (by decide +kernel) c4_B11_sub_73_p6 c4_B11_sub_73_p7)))

private theorem c4_B11_sub_74_p0 :
    evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 55813714 78390629) (.lf 64652990 90765615)) (.spT (.lf 55977390 78164740) (.lf 64842588 90576017))) (.spC (.spT (.lf 56142030 77874447) (.lf 65033301 90322228)) (.spT (.lf 56306669 77902011) (.lf 65224015 90131514)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_74_p1 :
    evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 56527000 77662067) (.lf 65479240 89939424)) (.spT (.lf 56692768 77434042) (.lf 65671261 89747403))) (.spC (.spT (.lf 56914226 77257678) (.lf 65927791 89619138)) (.spT (.lf 56979931 77086327) (.lf 66153571 89490121)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_74_p2 :
    evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 57170164 77040741) (.lf 66374431 89356309)) (.spT (.lf 57450136 76915420) (.lf 66699477 89291300))) (.spC (.spT (.lf 57674552 76802004) (.lf 66960024 89226227)) (.spT (.lf 57900284 76753633) (.lf 67222098 89095190)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_74_p3 :
    evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 58156442 76698287) (.lf 67519497 89094445)) (.spT (.lf 58280057 76577639) (.lf 67816794 89028379))) (.spC (.spT (.lf 58773898 76462595) (.lf 68081982 88962021)) (.spT (.lf 58794476 76401383) (.lf 68415390 88962021)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_74 :
    evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 55813714 78390629) (.lf 64652990 90765615)) (.spT (.lf 55977390 78164740) (.lf 64842588 90576017))) (.spC (.spT (.lf 56142030 77874447) (.lf 65033301 90322228)) (.spT (.lf 56306669 77902011) (.lf 65224015 90131514)))) (.spC (.spC (.spT (.lf 56527000 77662067) (.lf 65479240 89939424)) (.spT (.lf 56692768 77434042) (.lf 65671261 89747403))) (.spC (.spT (.lf 56914226 77257678) (.lf 65927791 89619138)) (.spT (.lf 56979931 77086327) (.lf 66153571 89490121))))) (.spC (.spC (.spC (.spT (.lf 57170164 77040741) (.lf 66374431 89356309)) (.spT (.lf 57450136 76915420) (.lf 66699477 89291300))) (.spC (.spT (.lf 57674552 76802004) (.lf 66960024 89226227)) (.spT (.lf 57900284 76753633) (.lf 67222098 89095190)))) (.spC (.spC (.spT (.lf 58156442 76698287) (.lf 67519497 89094445)) (.spT (.lf 58280057 76577639) (.lf 67816794 89028379))) (.spC (.spT (.lf 58773898 76462595) (.lf 68081982 88962021)) (.spT (.lf 58794476 76401383) (.lf 68415390 88962021)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) c4_B11_sub_74_p0 c4_B11_sub_74_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) c4_B11_sub_74_p2 c4_B11_sub_74_p3))

private theorem c4_B11_sub_75_p0 :
    evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 99760873 139802900) (.lf 117150383 164514309)) (.spT (.lf 100543312 139149672) (.lf 118069210 164054896))) (.spC (.spT (.lf 101528290 139140350) (.lf 119225882 163823833)) (.spT (.lf 102424128 139158613) (.lf 120277875 163590057)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_75_p1 :
    evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 103429705 138793769) (.lf 121458737 163465075)) (.spT (.lf 104066649 138646639) (.lf 122769871 163584269))) (.spC (.spT (.lf 105570039 139369312) (.lf 123972156 163582624)) (.spT (.lf 106710776 139351235) (.lf 125311737 163826184)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_75 :
    evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 99760873 139802900) (.lf 117150383 164514309)) (.spT (.lf 100543312 139149672) (.lf 118069210 164054896))) (.spC (.spT (.lf 101528290 139140350) (.lf 119225882 163823833)) (.spT (.lf 102424128 139158613) (.lf 120277875 163590057)))) (.spC (.spC (.spT (.lf 103429705 138793769) (.lf 121458737 163465075)) (.spT (.lf 104066649 138646639) (.lf 122769871 163584269))) (.spC (.spT (.lf 105570039 139369312) (.lf 123972156 163582624)) (.spT (.lf 106710776 139351235) (.lf 125311737 163826184))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) c4_B11_sub_75_p0 c4_B11_sub_75_p1)

theorem c4_B11_sub_76 :
    evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 187224063 262641878) (.lf 221895185 311614839)) (.spT (.lf 191101484 262293543) (.lf 226490648 311396008))) (.spC (.spT (.lf 195432948 262070215) (.lf 231624235 311833234)) (.spT (.lf 200067722 263658054) (.lf 237117300 312748745)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_77 :
    evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 363513889 508011646) (.lf 363513889 508011646)) (.lf 498148663 702390601)) (.spT (.spC (.lf 379322054 508770814) (.lf 379322054 508770814)) (.lf 521897861 705032573))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_78 :
    evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.lf 712614328 993344509) (.lf 712614328 993344509)) (.spC (.lf 970998737 1370223680) (.lf 970998737 1370223680))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_79 :
    evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1213902205 1737546753) (.lf 1328029763 1908738090)) (.lf 1766645097 2591028610)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_bot_s1_3 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 4)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 4)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 38421557 53872159) (.lf 38421557 53872159)) (.spC (.lf 38459096 53628153) (.lf 38459096 53628153))) (.spC (.spC (.lf 38496672 53383890) (.spT (.lf 34018532 47174792) (.lf 38534267 53346295))) (.spC (.spT (.lf 34018532 47043184) (.lf 38534267 53214687)) (.spT (.lf 34051770 46943030) (.lf 38571916 53120564))))) (.spC (.spC (.spC (.spT (.lf 34218906 46827621) (.lf 38590484 53008128)) (.spT (.lf 34101431 46746213) (.lf 38628170 52932756))) (.spC (.spT (.lf 34118099 46630021) (.lf 38647050 52819588)) (.spT (.lf 34151433 46529574) (.lf 38684810 52725188)))) (.spC (.spC (.spT (.lf 34168101 46431966) (.lf 38703690 52630604)) (.spT (.lf 34218201 46347210) (.lf 38760440 52554937))) (.spC (.spT (.lf 34251633 46265404) (.lf 38798310 52479196)) (.spT (.lf 34285099 46164564) (.lf 38836218 52384427)))))) (.spC (.spC (.spC (.spC (.spT (.lf 34317693 46081363) (.lf 38873139 52307140)) (.spT (.lf 34351223 45999319) (.lf 38911119 52231178))) (.spC (.spT (.lf 34401583 45933138) (.lf 38968165 52174133)) (.spT (.lf 34435178 45850934) (.lf 39006219 52098024)))) (.spC (.spC (.spT (.lf 34332833 45784643) (.lf 39063135 52040848)) (.spT (.lf 34383150 45699141) (.lf 39120384 51964515))) (.spC (.spT (.lf 34416793 45635612) (.lf 39158662 51907117)) (.spT (.lf 34467258 45568999) (.lf 39216080 51849699))))) (.spC (.spC (.spC (.spT (.lf 34501003 45505501) (.lf 39254474 51792351)) (.spT (.lf 34551566 45438758) (.lf 39312004 51734821))) (.spC (.spT (.lf 34602278 45371856) (.lf 39369703 51677160)) (.spT (.lf 34652989 45324149) (.lf 39427401 51638694)))) (.spC (.spC (.spT (.lf 34703751 45411251) (.lf 39485157 51580807)) (.spT (.lf 34771565 45360617) (.lf 39562314 51542228))) (.spC (.spT (.lf 34822600 45312880) (.lf 39620380 51503565)) (.spT (.lf 34873634 45265097) (.lf 39678446 51464854))))))) = true) ∧
    (evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 55813714 78390629) (.lf 64652990 90765615)) (.spT (.lf 55977390 78164740) (.lf 64842588 90576017))) (.spC (.spT (.lf 56142030 77874447) (.lf 65033301 90322228)) (.spT (.lf 56306669 77902011) (.lf 65224015 90131514)))) (.spC (.spC (.spT (.lf 56527000 77662067) (.lf 65479240 89939424)) (.spT (.lf 56692768 77434042) (.lf 65671261 89747403))) (.spC (.spT (.lf 56914226 77257678) (.lf 65927791 89619138)) (.spT (.lf 56979931 77086327) (.lf 66153571 89490121))))) (.spC (.spC (.spC (.spT (.lf 57170164 77040741) (.lf 66374431 89356309)) (.spT (.lf 57450136 76915420) (.lf 66699477 89291300))) (.spC (.spT (.lf 57674552 76802004) (.lf 66960024 89226227)) (.spT (.lf 57900284 76753633) (.lf 67222098 89095190)))) (.spC (.spC (.spT (.lf 58156442 76698287) (.lf 67519497 89094445)) (.spT (.lf 58280057 76577639) (.lf 67816794 89028379))) (.spC (.spT (.lf 58773898 76462595) (.lf 68081982 88962021)) (.spT (.lf 58794476 76401383) (.lf 68415390 88962021)))))) = true) ∧
    (evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 99760873 139802900) (.lf 117150383 164514309)) (.spT (.lf 100543312 139149672) (.lf 118069210 164054896))) (.spC (.spT (.lf 101528290 139140350) (.lf 119225882 163823833)) (.spT (.lf 102424128 139158613) (.lf 120277875 163590057)))) (.spC (.spC (.spT (.lf 103429705 138793769) (.lf 121458737 163465075)) (.spT (.lf 104066649 138646639) (.lf 122769871 163584269))) (.spC (.spT (.lf 105570039 139369312) (.lf 123972156 163582624)) (.spT (.lf 106710776 139351235) (.lf 125311737 163826184))))) = true) ∧
    (evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 187224063 262641878) (.lf 221895185 311614839)) (.spT (.lf 191101484 262293543) (.lf 226490648 311396008))) (.spC (.spT (.lf 195432948 262070215) (.lf 231624235 311833234)) (.spT (.lf 200067722 263658054) (.lf 237117300 312748745)))) = true) ∧
    (evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 363513889 508011646) (.lf 363513889 508011646)) (.lf 498148663 702390601)) (.spT (.spC (.lf 379322054 508770814) (.lf 379322054 508770814)) (.lf 521897861 705032573))) = true) ∧
    (evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.lf 712614328 993344509) (.lf 712614328 993344509)) (.spC (.lf 970998737 1370223680) (.lf 970998737 1370223680))) = true) ∧
    (evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1213902205 1737546753) (.lf 1328029763 1908738090)) (.lf 1766645097 2591028610)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 4)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 4)) (B.ofRat 1 16)))) = true) :=
  ⟨c4_B11_sub_73, c4_B11_sub_74, c4_B11_sub_75, c4_B11_sub_76, c4_B11_sub_77, c4_B11_sub_78, c4_B11_sub_79, c4_B11_bot_s1_3⟩

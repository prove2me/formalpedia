-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B12_P03_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:46:20.196927+00:00
-- url     : https://prove2.me/submissions/9f270c0f-504e-4689-90c2-516c3909f9c1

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

private theorem c4_B12_sub_92_p0 :
    evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39927847 48252586) (.lf 45228003 54789446)) (.spT (.lf 39849939 48132880) (.lf 45139753 54568822))) (.spC (.spT (.lf 39791574 47944142) (.lf 45073641 54370658)) (.spT (.lf 39752753 47774515) (.lf 45029667 54194761)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_92_p1 :
    evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39587560 47567574) (.lf 44941975 53975316)) (.spT (.lf 39548938 47398442) (.lf 44898130 53799933))) (.spC (.spT (.lf 39559215 47235304) (.lf 44810438 53624293)) (.spT (.lf 39433148 47110178) (.lf 44766678 53405492)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_92_p2 :
    evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39394823 46942693) (.lf 44723170 53231889)) (.spT (.lf 39405135 46780436) (.lf 44635905 53057360))) (.spC (.spT (.lf 39279568 46612162) (.lf 44592326 52882958)) (.spT (.lf 39222058 46447240) (.lf 44527037 52708854)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_92_p3 :
    evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39183904 46279692) (.lf 44483723 52535216)) (.spT (.lf 39145657 46112119) (.lf 44440303 52361536))) (.spC (.spT (.lf 39175004 46034388) (.lf 44375226 52187984)) (.spT (.lf 39136766 45953724) (.lf 44331912 52014727)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_92_p4 :
    evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39080325 45791808) (.lf 44267978 51844071)) (.spT (.lf 39061252 45643529) (.lf 44246374 51692838))) (.spC (.spT (.lf 39004070 45479716) (.lf 44181602 51520169)) (.spT (.lf 38965999 45334674) (.lf 44138477 51369232)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_92_p5 :
    evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38946963 45186768) (.lf 44116914 51218378)) (.spT (.lf 38889968 45044952) (.lf 44052353 51067734))) (.spC (.spT (.lf 38870969 44897398) (.lf 44030832 50917238)) (.spT (.lf 38833046 44752922) (.lf 43987875 50766889)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_92_p6 :
    evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38795428 44609380) (.lf 43945263 50617521)) (.spT (.lf 38776494 44462182) (.lf 43923816 50467391))) (.spC (.spT (.lf 38738626 44317958) (.lf 43880922 50317303)) (.spT (.lf 38700814 44195319) (.lf 43838090 50188808)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_92_p7 :
    evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38577464 44136540) (.lf 43795259 50038636)) (.spT (.lf 38558628 44011116) (.lf 43773874 49910329))) (.spC (.spT (.lf 38539791 43864349) (.lf 43752490 49760680)) (.spT (.lf 38520982 43739108) (.lf 43731137 49632562)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_92 :
    evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 39927847 48252586) (.lf 45228003 54789446)) (.spT (.lf 39849939 48132880) (.lf 45139753 54568822))) (.spC (.spT (.lf 39791574 47944142) (.lf 45073641 54370658)) (.spT (.lf 39752753 47774515) (.lf 45029667 54194761)))) (.spC (.spC (.spT (.lf 39587560 47567574) (.lf 44941975 53975316)) (.spT (.lf 39548938 47398442) (.lf 44898130 53799933))) (.spC (.spT (.lf 39559215 47235304) (.lf 44810438 53624293)) (.spT (.lf 39433148 47110178) (.lf 44766678 53405492))))) (.spC (.spC (.spC (.spT (.lf 39394823 46942693) (.lf 44723170 53231889)) (.spT (.lf 39405135 46780436) (.lf 44635905 53057360))) (.spC (.spT (.lf 39279568 46612162) (.lf 44592326 52882958)) (.spT (.lf 39222058 46447240) (.lf 44527037 52708854)))) (.spC (.spC (.spT (.lf 39183904 46279692) (.lf 44483723 52535216)) (.spT (.lf 39145657 46112119) (.lf 44440303 52361536))) (.spC (.spT (.lf 39175004 46034388) (.lf 44375226 52187984)) (.spT (.lf 39136766 45953724) (.lf 44331912 52014727)))))) (.spC (.spC (.spC (.spC (.spT (.lf 39080325 45791808) (.lf 44267978 51844071)) (.spT (.lf 39061252 45643529) (.lf 44246374 51692838))) (.spC (.spT (.lf 39004070 45479716) (.lf 44181602 51520169)) (.spT (.lf 38965999 45334674) (.lf 44138477 51369232)))) (.spC (.spC (.spT (.lf 38946963 45186768) (.lf 44116914 51218378)) (.spT (.lf 38889968 45044952) (.lf 44052353 51067734))) (.spC (.spT (.lf 38870969 44897398) (.lf 44030832 50917238)) (.spT (.lf 38833046 44752922) (.lf 43987875 50766889))))) (.spC (.spC (.spC (.spT (.lf 38795428 44609380) (.lf 43945263 50617521)) (.spT (.lf 38776494 44462182) (.lf 43923816 50467391))) (.spC (.spT (.lf 38738626 44317958) (.lf 43880922 50317303)) (.spT (.lf 38700814 44195319) (.lf 43838090 50188808)))) (.spC (.spC (.spT (.lf 38577464 44136540) (.lf 43795259 50038636)) (.spT (.lf 38558628 44011116) (.lf 43773874 49910329))) (.spC (.spT (.lf 38539791 43864349) (.lf 43752490 49760680)) (.spT (.lf 38520982 43739108) (.lf 43731137 49632562))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩) (by decide +kernel) c4_B12_sub_92_p0 c4_B12_sub_92_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩) (by decide +kernel) c4_B12_sub_92_p2 c4_B12_sub_92_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩) (by decide +kernel) c4_B12_sub_92_p4 c4_B12_sub_92_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩) (by decide +kernel) c4_B12_sub_92_p6 c4_B12_sub_92_p7)))

private theorem c4_B12_sub_93_p0 :
    evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 66638546 80556479) (.lf 77192162 93522350)) (.spT (.lf 66443506 79991952) (.lf 76966234 92919874))) (.spC (.spT (.lf 66248910 79353130) (.lf 76740819 92243189)) (.spT (.lf 65756307 78979149) (.lf 76516430 91532626)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_93_p1 :
    evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 65596138 78375684) (.lf 76330052 90898583)) (.spT (.lf 65436226 77773541) (.lf 76143972 90265911))) (.spC (.spT (.lf 65276874 77210789) (.lf 75958544 89672738)) (.spT (.lf 65149504 76642258) (.lf 75810332 89079890)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_93_p2 :
    evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 64992299 76121178) (.lf 75627402 88528799)) (.spT (.lf 64865484 75628908) (.lf 75479836 88012319))) (.spC (.spT (.lf 65033185 75358227) (.lf 75332558 87423207)) (.spT (.lf 64906291 74904050) (.lf 75185568 86945488)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_93_p3 :
    evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 64665136 74409513) (.lf 75076076 86433415)) (.spT (.lf 64424039 73950793) (.lf 74966155 85957091))) (.spC (.spT (.lf 64590537 73607685) (.lf 74819808 85444412)) (.spT (.lf 64381471 73180847) (.lf 74746742 85006015)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_93 :
    evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 66638546 80556479) (.lf 77192162 93522350)) (.spT (.lf 66443506 79991952) (.lf 76966234 92919874))) (.spC (.spT (.lf 66248910 79353130) (.lf 76740819 92243189)) (.spT (.lf 65756307 78979149) (.lf 76516430 91532626)))) (.spC (.spC (.spT (.lf 65596138 78375684) (.lf 76330052 90898583)) (.spT (.lf 65436226 77773541) (.lf 76143972 90265911))) (.spC (.spT (.lf 65276874 77210789) (.lf 75958544 89672738)) (.spT (.lf 65149504 76642258) (.lf 75810332 89079890))))) (.spC (.spC (.spC (.spT (.lf 64992299 76121178) (.lf 75627402 88528799)) (.spT (.lf 64865484 75628908) (.lf 75479836 88012319))) (.spC (.spT (.lf 65033185 75358227) (.lf 75332558 87423207)) (.spT (.lf 64906291 74904050) (.lf 75185568 86945488)))) (.spC (.spC (.spT (.lf 64665136 74409513) (.lf 75076076 86433415)) (.spT (.lf 64424039 73950793) (.lf 74966155 85957091))) (.spC (.spT (.lf 64590537 73607685) (.lf 74819808 85444412)) (.spT (.lf 64381471 73180847) (.lf 74746742 85006015)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) c4_B12_sub_93_p0 c4_B12_sub_93_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) c4_B12_sub_93_p2 c4_B12_sub_93_p3))

private theorem c4_B12_sub_94_p0 :
    evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 119299902 144601376) (.lf 140740899 170440526)) (.spT (.lf 118876880 142561134) (.lf 139919454 167976191))) (.spC (.spT (.lf 118024476 140636143) (.lf 139236248 165655156)) (.spT (.lf 117449868 138588738) (.lf 138558370 163485945)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_94_p1 :
    evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 117419869 137091801) (.lf 137887553 161329847)) (.spT (.lf 117076536 135281166) (.lf 137484373 159448341))) (.spC (.spT (.lf 116198396 134011758) (.lf 137081978 157572723)) (.spT (.lf 116278769 132366707) (.lf 136547545 155835817)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_94 :
    evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 119299902 144601376) (.lf 140740899 170440526)) (.spT (.lf 118876880 142561134) (.lf 139919454 167976191))) (.spC (.spT (.lf 118024476 140636143) (.lf 139236248 165655156)) (.spT (.lf 117449868 138588738) (.lf 138558370 163485945)))) (.spC (.spC (.spT (.lf 117419869 137091801) (.lf 137887553 161329847)) (.spT (.lf 117076536 135281166) (.lf 137484373 159448341))) (.spC (.spT (.lf 116198396 134011758) (.lf 137081978 157572723)) (.spT (.lf 116278769 132366707) (.lf 136547545 155835817))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) c4_B12_sub_94_p0 c4_B12_sub_94_p1)

private theorem c4_B12_sub_95_p0 :
    evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 224145176 271431385) (.lf 224145176 271431385)) (.lf 265653542 322279133)) (.spT (.spC (.lf 221964775 263650585) (.lf 221964775 263650585)) (.lf 304173951 362301596))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_95_p1 :
    evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 220243229 256875395) (.lf 220243229 256875395)) (.lf 301814795 352721985)) (.spT (.spC (.lf 218957763 251312976) (.lf 218316285 249602369)) (.lf 300053230 344572764))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_95 :
    evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 224145176 271431385) (.lf 224145176 271431385)) (.lf 265653542 322279133)) (.spT (.spC (.lf 221964775 263650585) (.lf 221964775 263650585)) (.lf 304173951 362301596))) (.spC (.spT (.spC (.lf 220243229 256875395) (.lf 220243229 256875395)) (.lf 301814795 352721985)) (.spT (.spC (.lf 218957763 251312976) (.lf 218316285 249602369)) (.lf 300053230 344572764)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) c4_B12_sub_95_p0 c4_B12_sub_95_p1)

private theorem c4_B12_sub_96_p0 :
    evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.lf 427804601 515409676) (.spT (.lf 386183474 460870072) (.lf 426133489 509143007))) (.lf 588977497 712398771)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_96_p1 :
    evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 382500161 448345403) (.lf 422980740 496261190)) (.spT (.lf 380267670 438335356) (.lf 420511981 484328854))) (.lf 580679654 677217611)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_96 :
    evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 427804601 515409676) (.spT (.lf 386183474 460870072) (.lf 426133489 509143007))) (.lf 588977497 712398771)) (.spT (.spC (.spT (.lf 382500161 448345403) (.lf 422980740 496261190)) (.spT (.lf 380267670 438335356) (.lf 420511981 484328854))) (.lf 580679654 677217611))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) c4_B12_sub_96_p0 c4_B12_sub_96_p1)

theorem c4_B12_sub_97 :
    evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 745553268 905292462) (.lf 822679469 1001700212)) (.spT (.lf 735458737 860432711) (.lf 811540675 950780013))) (.spC (.lf 1112700650 1338633984) (.lf 1106180919 1304948711))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_98 :
    evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1393820061 1685573876) (.lf 1657030717 2017578225)) (.spT (.lf 1908277251 2332724041) (.spC (.lf 2136955104 2628428161) (.lf 2136955104 2628428161)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_bot_s2_1 :
    (let xBot := (B.mul (SValPt (B.ofRat 3 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 3 8)) (B.ofRat 3 8)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 39927847 48252586) (.lf 45228003 54789446)) (.spT (.lf 39849939 48132880) (.lf 45139753 54568822))) (.spC (.spT (.lf 39791574 47944142) (.lf 45073641 54370658)) (.spT (.lf 39752753 47774515) (.lf 45029667 54194761)))) (.spC (.spC (.spT (.lf 39587560 47567574) (.lf 44941975 53975316)) (.spT (.lf 39548938 47398442) (.lf 44898130 53799933))) (.spC (.spT (.lf 39559215 47235304) (.lf 44810438 53624293)) (.spT (.lf 39433148 47110178) (.lf 44766678 53405492))))) (.spC (.spC (.spC (.spT (.lf 39394823 46942693) (.lf 44723170 53231889)) (.spT (.lf 39405135 46780436) (.lf 44635905 53057360))) (.spC (.spT (.lf 39279568 46612162) (.lf 44592326 52882958)) (.spT (.lf 39222058 46447240) (.lf 44527037 52708854)))) (.spC (.spC (.spT (.lf 39183904 46279692) (.lf 44483723 52535216)) (.spT (.lf 39145657 46112119) (.lf 44440303 52361536))) (.spC (.spT (.lf 39175004 46034388) (.lf 44375226 52187984)) (.spT (.lf 39136766 45953724) (.lf 44331912 52014727)))))) (.spC (.spC (.spC (.spC (.spT (.lf 39080325 45791808) (.lf 44267978 51844071)) (.spT (.lf 39061252 45643529) (.lf 44246374 51692838))) (.spC (.spT (.lf 39004070 45479716) (.lf 44181602 51520169)) (.spT (.lf 38965999 45334674) (.lf 44138477 51369232)))) (.spC (.spC (.spT (.lf 38946963 45186768) (.lf 44116914 51218378)) (.spT (.lf 38889968 45044952) (.lf 44052353 51067734))) (.spC (.spT (.lf 38870969 44897398) (.lf 44030832 50917238)) (.spT (.lf 38833046 44752922) (.lf 43987875 50766889))))) (.spC (.spC (.spC (.spT (.lf 38795428 44609380) (.lf 43945263 50617521)) (.spT (.lf 38776494 44462182) (.lf 43923816 50467391))) (.spC (.spT (.lf 38738626 44317958) (.lf 43880922 50317303)) (.spT (.lf 38700814 44195319) (.lf 43838090 50188808)))) (.spC (.spC (.spT (.lf 38577464 44136540) (.lf 43795259 50038636)) (.spT (.lf 38558628 44011116) (.lf 43773874 49910329))) (.spC (.spT (.lf 38539791 43864349) (.lf 43752490 49760680)) (.spT (.lf 38520982 43739108) (.lf 43731137 49632562))))))) = true) ∧
    (evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 66638546 80556479) (.lf 77192162 93522350)) (.spT (.lf 66443506 79991952) (.lf 76966234 92919874))) (.spC (.spT (.lf 66248910 79353130) (.lf 76740819 92243189)) (.spT (.lf 65756307 78979149) (.lf 76516430 91532626)))) (.spC (.spC (.spT (.lf 65596138 78375684) (.lf 76330052 90898583)) (.spT (.lf 65436226 77773541) (.lf 76143972 90265911))) (.spC (.spT (.lf 65276874 77210789) (.lf 75958544 89672738)) (.spT (.lf 65149504 76642258) (.lf 75810332 89079890))))) (.spC (.spC (.spC (.spT (.lf 64992299 76121178) (.lf 75627402 88528799)) (.spT (.lf 64865484 75628908) (.lf 75479836 88012319))) (.spC (.spT (.lf 65033185 75358227) (.lf 75332558 87423207)) (.spT (.lf 64906291 74904050) (.lf 75185568 86945488)))) (.spC (.spC (.spT (.lf 64665136 74409513) (.lf 75076076 86433415)) (.spT (.lf 64424039 73950793) (.lf 74966155 85957091))) (.spC (.spT (.lf 64590537 73607685) (.lf 74819808 85444412)) (.spT (.lf 64381471 73180847) (.lf 74746742 85006015)))))) = true) ∧
    (evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 119299902 144601376) (.lf 140740899 170440526)) (.spT (.lf 118876880 142561134) (.lf 139919454 167976191))) (.spC (.spT (.lf 118024476 140636143) (.lf 139236248 165655156)) (.spT (.lf 117449868 138588738) (.lf 138558370 163485945)))) (.spC (.spC (.spT (.lf 117419869 137091801) (.lf 137887553 161329847)) (.spT (.lf 117076536 135281166) (.lf 137484373 159448341))) (.spC (.spT (.lf 116198396 134011758) (.lf 137081978 157572723)) (.spT (.lf 116278769 132366707) (.lf 136547545 155835817))))) = true) ∧
    (evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 224145176 271431385) (.lf 224145176 271431385)) (.lf 265653542 322279133)) (.spT (.spC (.lf 221964775 263650585) (.lf 221964775 263650585)) (.lf 304173951 362301596))) (.spC (.spT (.spC (.lf 220243229 256875395) (.lf 220243229 256875395)) (.lf 301814795 352721985)) (.spT (.spC (.lf 218957763 251312976) (.lf 218316285 249602369)) (.lf 300053230 344572764)))) = true) ∧
    (evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 427804601 515409676) (.spT (.lf 386183474 460870072) (.lf 426133489 509143007))) (.lf 588977497 712398771)) (.spT (.spC (.spT (.lf 382500161 448345403) (.lf 422980740 496261190)) (.spT (.lf 380267670 438335356) (.lf 420511981 484328854))) (.lf 580679654 677217611))) = true) ∧
    (evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 745553268 905292462) (.lf 822679469 1001700212)) (.spT (.lf 735458737 860432711) (.lf 811540675 950780013))) (.spC (.lf 1112700650 1338633984) (.lf 1106180919 1304948711))) = true) ∧
    (evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1393820061 1685573876) (.lf 1657030717 2017578225)) (.spT (.lf 1908277251 2332724041) (.spC (.lf 2136955104 2628428161) (.lf 2136955104 2628428161)))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 3 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 3 8)) (B.ofRat 3 8)))) = true) :=
  ⟨c4_B12_sub_92, c4_B12_sub_93, c4_B12_sub_94, c4_B12_sub_95, c4_B12_sub_96, c4_B12_sub_97, c4_B12_sub_98, c4_B12_bot_s2_1⟩

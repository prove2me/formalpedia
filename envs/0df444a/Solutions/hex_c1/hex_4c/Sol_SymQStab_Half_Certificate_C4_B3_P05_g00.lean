-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B3_P05_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:26:11.896866+00:00
-- url     : https://prove2.me/submissions/5c9f8501-5eaf-4d6b-9b64-9bbab6a665b3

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
import Definitions.hex_4b.hex_86.Def_YuHalf_Cert_Data_C4_B3_Base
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

private theorem c4_B3_sub_108_p0 :
    evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18018082 18018082) (.lf 20065818 21383518)) (.spT (.lf 17993974 17993974) (.lf 20046260 21344404))) (.lf 31759519 33866822)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_108_p1 :
    evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩ ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17970067 17970067) (.lf 20016877 21310255)) (.spT (.lf 17946358 17946358) (.lf 19997367 21290745))) (.lf 31682057 33763111)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_108_p2 :
    evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩ ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17922847 17922847) (.lf 19968031 21256596)) (.spT (.lf 17899532 17899532) (.lf 19948569 21217672))) (.lf 31604745 33659603)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_108_p3 :
    evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17876412 17876412) (.lf 19929069 21196541)) (.spT (.lf 17853484 17853484) (.lf 19909645 21157693))) (.lf 31543078 33572011)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_108_p4 :
    evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17830748 17830748) (.lf 19880697 21133230)) (.spT (.lf 17808202 17808202) (.lf 19861320 21094476))) (.lf 31466516 33381778)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_108_p5 :
    evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩ ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17785845 17785845) (.lf 19841924 21073468)) (.spT (.lf 17763676 17763676) (.lf 19822585 21034790))) (.lf 31405148 33294807)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_108_p6 :
    evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩ ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17741692 17741692) (.lf 19793534 21013443)) (.spT (.lf 17719894 17719894) (.lf 19774242 20974859))) (.lf 31328557 33304749)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_108_p7 :
    evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17698278 17698278) (.lf 19754913 20950600)) (.spT (.lf 17676845 17676845) (.lf 19735658 20931345))) (.lf 31267429 33217923)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_108_p8 :
    evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17655593 17655593) (.lf 19716361 20888112)) (.spT (.lf 17634520 17634520) (.lf 19697144 20868896))) (.lf 31206410 33131496)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_108_p9 :
    evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩ ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17613626 17613626) (.lf 19677890 20828989)) (.spT (.lf 17592908 17592908) (.lf 19658711 20809810))) (.lf 31145520 33032598)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_108_p10 :
    evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩ ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17572366 17572366) (.lf 19639494 20797986)) (.spT (.lf 17551999 17551999) (.lf 19620352 20759702))) (.lf 31084748 32958641)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_108_p11 :
    evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17531806 17531806) (.lf 19601173 20735563)) (.spT (.lf 17511784 17511784) (.lf 19582069 20697354))) (.lf 31024095 32872490)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_108_p12 :
    evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17491934 17491934) (.lf 19562926 20673262)) (.spT (.lf 17472254 17472254) (.lf 19543859 20635127))) (.lf 30963559 32786506)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_108_p13 :
    evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩ ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17452742 17452742) (.lf 19524755 20611083)) (.spT (.lf 17433399 17433399) (.lf 19524755 20611083))) (.lf 30903142 32700691)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_108_p14 :
    evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩ ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17414221 17414221) (.lf 19486658 20555595)) (.spT (.lf 17395210 17395210) (.lf 19486658 20536602))) (.lf 30842843 32615092)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_108_p15 :
    evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17376362 17376362) (.lf 19458141 20508753)) (.spT (.lf 17357678 17357678) (.lf 19439175 20489788))) (.lf 30797707 32360951)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_108 :
    evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 18018082 18018082) (.lf 20065818 21383518)) (.spT (.lf 17993974 17993974) (.lf 20046260 21344404))) (.lf 31759519 33866822)) (.spT (.spC (.spT (.lf 17970067 17970067) (.lf 20016877 21310255)) (.spT (.lf 17946358 17946358) (.lf 19997367 21290745))) (.lf 31682057 33763111))) (.spC (.spT (.spC (.spT (.lf 17922847 17922847) (.lf 19968031 21256596)) (.spT (.lf 17899532 17899532) (.lf 19948569 21217672))) (.lf 31604745 33659603)) (.spT (.spC (.spT (.lf 17876412 17876412) (.lf 19929069 21196541)) (.spT (.lf 17853484 17853484) (.lf 19909645 21157693))) (.lf 31543078 33572011)))) (.spC (.spC (.spT (.spC (.spT (.lf 17830748 17830748) (.lf 19880697 21133230)) (.spT (.lf 17808202 17808202) (.lf 19861320 21094476))) (.lf 31466516 33381778)) (.spT (.spC (.spT (.lf 17785845 17785845) (.lf 19841924 21073468)) (.spT (.lf 17763676 17763676) (.lf 19822585 21034790))) (.lf 31405148 33294807))) (.spC (.spT (.spC (.spT (.lf 17741692 17741692) (.lf 19793534 21013443)) (.spT (.lf 17719894 17719894) (.lf 19774242 20974859))) (.lf 31328557 33304749)) (.spT (.spC (.spT (.lf 17698278 17698278) (.lf 19754913 20950600)) (.spT (.lf 17676845 17676845) (.lf 19735658 20931345))) (.lf 31267429 33217923))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17655593 17655593) (.lf 19716361 20888112)) (.spT (.lf 17634520 17634520) (.lf 19697144 20868896))) (.lf 31206410 33131496)) (.spT (.spC (.spT (.lf 17613626 17613626) (.lf 19677890 20828989)) (.spT (.lf 17592908 17592908) (.lf 19658711 20809810))) (.lf 31145520 33032598))) (.spC (.spT (.spC (.spT (.lf 17572366 17572366) (.lf 19639494 20797986)) (.spT (.lf 17551999 17551999) (.lf 19620352 20759702))) (.lf 31084748 32958641)) (.spT (.spC (.spT (.lf 17531806 17531806) (.lf 19601173 20735563)) (.spT (.lf 17511784 17511784) (.lf 19582069 20697354))) (.lf 31024095 32872490)))) (.spC (.spC (.spT (.spC (.spT (.lf 17491934 17491934) (.lf 19562926 20673262)) (.spT (.lf 17472254 17472254) (.lf 19543859 20635127))) (.lf 30963559 32786506)) (.spT (.spC (.spT (.lf 17452742 17452742) (.lf 19524755 20611083)) (.spT (.lf 17433399 17433399) (.lf 19524755 20611083))) (.lf 30903142 32700691))) (.spC (.spT (.spC (.spT (.lf 17414221 17414221) (.lf 19486658 20555595)) (.spT (.lf 17395210 17395210) (.lf 19486658 20536602))) (.lf 30842843 32615092)) (.spT (.spC (.spT (.lf 17376362 17376362) (.lf 19458141 20508753)) (.spT (.lf 17357678 17357678) (.lf 19439175 20489788))) (.lf 30797707 32360951)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩) (by decide +kernel) c4_B3_sub_108_p0 c4_B3_sub_108_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩) (by decide +kernel) c4_B3_sub_108_p2 c4_B3_sub_108_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩) (by decide +kernel) c4_B3_sub_108_p4 c4_B3_sub_108_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩) (by decide +kernel) c4_B3_sub_108_p6 c4_B3_sub_108_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩) (by decide +kernel) c4_B3_sub_108_p8 c4_B3_sub_108_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩) (by decide +kernel) c4_B3_sub_108_p10 c4_B3_sub_108_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩) (by decide +kernel) c4_B3_sub_108_p12 c4_B3_sub_108_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩) (by decide +kernel) c4_B3_sub_108_p14 c4_B3_sub_108_p15))))

private theorem c4_B3_sub_109_p0 :
    evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17339156 17339156) (.lf 19421505 20455150)) (.spT (.lf 17320796 17320796) (.lf 19402576 20436221))) (.lf 30739722 32278532)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_109_p1 :
    evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩ ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17302596 17302596) (.lf 19383591 20405609)) (.spT (.lf 17284554 17284554) (.lf 19383591 20386717))) (.lf 30679713 32205909)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_109_p2 :
    evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩ ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17266672 17266672) (.lf 19355303 20372222)) (.spT (.lf 17248946 17248946) (.lf 19336438 20334492))) (.lf 30634939 32136436)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_109_p3 :
    evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17231376 17231376) (.lf 19317536 20310653)) (.spT (.lf 17213962 17213962) (.lf 19298708 20291825))) (.lf 30575164 32051913)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_109_p4 :
    evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17196702 17196702) (.lf 19279733 20254552)) (.spT (.lf 17179596 17179596) (.lf 19279733 20254552))) (.lf 30515330 31991626)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_109_p5 :
    evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩ ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17162642 17162642) (.lf 19251519 20209143)) (.spT (.lf 17145839 17145839) (.lf 19232755 20190380))) (.lf 30470673 31910277)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_109_p6 :
    evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩ ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17129187 17129187) (.lf 19223304 20169191)) (.spT (.lf 17112685 17112685) (.lf 19204568 20150455))) (.lf 30426017 31950075)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_109_p7 :
    evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17096332 17096332) (.lf 19195173 20126634)) (.spT (.lf 17080127 17080127) (.lf 19176464 20098571))) (.lf 30381491 31880923)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_109_p8 :
    evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17064068 17064068) (.lf 19166859 20090395)) (.spT (.lf 17048156 17048156) (.lf 19148178 20053033))) (.lf 30336677 31702711)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_109_p9 :
    evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩ ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17032390 17032390) (.lf 19138810 20047443)) (.spT (.lf 17016768 17016768) (.lf 19120156 20010135))) (.lf 30292282 31742440)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_109_p10 :
    evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩ ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17001289 17001289) (.lf 19110807 19989140)) (.spT (.lf 16985954 16985954) (.lf 19092180 19970514))) (.lf 30151628 31589321)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_109_p11 :
    evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16970761 16970761) (.lf 19082826 19949520)) (.spT (.lf 16955709 16955709) (.lf 19064227 19930921))) (.lf 30203672 31532717)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_109_p12 :
    evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16940798 16940798) (.lf 19054968 19907799)) (.spT (.lf 16926026 16926026) (.lf 19036396 19889226))) (.lf 30159579 31452324)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_109_p13 :
    evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩ ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16911394 16911394) (.lf 19027083 19868281)) (.spT (.lf 16896900 16896900) (.lf 19008538 19849736))) (.lf 30115443 31395913)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_109_p14 :
    evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩ ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16882543 16882543) (.lf 18999220 19828804)) (.spT (.lf 16868323 16868323) (.lf 18980702 19810286))) (.lf 30071343 31339555)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_109_p15 :
    evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16854239 16854239) (.lf 18971403 19789383)) (.spT (.lf 16840291 16840291) (.lf 18971403 19770893))) (.lf 30027315 31283281)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_109 :
    evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17339156 17339156) (.lf 19421505 20455150)) (.spT (.lf 17320796 17320796) (.lf 19402576 20436221))) (.lf 30739722 32278532)) (.spT (.spC (.spT (.lf 17302596 17302596) (.lf 19383591 20405609)) (.spT (.lf 17284554 17284554) (.lf 19383591 20386717))) (.lf 30679713 32205909))) (.spC (.spT (.spC (.spT (.lf 17266672 17266672) (.lf 19355303 20372222)) (.spT (.lf 17248946 17248946) (.lf 19336438 20334492))) (.lf 30634939 32136436)) (.spT (.spC (.spT (.lf 17231376 17231376) (.lf 19317536 20310653)) (.spT (.lf 17213962 17213962) (.lf 19298708 20291825))) (.lf 30575164 32051913)))) (.spC (.spC (.spT (.spC (.spT (.lf 17196702 17196702) (.lf 19279733 20254552)) (.spT (.lf 17179596 17179596) (.lf 19279733 20254552))) (.lf 30515330 31991626)) (.spT (.spC (.spT (.lf 17162642 17162642) (.lf 19251519 20209143)) (.spT (.lf 17145839 17145839) (.lf 19232755 20190380))) (.lf 30470673 31910277))) (.spC (.spT (.spC (.spT (.lf 17129187 17129187) (.lf 19223304 20169191)) (.spT (.lf 17112685 17112685) (.lf 19204568 20150455))) (.lf 30426017 31950075)) (.spT (.spC (.spT (.lf 17096332 17096332) (.lf 19195173 20126634)) (.spT (.lf 17080127 17080127) (.lf 19176464 20098571))) (.lf 30381491 31880923))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17064068 17064068) (.lf 19166859 20090395)) (.spT (.lf 17048156 17048156) (.lf 19148178 20053033))) (.lf 30336677 31702711)) (.spT (.spC (.spT (.lf 17032390 17032390) (.lf 19138810 20047443)) (.spT (.lf 17016768 17016768) (.lf 19120156 20010135))) (.lf 30292282 31742440))) (.spC (.spT (.spC (.spT (.lf 17001289 17001289) (.lf 19110807 19989140)) (.spT (.lf 16985954 16985954) (.lf 19092180 19970514))) (.lf 30151628 31589321)) (.spT (.spC (.spT (.lf 16970761 16970761) (.lf 19082826 19949520)) (.spT (.lf 16955709 16955709) (.lf 19064227 19930921))) (.lf 30203672 31532717)))) (.spC (.spC (.spT (.spC (.spT (.lf 16940798 16940798) (.lf 19054968 19907799)) (.spT (.lf 16926026 16926026) (.lf 19036396 19889226))) (.lf 30159579 31452324)) (.spT (.spC (.spT (.lf 16911394 16911394) (.lf 19027083 19868281)) (.spT (.lf 16896900 16896900) (.lf 19008538 19849736))) (.lf 30115443 31395913))) (.spC (.spT (.spC (.spT (.lf 16882543 16882543) (.lf 18999220 19828804)) (.spT (.lf 16868323 16868323) (.lf 18980702 19810286))) (.lf 30071343 31339555)) (.spT (.spC (.spT (.lf 16854239 16854239) (.lf 18971403 19789383)) (.spT (.lf 16840291 16840291) (.lf 18971403 19770893))) (.lf 30027315 31283281)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩) (by decide +kernel) c4_B3_sub_109_p0 c4_B3_sub_109_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩) (by decide +kernel) c4_B3_sub_109_p2 c4_B3_sub_109_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩) (by decide +kernel) c4_B3_sub_109_p4 c4_B3_sub_109_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩) (by decide +kernel) c4_B3_sub_109_p6 c4_B3_sub_109_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩) (by decide +kernel) c4_B3_sub_109_p8 c4_B3_sub_109_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩) (by decide +kernel) c4_B3_sub_109_p10 c4_B3_sub_109_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩) (by decide +kernel) c4_B3_sub_109_p12 c4_B3_sub_109_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩) (by decide +kernel) c4_B3_sub_109_p14 c4_B3_sub_109_p15))))

private theorem c4_B3_sub_110_p0 :
    evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 45615637 45615637) (.lf 49173669 52484100)) (.spT (.lf 45494505 45494505) (.lf 49077767 52316272))) (.spC (.spT (.lf 45375381 45375381) (.lf 48957890 52148537)) (.spT (.lf 45258235 45258235) (.lf 48862362 52005246)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_110_p1 :
    evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 45143037 45143037) (.lf 48743740 51839138)) (.spT (.lf 45029760 45029760) (.lf 48648630 51696473))) (.spC (.spT (.lf 44918375 44918375) (.lf 48530056 51577922)) (.spT (.lf 44808856 44808856) (.lf 48435363 51412209)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_110_p2 :
    evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 44701175 44701175) (.lf 48340842 51294561)) (.spT (.lf 44595308 44595308) (.lf 48246518 51153075))) (.spC (.spT (.lf 44491228 44491228) (.lf 48152378 51011774)) (.spT (.lf 44388913 44388913) (.lf 48058422 50870840)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_110_p3 :
    evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 44288336 44288336) (.lf 47964648 50730179)) (.spT (.lf 44189476 44189476) (.lf 47871059 50589795))) (.spC (.spT (.lf 44092310 44092310) (.lf 47777652 50449775)) (.spT (.lf 43996815 43996815) (.lf 47707733 50356551)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_110_p4 :
    evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 43902970 43902970) (.lf 47617909 50221005)) (.spT (.lf 43810754 43810754) (.lf 47548191 50081567))) (.spC (.spT (.lf 43720146 43720146) (.lf 47455594 49989061)) (.spT (.lf 43631126 43631126) (.lf 47362998 49850167)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_110_p5 :
    evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 43543674 43543674) (.lf 47293370 49734286)) (.spT (.lf 43457772 43457772) (.lf 47201135 49618992))) (.spC (.spT (.lf 43373401 43373401) (.lf 47131959 49526712)) (.spT (.lf 43290543 43290543) (.lf 47062985 49388765)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_110_p6 :
    evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 43209180 43209180) (.lf 46994005 49296475)) (.spT (.lf 43129294 43129294) (.lf 46925233 49181856))) (.spC (.spT (.lf 43050869 43050869) (.lf 46856462 49067326)) (.spT (.lf 42973889 42973889) (.lf 46787891 48975899)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_110_p7 :
    evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42898338 42898338) (.lf 46719454 48884426)) (.spT (.lf 42824199 42824199) (.lf 46651084 48770476))) (.spC (.spT (.lf 42751458 42751458) (.lf 46582803 48656615)) (.spT (.lf 42680099 42680099) (.lf 46537312 48565633)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_110 :
    evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 45615637 45615637) (.lf 49173669 52484100)) (.spT (.lf 45494505 45494505) (.lf 49077767 52316272))) (.spC (.spT (.lf 45375381 45375381) (.lf 48957890 52148537)) (.spT (.lf 45258235 45258235) (.lf 48862362 52005246)))) (.spC (.spC (.spT (.lf 45143037 45143037) (.lf 48743740 51839138)) (.spT (.lf 45029760 45029760) (.lf 48648630 51696473))) (.spC (.spT (.lf 44918375 44918375) (.lf 48530056 51577922)) (.spT (.lf 44808856 44808856) (.lf 48435363 51412209))))) (.spC (.spC (.spC (.spT (.lf 44701175 44701175) (.lf 48340842 51294561)) (.spT (.lf 44595308 44595308) (.lf 48246518 51153075))) (.spC (.spT (.lf 44491228 44491228) (.lf 48152378 51011774)) (.spT (.lf 44388913 44388913) (.lf 48058422 50870840)))) (.spC (.spC (.spT (.lf 44288336 44288336) (.lf 47964648 50730179)) (.spT (.lf 44189476 44189476) (.lf 47871059 50589795))) (.spC (.spT (.lf 44092310 44092310) (.lf 47777652 50449775)) (.spT (.lf 43996815 43996815) (.lf 47707733 50356551)))))) (.spC (.spC (.spC (.spC (.spT (.lf 43902970 43902970) (.lf 47617909 50221005)) (.spT (.lf 43810754 43810754) (.lf 47548191 50081567))) (.spC (.spT (.lf 43720146 43720146) (.lf 47455594 49989061)) (.spT (.lf 43631126 43631126) (.lf 47362998 49850167)))) (.spC (.spC (.spT (.lf 43543674 43543674) (.lf 47293370 49734286)) (.spT (.lf 43457772 43457772) (.lf 47201135 49618992))) (.spC (.spT (.lf 43373401 43373401) (.lf 47131959 49526712)) (.spT (.lf 43290543 43290543) (.lf 47062985 49388765))))) (.spC (.spC (.spC (.spT (.lf 43209180 43209180) (.lf 46994005 49296475)) (.spT (.lf 43129294 43129294) (.lf 46925233 49181856))) (.spC (.spT (.lf 43050869 43050869) (.lf 46856462 49067326)) (.spT (.lf 42973889 42973889) (.lf 46787891 48975899)))) (.spC (.spC (.spT (.lf 42898338 42898338) (.lf 46719454 48884426)) (.spT (.lf 42824199 42824199) (.lf 46651084 48770476))) (.spC (.spT (.lf 42751458 42751458) (.lf 46582803 48656615)) (.spT (.lf 42680099 42680099) (.lf 46537312 48565633))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩) (by decide +kernel) c4_B3_sub_110_p0 c4_B3_sub_110_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩) (by decide +kernel) c4_B3_sub_110_p2 c4_B3_sub_110_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩) (by decide +kernel) c4_B3_sub_110_p4 c4_B3_sub_110_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩) (by decide +kernel) c4_B3_sub_110_p6 c4_B3_sub_110_p7)))

private theorem c4_B3_sub_111_p0 :
    evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 76191288 76191288) (.lf 83901638 89689060)) (.spT (.lf 75792801 75792801) (.lf 83574854 89158037))) (.spC (.spT (.lf 75407449 75407449) (.lf 83167647 88629239)) (.spT (.lf 75034852 75034852) (.lf 82843406 88102349)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_111_p1 :
    evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 74674645 74674645) (.lf 82520408 87658696)) (.spT (.lf 74326486 74326486) (.lf 82198691 87135906))) (.spC (.spT (.lf 73990044 73990044) (.lf 81878226 86735638)) (.spT (.lf 73665010 73665010) (.lf 81638816 86256818)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_111_p2 :
    evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 73351086 73351086) (.lf 81325995 85866140)) (.spT (.lf 73047990 73047990) (.lf 81009243 85391013))) (.spC (.spT (.lf 72755454 72755454) (.lf 80732317 84995691)) (.spT (.lf 72473222 72473222) (.lf 80456780 84602066)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_111_p3 :
    evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 72201051 72201051) (.lf 80220441 84208270)) (.spT (.lf 71938711 71938711) (.lf 80024781 83895214))) (.spC (.spT (.lf 71685982 71685982) (.lf 79752228 83505722)) (.spT (.lf 71442653 71442653) (.lf 79596614 83194494)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_111 :
    evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 76191288 76191288) (.lf 83901638 89689060)) (.spT (.lf 75792801 75792801) (.lf 83574854 89158037))) (.spC (.spT (.lf 75407449 75407449) (.lf 83167647 88629239)) (.spT (.lf 75034852 75034852) (.lf 82843406 88102349)))) (.spC (.spC (.spT (.lf 74674645 74674645) (.lf 82520408 87658696)) (.spT (.lf 74326486 74326486) (.lf 82198691 87135906))) (.spC (.spT (.lf 73990044 73990044) (.lf 81878226 86735638)) (.spT (.lf 73665010 73665010) (.lf 81638816 86256818))))) (.spC (.spC (.spC (.spT (.lf 73351086 73351086) (.lf 81325995 85866140)) (.spT (.lf 73047990 73047990) (.lf 81009243 85391013))) (.spC (.spT (.lf 72755454 72755454) (.lf 80732317 84995691)) (.spT (.lf 72473222 72473222) (.lf 80456780 84602066)))) (.spC (.spC (.spT (.lf 72201051 72201051) (.lf 80220441 84208270)) (.spT (.lf 71938711 71938711) (.lf 80024781 83895214))) (.spC (.spT (.lf 71685982 71685982) (.lf 79752228 83505722)) (.spT (.lf 71442653 71442653) (.lf 79596614 83194494)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) c4_B3_sub_111_p0 c4_B3_sub_111_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) c4_B3_sub_111_p2 c4_B3_sub_111_p3))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 18018082 18018082) (.lf 20065818 21383518)) (.spT (.lf 17993974 17993974) (.lf 20046260 21344404))) (.lf 31759519 33866822)) (.spT (.spC (.spT (.lf 17970067 17970067) (.lf 20016877 21310255)) (.spT (.lf 17946358 17946358) (.lf 19997367 21290745))) (.lf 31682057 33763111))) (.spC (.spT (.spC (.spT (.lf 17922847 17922847) (.lf 19968031 21256596)) (.spT (.lf 17899532 17899532) (.lf 19948569 21217672))) (.lf 31604745 33659603)) (.spT (.spC (.spT (.lf 17876412 17876412) (.lf 19929069 21196541)) (.spT (.lf 17853484 17853484) (.lf 19909645 21157693))) (.lf 31543078 33572011)))) (.spC (.spC (.spT (.spC (.spT (.lf 17830748 17830748) (.lf 19880697 21133230)) (.spT (.lf 17808202 17808202) (.lf 19861320 21094476))) (.lf 31466516 33381778)) (.spT (.spC (.spT (.lf 17785845 17785845) (.lf 19841924 21073468)) (.spT (.lf 17763676 17763676) (.lf 19822585 21034790))) (.lf 31405148 33294807))) (.spC (.spT (.spC (.spT (.lf 17741692 17741692) (.lf 19793534 21013443)) (.spT (.lf 17719894 17719894) (.lf 19774242 20974859))) (.lf 31328557 33304749)) (.spT (.spC (.spT (.lf 17698278 17698278) (.lf 19754913 20950600)) (.spT (.lf 17676845 17676845) (.lf 19735658 20931345))) (.lf 31267429 33217923))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17655593 17655593) (.lf 19716361 20888112)) (.spT (.lf 17634520 17634520) (.lf 19697144 20868896))) (.lf 31206410 33131496)) (.spT (.spC (.spT (.lf 17613626 17613626) (.lf 19677890 20828989)) (.spT (.lf 17592908 17592908) (.lf 19658711 20809810))) (.lf 31145520 33032598))) (.spC (.spT (.spC (.spT (.lf 17572366 17572366) (.lf 19639494 20797986)) (.spT (.lf 17551999 17551999) (.lf 19620352 20759702))) (.lf 31084748 32958641)) (.spT (.spC (.spT (.lf 17531806 17531806) (.lf 19601173 20735563)) (.spT (.lf 17511784 17511784) (.lf 19582069 20697354))) (.lf 31024095 32872490)))) (.spC (.spC (.spT (.spC (.spT (.lf 17491934 17491934) (.lf 19562926 20673262)) (.spT (.lf 17472254 17472254) (.lf 19543859 20635127))) (.lf 30963559 32786506)) (.spT (.spC (.spT (.lf 17452742 17452742) (.lf 19524755 20611083)) (.spT (.lf 17433399 17433399) (.lf 19524755 20611083))) (.lf 30903142 32700691))) (.spC (.spT (.spC (.spT (.lf 17414221 17414221) (.lf 19486658 20555595)) (.spT (.lf 17395210 17395210) (.lf 19486658 20536602))) (.lf 30842843 32615092)) (.spT (.spC (.spT (.lf 17376362 17376362) (.lf 19458141 20508753)) (.spT (.lf 17357678 17357678) (.lf 19439175 20489788))) (.lf 30797707 32360951)))))) = true) ∧
    (evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17339156 17339156) (.lf 19421505 20455150)) (.spT (.lf 17320796 17320796) (.lf 19402576 20436221))) (.lf 30739722 32278532)) (.spT (.spC (.spT (.lf 17302596 17302596) (.lf 19383591 20405609)) (.spT (.lf 17284554 17284554) (.lf 19383591 20386717))) (.lf 30679713 32205909))) (.spC (.spT (.spC (.spT (.lf 17266672 17266672) (.lf 19355303 20372222)) (.spT (.lf 17248946 17248946) (.lf 19336438 20334492))) (.lf 30634939 32136436)) (.spT (.spC (.spT (.lf 17231376 17231376) (.lf 19317536 20310653)) (.spT (.lf 17213962 17213962) (.lf 19298708 20291825))) (.lf 30575164 32051913)))) (.spC (.spC (.spT (.spC (.spT (.lf 17196702 17196702) (.lf 19279733 20254552)) (.spT (.lf 17179596 17179596) (.lf 19279733 20254552))) (.lf 30515330 31991626)) (.spT (.spC (.spT (.lf 17162642 17162642) (.lf 19251519 20209143)) (.spT (.lf 17145839 17145839) (.lf 19232755 20190380))) (.lf 30470673 31910277))) (.spC (.spT (.spC (.spT (.lf 17129187 17129187) (.lf 19223304 20169191)) (.spT (.lf 17112685 17112685) (.lf 19204568 20150455))) (.lf 30426017 31950075)) (.spT (.spC (.spT (.lf 17096332 17096332) (.lf 19195173 20126634)) (.spT (.lf 17080127 17080127) (.lf 19176464 20098571))) (.lf 30381491 31880923))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17064068 17064068) (.lf 19166859 20090395)) (.spT (.lf 17048156 17048156) (.lf 19148178 20053033))) (.lf 30336677 31702711)) (.spT (.spC (.spT (.lf 17032390 17032390) (.lf 19138810 20047443)) (.spT (.lf 17016768 17016768) (.lf 19120156 20010135))) (.lf 30292282 31742440))) (.spC (.spT (.spC (.spT (.lf 17001289 17001289) (.lf 19110807 19989140)) (.spT (.lf 16985954 16985954) (.lf 19092180 19970514))) (.lf 30151628 31589321)) (.spT (.spC (.spT (.lf 16970761 16970761) (.lf 19082826 19949520)) (.spT (.lf 16955709 16955709) (.lf 19064227 19930921))) (.lf 30203672 31532717)))) (.spC (.spC (.spT (.spC (.spT (.lf 16940798 16940798) (.lf 19054968 19907799)) (.spT (.lf 16926026 16926026) (.lf 19036396 19889226))) (.lf 30159579 31452324)) (.spT (.spC (.spT (.lf 16911394 16911394) (.lf 19027083 19868281)) (.spT (.lf 16896900 16896900) (.lf 19008538 19849736))) (.lf 30115443 31395913))) (.spC (.spT (.spC (.spT (.lf 16882543 16882543) (.lf 18999220 19828804)) (.spT (.lf 16868323 16868323) (.lf 18980702 19810286))) (.lf 30071343 31339555)) (.spT (.spC (.spT (.lf 16854239 16854239) (.lf 18971403 19789383)) (.spT (.lf 16840291 16840291) (.lf 18971403 19770893))) (.lf 30027315 31283281)))))) = true) ∧
    (evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 45615637 45615637) (.lf 49173669 52484100)) (.spT (.lf 45494505 45494505) (.lf 49077767 52316272))) (.spC (.spT (.lf 45375381 45375381) (.lf 48957890 52148537)) (.spT (.lf 45258235 45258235) (.lf 48862362 52005246)))) (.spC (.spC (.spT (.lf 45143037 45143037) (.lf 48743740 51839138)) (.spT (.lf 45029760 45029760) (.lf 48648630 51696473))) (.spC (.spT (.lf 44918375 44918375) (.lf 48530056 51577922)) (.spT (.lf 44808856 44808856) (.lf 48435363 51412209))))) (.spC (.spC (.spC (.spT (.lf 44701175 44701175) (.lf 48340842 51294561)) (.spT (.lf 44595308 44595308) (.lf 48246518 51153075))) (.spC (.spT (.lf 44491228 44491228) (.lf 48152378 51011774)) (.spT (.lf 44388913 44388913) (.lf 48058422 50870840)))) (.spC (.spC (.spT (.lf 44288336 44288336) (.lf 47964648 50730179)) (.spT (.lf 44189476 44189476) (.lf 47871059 50589795))) (.spC (.spT (.lf 44092310 44092310) (.lf 47777652 50449775)) (.spT (.lf 43996815 43996815) (.lf 47707733 50356551)))))) (.spC (.spC (.spC (.spC (.spT (.lf 43902970 43902970) (.lf 47617909 50221005)) (.spT (.lf 43810754 43810754) (.lf 47548191 50081567))) (.spC (.spT (.lf 43720146 43720146) (.lf 47455594 49989061)) (.spT (.lf 43631126 43631126) (.lf 47362998 49850167)))) (.spC (.spC (.spT (.lf 43543674 43543674) (.lf 47293370 49734286)) (.spT (.lf 43457772 43457772) (.lf 47201135 49618992))) (.spC (.spT (.lf 43373401 43373401) (.lf 47131959 49526712)) (.spT (.lf 43290543 43290543) (.lf 47062985 49388765))))) (.spC (.spC (.spC (.spT (.lf 43209180 43209180) (.lf 46994005 49296475)) (.spT (.lf 43129294 43129294) (.lf 46925233 49181856))) (.spC (.spT (.lf 43050869 43050869) (.lf 46856462 49067326)) (.spT (.lf 42973889 42973889) (.lf 46787891 48975899)))) (.spC (.spC (.spT (.lf 42898338 42898338) (.lf 46719454 48884426)) (.spT (.lf 42824199 42824199) (.lf 46651084 48770476))) (.spC (.spT (.lf 42751458 42751458) (.lf 46582803 48656615)) (.spT (.lf 42680099 42680099) (.lf 46537312 48565633))))))) = true) ∧
    (evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 76191288 76191288) (.lf 83901638 89689060)) (.spT (.lf 75792801 75792801) (.lf 83574854 89158037))) (.spC (.spT (.lf 75407449 75407449) (.lf 83167647 88629239)) (.spT (.lf 75034852 75034852) (.lf 82843406 88102349)))) (.spC (.spC (.spT (.lf 74674645 74674645) (.lf 82520408 87658696)) (.spT (.lf 74326486 74326486) (.lf 82198691 87135906))) (.spC (.spT (.lf 73990044 73990044) (.lf 81878226 86735638)) (.spT (.lf 73665010 73665010) (.lf 81638816 86256818))))) (.spC (.spC (.spC (.spT (.lf 73351086 73351086) (.lf 81325995 85866140)) (.spT (.lf 73047990 73047990) (.lf 81009243 85391013))) (.spC (.spT (.lf 72755454 72755454) (.lf 80732317 84995691)) (.spT (.lf 72473222 72473222) (.lf 80456780 84602066)))) (.spC (.spC (.spT (.lf 72201051 72201051) (.lf 80220441 84208270)) (.spT (.lf 71938711 71938711) (.lf 80024781 83895214))) (.spC (.spT (.lf 71685982 71685982) (.lf 79752228 83505722)) (.spT (.lf 71442653 71442653) (.lf 79596614 83194494)))))) = true) :=
  ⟨c4_B3_sub_108, c4_B3_sub_109, c4_B3_sub_110, c4_B3_sub_111⟩

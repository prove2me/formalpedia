-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0c_P06_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:32:59.451905+00:00
-- url     : https://prove2.me/submissions/72c5f0f3-9cad-403b-a1f9-e7beeb9d1f65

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
import Definitions.hex_a5.hex_b7.Def_YuHalf_Cert_Data_C4_B0c_Base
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

private theorem c4_B0c_sub_105_p0 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spC (.spT (.lf 64047692 64047692) (.lf 68466761 70731946)) (.spT (.lf 63853438 63853438) (.lf 68299769 70498157))) (.spT (.lf 63568293 63568293) (.lf 67999965 70198352))) (.lf 89889546 93102413)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_105_p1 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 63199352 63199352) (.lf 67603072 69806081)) (.spT (.lf 62842757 62842757) (.lf 67273622 69377796))) (.lf 90495296 90495296)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_105_p2 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 62497977 62497977) (.lf 66924354 68989453)) (.spT (.lf 62164512 62164512) (.lf 66533364 68663628))) (.lf 89593573 89593573)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_105_p3 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 61841892 61841892) (.lf 66209628 68279575)) (.spT (.lf 61529668 61529668) (.lf 65919517 67957230))) (.lf 88751611 88751611)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_105_p4 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 61227421 61227421) (.lf 65602165 67640050)) (.spT (.lf 60934751 60934751) (.lf 65282778 67320662))) (.lf 87964585 87964585)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_105_p5 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 60651280 60651280) (.lf 64964509 67001012)) (.spT (.lf 60376650 60376650) (.lf 64647918 66652761))) (.lf 87228180 87228180)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_105_p6 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 60110523 60110523) (.lf 64375323 66430487)) (.spT (.lf 59852575 59852575) (.lf 64124592 66148414))) (.lf 86538526 86538526)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_105_p7 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59602501 59602501) (.lf 63874592 65932512)) (.spT (.lf 59360010 59360010) (.lf 63625810 65652634))) (.lf 85892138 85892138)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_105_p8 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59124826 59124826) (.lf 63369976 65400153)) (.spT (.lf 58896686 58896686) (.lf 63123040 65153217))) (.lf 85285876 85285876)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_105_p9 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 58675340 58675340) (.lf 62876945 64879054)) (.spT (.lf 58460548 58460548) (.lf 62662348 64695113))) (.lf 84716898 84716898)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_105_p10 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 58252085 58252085) (.lf 62418128 64423260)) (.spT (.lf 58049732 58049732) (.lf 62235441 64271021))) (.lf 84182626 84182626)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_105_p11 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57853283 57853283) (.lf 61992895 64000788)) (.spT (.lf 57662541 57662541) (.lf 61811453 63819345))) (.lf 83680718 83680718)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_105_p12 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57477316 57477316) (.lf 61601810 63617325)) (.spT (.lf 57297429 57297429) (.lf 61421336 63466929))) (.lf 83209041 83209041)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_105_p13 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57122706 57122706) (.lf 61241814 63255042)) (.spT (.lf 56952984 56952984) (.lf 61032594 63045822))) (.lf 82765648 82765648)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_105_p14 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56788104 56788104) (.lf 60894517 62925313)) (.spT (.lf 56627915 56627915) (.lf 60716550 62747345))) (.lf 82348757 82348757)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_105_p15 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56472271 56472271) (.lf 60538727 62571545)) (.spT (.lf 56321034 56321034) (.lf 60391144 62423962))) (.lf 81956736 81956736)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_105 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 64047692 64047692) (.lf 68466761 70731946)) (.spT (.lf 63853438 63853438) (.lf 68299769 70498157))) (.spT (.lf 63568293 63568293) (.lf 67999965 70198352))) (.lf 89889546 93102413)) (.spT (.spC (.spT (.lf 63199352 63199352) (.lf 67603072 69806081)) (.spT (.lf 62842757 62842757) (.lf 67273622 69377796))) (.lf 90495296 90495296))) (.spC (.spT (.spC (.spT (.lf 62497977 62497977) (.lf 66924354 68989453)) (.spT (.lf 62164512 62164512) (.lf 66533364 68663628))) (.lf 89593573 89593573)) (.spT (.spC (.spT (.lf 61841892 61841892) (.lf 66209628 68279575)) (.spT (.lf 61529668 61529668) (.lf 65919517 67957230))) (.lf 88751611 88751611)))) (.spC (.spC (.spT (.spC (.spT (.lf 61227421 61227421) (.lf 65602165 67640050)) (.spT (.lf 60934751 60934751) (.lf 65282778 67320662))) (.lf 87964585 87964585)) (.spT (.spC (.spT (.lf 60651280 60651280) (.lf 64964509 67001012)) (.spT (.lf 60376650 60376650) (.lf 64647918 66652761))) (.lf 87228180 87228180))) (.spC (.spT (.spC (.spT (.lf 60110523 60110523) (.lf 64375323 66430487)) (.spT (.lf 59852575 59852575) (.lf 64124592 66148414))) (.lf 86538526 86538526)) (.spT (.spC (.spT (.lf 59602501 59602501) (.lf 63874592 65932512)) (.spT (.lf 59360010 59360010) (.lf 63625810 65652634))) (.lf 85892138 85892138))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 59124826 59124826) (.lf 63369976 65400153)) (.spT (.lf 58896686 58896686) (.lf 63123040 65153217))) (.lf 85285876 85285876)) (.spT (.spC (.spT (.lf 58675340 58675340) (.lf 62876945 64879054)) (.spT (.lf 58460548 58460548) (.lf 62662348 64695113))) (.lf 84716898 84716898))) (.spC (.spT (.spC (.spT (.lf 58252085 58252085) (.lf 62418128 64423260)) (.spT (.lf 58049732 58049732) (.lf 62235441 64271021))) (.lf 84182626 84182626)) (.spT (.spC (.spT (.lf 57853283 57853283) (.lf 61992895 64000788)) (.spT (.lf 57662541 57662541) (.lf 61811453 63819345))) (.lf 83680718 83680718)))) (.spC (.spC (.spT (.spC (.spT (.lf 57477316 57477316) (.lf 61601810 63617325)) (.spT (.lf 57297429 57297429) (.lf 61421336 63466929))) (.lf 83209041 83209041)) (.spT (.spC (.spT (.lf 57122706 57122706) (.lf 61241814 63255042)) (.spT (.lf 56952984 56952984) (.lf 61032594 63045822))) (.lf 82765648 82765648))) (.spC (.spT (.spC (.spT (.lf 56788104 56788104) (.lf 60894517 62925313)) (.spT (.lf 56627915 56627915) (.lf 60716550 62747345))) (.lf 82348757 82348757)) (.spT (.spC (.spT (.lf 56472271 56472271) (.lf 60538727 62571545)) (.spT (.lf 56321034 56321034) (.lf 60391144 62423962))) (.lf 81956736 81956736)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩) (by decide +kernel) c4_B0c_sub_105_p0 c4_B0c_sub_105_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩) (by decide +kernel) c4_B0c_sub_105_p2 c4_B0c_sub_105_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩) (by decide +kernel) c4_B0c_sub_105_p4 c4_B0c_sub_105_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩) (by decide +kernel) c4_B0c_sub_105_p6 c4_B0c_sub_105_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩) (by decide +kernel) c4_B0c_sub_105_p8 c4_B0c_sub_105_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩) (by decide +kernel) c4_B0c_sub_105_p10 c4_B0c_sub_105_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩) (by decide +kernel) c4_B0c_sub_105_p12 c4_B0c_sub_105_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩) (by decide +kernel) c4_B0c_sub_105_p14 c4_B0c_sub_105_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 64047692 64047692) (.lf 68466761 70731946)) (.spT (.lf 63853438 63853438) (.lf 68299769 70498157))) (.spT (.lf 63568293 63568293) (.lf 67999965 70198352))) (.lf 89889546 93102413)) (.spT (.spC (.spT (.lf 63199352 63199352) (.lf 67603072 69806081)) (.spT (.lf 62842757 62842757) (.lf 67273622 69377796))) (.lf 90495296 90495296))) (.spC (.spT (.spC (.spT (.lf 62497977 62497977) (.lf 66924354 68989453)) (.spT (.lf 62164512 62164512) (.lf 66533364 68663628))) (.lf 89593573 89593573)) (.spT (.spC (.spT (.lf 61841892 61841892) (.lf 66209628 68279575)) (.spT (.lf 61529668 61529668) (.lf 65919517 67957230))) (.lf 88751611 88751611)))) (.spC (.spC (.spT (.spC (.spT (.lf 61227421 61227421) (.lf 65602165 67640050)) (.spT (.lf 60934751 60934751) (.lf 65282778 67320662))) (.lf 87964585 87964585)) (.spT (.spC (.spT (.lf 60651280 60651280) (.lf 64964509 67001012)) (.spT (.lf 60376650 60376650) (.lf 64647918 66652761))) (.lf 87228180 87228180))) (.spC (.spT (.spC (.spT (.lf 60110523 60110523) (.lf 64375323 66430487)) (.spT (.lf 59852575 59852575) (.lf 64124592 66148414))) (.lf 86538526 86538526)) (.spT (.spC (.spT (.lf 59602501 59602501) (.lf 63874592 65932512)) (.spT (.lf 59360010 59360010) (.lf 63625810 65652634))) (.lf 85892138 85892138))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 59124826 59124826) (.lf 63369976 65400153)) (.spT (.lf 58896686 58896686) (.lf 63123040 65153217))) (.lf 85285876 85285876)) (.spT (.spC (.spT (.lf 58675340 58675340) (.lf 62876945 64879054)) (.spT (.lf 58460548 58460548) (.lf 62662348 64695113))) (.lf 84716898 84716898))) (.spC (.spT (.spC (.spT (.lf 58252085 58252085) (.lf 62418128 64423260)) (.spT (.lf 58049732 58049732) (.lf 62235441 64271021))) (.lf 84182626 84182626)) (.spT (.spC (.spT (.lf 57853283 57853283) (.lf 61992895 64000788)) (.spT (.lf 57662541 57662541) (.lf 61811453 63819345))) (.lf 83680718 83680718)))) (.spC (.spC (.spT (.spC (.spT (.lf 57477316 57477316) (.lf 61601810 63617325)) (.spT (.lf 57297429 57297429) (.lf 61421336 63466929))) (.lf 83209041 83209041)) (.spT (.spC (.spT (.lf 57122706 57122706) (.lf 61241814 63255042)) (.spT (.lf 56952984 56952984) (.lf 61032594 63045822))) (.lf 82765648 82765648))) (.spC (.spT (.spC (.spT (.lf 56788104 56788104) (.lf 60894517 62925313)) (.spT (.lf 56627915 56627915) (.lf 60716550 62747345))) (.lf 82348757 82348757)) (.spT (.spC (.spT (.lf 56472271 56472271) (.lf 60538727 62571545)) (.spT (.lf 56321034 56321034) (.lf 60391144 62423962))) (.lf 81956736 81956736)))))) = true) :=
  c4_B0c_sub_105

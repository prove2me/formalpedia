-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0c_P11_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:13:38.737521+00:00
-- url     : https://prove2.me/submissions/1205ca0d-6de3-4d3c-9194-24a4a5d19757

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

private theorem c4_B0c_sub_176_p0 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234359498199446456641546878976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15044608 15044608) (.lf 16347501 16512861)) (.spT (.lf 15036110 15036110) (.lf 16347501 16512861))) (.lf 22043068 22043068)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_176_p1 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423234359498199446456641546878976, 0, true⟩ ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15027649 15027649) (.lf 16336452 16496897)) (.spT (.lf 15019225 15019225) (.lf 16320560 16496897))) (.lf 22018267 22018267)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_176_p2 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27645239 27645239) (.lf 30260527 30598491)) (.spT (.lf 27614135 27614135) (.lf 30230962 30554142))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_176_p3 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩ ⟨6277101735386680763835789423234514240704357129175909269504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15010836 15010836) (.lf 16315603 16485064)) (.spT (.lf 15002484 15002484) (.lf 16299655 16469115))) (.lf 21993679 21993679)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_176_p4 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423234514240704357129175909269504, 0, true⟩ ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14994168 14994168) (.lf 16299701 16469188)) (.spT (.lf 14985887 14985887) (.lf 16283768 16453255))) (.lf 21969302 21969302)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_176_p5 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩ ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27583298 27583298) (.lf 30208249 30527073)) (.spT (.lf 27552726 27552726) (.lf 30178834 30497659))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_176_p6 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩ ⟨6277101735386680763835789423234668983209267801710271660032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14977642 14977642) (.lf 16280692 16438334)) (.spT (.lf 14969433 14969433) (.lf 16264855 16438334))) (.lf 21945135 21945135)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_176_p7 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423234668983209267801710271660032, 0, true⟩ ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14961260 14961260) (.lf 16259961 16422712)) (.spT (.lf 14953121 14953121) (.lf 16259961 16414765))) (.lf 21921177 21921177)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_176_p8 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩ ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27522417 27522417) (.lf 30127849 30450747)) (.spT (.lf 27492370 27492370) (.lf 30098413 30421311))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_176_p9 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩ ⟨6277101735386680763835789423234823725714178474244634050560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14945019 14945019) (.lf 16244052 16413898)) (.spT (.lf 14936951 14936951) (.lf 16244052 16398019))) (.lf 21897426 21897426)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_176_p10 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423234823725714178474244634050560, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14928918 14928918) (.lf 16228219 16382228)) (.spT (.lf 14920920 14920920) (.lf 16228219 16382228))) (.lf 21873881 21873881)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_176_p11 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27462582 27462582) (.lf 30054345 30394513)) (.spT (.lf 27433053 27433053) (.lf 30039655 30350445))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_176 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15044608 15044608) (.lf 16347501 16512861)) (.spT (.lf 15036110 15036110) (.lf 16347501 16512861))) (.lf 22043068 22043068)) (.spT (.spC (.spT (.lf 15027649 15027649) (.lf 16336452 16496897)) (.spT (.lf 15019225 15019225) (.lf 16320560 16496897))) (.lf 22018267 22018267))) (.spC (.spT (.lf 27645239 27645239) (.lf 30260527 30598491)) (.spT (.lf 27614135 27614135) (.lf 30230962 30554142)))) (.spT (.spC (.spT (.spC (.spT (.lf 15010836 15010836) (.lf 16315603 16485064)) (.spT (.lf 15002484 15002484) (.lf 16299655 16469115))) (.lf 21993679 21993679)) (.spT (.spC (.spT (.lf 14994168 14994168) (.lf 16299701 16469188)) (.spT (.lf 14985887 14985887) (.lf 16283768 16453255))) (.lf 21969302 21969302))) (.spC (.spT (.lf 27583298 27583298) (.lf 30208249 30527073)) (.spT (.lf 27552726 27552726) (.lf 30178834 30497659))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14977642 14977642) (.lf 16280692 16438334)) (.spT (.lf 14969433 14969433) (.lf 16264855 16438334))) (.lf 21945135 21945135)) (.spT (.spC (.spT (.lf 14961260 14961260) (.lf 16259961 16422712)) (.spT (.lf 14953121 14953121) (.lf 16259961 16414765))) (.lf 21921177 21921177))) (.spC (.spT (.lf 27522417 27522417) (.lf 30127849 30450747)) (.spT (.lf 27492370 27492370) (.lf 30098413 30421311)))) (.spT (.spC (.spT (.spC (.spT (.lf 14945019 14945019) (.lf 16244052 16413898)) (.spT (.lf 14936951 14936951) (.lf 16244052 16398019))) (.lf 21897426 21897426)) (.spT (.spC (.spT (.lf 14928918 14928918) (.lf 16228219 16382228)) (.spT (.lf 14920920 14920920) (.lf 16228219 16382228))) (.lf 21873881 21873881))) (.spC (.spT (.lf 27462582 27462582) (.lf 30054345 30394513)) (.spT (.lf 27433053 27433053) (.lf 30039655 30350445)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234359498199446456641546878976, 0, true⟩) (by decide +kernel) c4_B0c_sub_176_p0 c4_B0c_sub_176_p1) c4_B0c_sub_176_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234514240704357129175909269504, 0, true⟩) (by decide +kernel) c4_B0c_sub_176_p3 c4_B0c_sub_176_p4) c4_B0c_sub_176_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234668983209267801710271660032, 0, true⟩) (by decide +kernel) c4_B0c_sub_176_p6 c4_B0c_sub_176_p7) c4_B0c_sub_176_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234823725714178474244634050560, 0, true⟩) (by decide +kernel) c4_B0c_sub_176_p9 c4_B0c_sub_176_p10) c4_B0c_sub_176_p11)))

private theorem c4_B0c_sub_177_p0 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423234978468219089146778996441088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14912958 14912958) (.lf 16212986 16375500)) (.spT (.lf 14905029 14905029) (.lf 16205065 16367580))) (.lf 21850540 21850540)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_177_p1 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423234978468219089146778996441088, 0, true⟩ ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14897136 14897136) (.lf 16189271 16359732)) (.spT (.lf 14889277 14889277) (.lf 16189271 16343907))) (.lf 21827402 21827402)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_177_p2 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27403780 27403780) (.lf 30011521 30322561)) (.spT (.lf 27374762 27374762) (.lf 29967559 30278599))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_177_p3 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩ ⟨6277101735386680763835789423235133210723999819313358831616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14881452 14881452) (.lf 16178282 16336028)) (.spT (.lf 14873662 14873662) (.lf 16178282 16328159))) (.lf 21804466 21804466)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_177_p4 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423235133210723999819313358831616, 0, true⟩ ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14865905 14865905) (.lf 16165579 16320532)) (.spT (.lf 14858183 14858183) (.lf 16157682 16304738))) (.lf 21781731 21781731)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_177_p5 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩ ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27345997 27345997) (.lf 29938337 30249262)) (.spT (.lf 27317484 27317484) (.lf 29923711 30220012))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_177_p6 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩ ⟨6277101735386680763835789423235287953228910491847721222144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14850495 14850495) (.lf 16141888 16300730)) (.spT (.lf 14842840 14842840) (.lf 16141888 16292841))) (.lf 21759196 21759196)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_177_p7 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423235287953228910491847721222144, 0, true⟩ ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14835220 14835220) (.lf 16126155 16285023)) (.spT (.lf 14827633 14827633) (.lf 16118273 16277141))) (.lf 21736858 21736858)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_177_p8 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩ ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27289221 27289221) (.lf 29879920 30193417)) (.spT (.lf 27261207 27261207) (.lf 29865324 30164223))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_177_p9 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩ ⟨6277101735386680763835789423235442695733821164382083612672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14820079 14820079) (.lf 16110391 16269393)) (.spT (.lf 14812559 14812559) (.lf 16110391 16261519))) (.lf 21714717 21714717)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_177_p10 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423235442695733821164382083612672, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14805073 14805073) (.lf 16094689 16253717)) (.spT (.lf 14797619 14797619) (.lf 16094689 16237984))) (.lf 21692772 21692772)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_177_p11 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27233439 27233439) (.lf 29821618 30120403)) (.spT (.lf 27205916 27205916) (.lf 29792481 30091266))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_177 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14912958 14912958) (.lf 16212986 16375500)) (.spT (.lf 14905029 14905029) (.lf 16205065 16367580))) (.lf 21850540 21850540)) (.spT (.spC (.spT (.lf 14897136 14897136) (.lf 16189271 16359732)) (.spT (.lf 14889277 14889277) (.lf 16189271 16343907))) (.lf 21827402 21827402))) (.spC (.spT (.lf 27403780 27403780) (.lf 30011521 30322561)) (.spT (.lf 27374762 27374762) (.lf 29967559 30278599)))) (.spT (.spC (.spT (.spC (.spT (.lf 14881452 14881452) (.lf 16178282 16336028)) (.spT (.lf 14873662 14873662) (.lf 16178282 16328159))) (.lf 21804466 21804466)) (.spT (.spC (.spT (.lf 14865905 14865905) (.lf 16165579 16320532)) (.spT (.lf 14858183 14858183) (.lf 16157682 16304738))) (.lf 21781731 21781731))) (.spC (.spT (.lf 27345997 27345997) (.lf 29938337 30249262)) (.spT (.lf 27317484 27317484) (.lf 29923711 30220012))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14850495 14850495) (.lf 16141888 16300730)) (.spT (.lf 14842840 14842840) (.lf 16141888 16292841))) (.lf 21759196 21759196)) (.spT (.spC (.spT (.lf 14835220 14835220) (.lf 16126155 16285023)) (.spT (.lf 14827633 14827633) (.lf 16118273 16277141))) (.lf 21736858 21736858))) (.spC (.spT (.lf 27289221 27289221) (.lf 29879920 30193417)) (.spT (.lf 27261207 27261207) (.lf 29865324 30164223)))) (.spT (.spC (.spT (.spC (.spT (.lf 14820079 14820079) (.lf 16110391 16269393)) (.spT (.lf 14812559 14812559) (.lf 16110391 16261519))) (.lf 21714717 21714717)) (.spT (.spC (.spT (.lf 14805073 14805073) (.lf 16094689 16253717)) (.spT (.lf 14797619 14797619) (.lf 16094689 16237984))) (.lf 21692772 21692772))) (.spC (.spT (.lf 27233439 27233439) (.lf 29821618 30120403)) (.spT (.lf 27205916 27205916) (.lf 29792481 30091266)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234978468219089146778996441088, 0, true⟩) (by decide +kernel) c4_B0c_sub_177_p0 c4_B0c_sub_177_p1) c4_B0c_sub_177_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235133210723999819313358831616, 0, true⟩) (by decide +kernel) c4_B0c_sub_177_p3 c4_B0c_sub_177_p4) c4_B0c_sub_177_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235287953228910491847721222144, 0, true⟩) (by decide +kernel) c4_B0c_sub_177_p6 c4_B0c_sub_177_p7) c4_B0c_sub_177_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235442695733821164382083612672, 0, true⟩) (by decide +kernel) c4_B0c_sub_177_p9 c4_B0c_sub_177_p10) c4_B0c_sub_177_p11)))

private theorem c4_B0c_sub_178_p0 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423235597438238731836916446003200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14790199 14790199) (.lf 16078956 16238070)) (.spT (.lf 14782811 14782811) (.lf 16078956 16222353))) (.lf 21671021 21671021)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_178_p1 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423235597438238731836916446003200, 0, true⟩ ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14775457 14775457) (.lf 16063284 16222424)) (.spT (.lf 14768135 14768135) (.lf 16063284 16206722))) (.lf 21649464 21649464)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_178_p2 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27178638 27178638) (.lf 29763429 30062054)) (.spT (.lf 27151602 27151602) (.lf 29734349 30032974))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_178_p3 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩ ⟨6277101735386680763835789423235752180743642509450808393728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14760846 14760846) (.lf 16047582 16205614)) (.spT (.lf 14753590 14753590) (.lf 16047582 16189927))) (.lf 21628099 21628099)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_178_p4 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423235752180743642509450808393728, 0, true⟩ ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14746366 14746366) (.lf 16031941 16179397)) (.spT (.lf 14739175 14739175) (.lf 16031941 16179397))) (.lf 21606925 21606925)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_178_p5 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩ ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27124807 27124807) (.lf 29705354 29992023)) (.spT (.lf 27098251 27098251) (.lf 29676330 29962999))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_178_p6 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩ ⟨6277101735386680763835789423235906923248553181985170784256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14732016 14732016) (.lf 16016270 16163882)) (.spT (.lf 14724889 14724889) (.lf 16016270 16163882))) (.lf 21585940 21585940)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_178_p7 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423235906923248553181985170784256, 0, true⟩ ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14717794 14717794) (.lf 16000659 16148297)) (.spT (.lf 14710732 14710732) (.lf 16000659 16148297))) (.lf 21565144 21565144)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_178_p8 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩ ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27071933 27071933) (.lf 29647392 29933971)) (.spT (.lf 27045852 27045852) (.lf 29632909 29905004))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_178_p9 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩ ⟨6277101735386680763835789423236061665753463854519533174784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14703701 14703701) (.lf 15992831 16139330)) (.spT (.lf 14696702 14696702) (.lf 15977198 16123697))) (.lf 21544536 21544536)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_178_p10 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423236061665753463854519533174784, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14689735 14689735) (.lf 15977244 16115949)) (.spT (.lf 14682800 14682800) (.lf 15961626 16108140))) (.lf 21524114 21524114)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_178_p11 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27020007 27020007) (.lf 29589543 29864241)) (.spT (.lf 26994395 26994395) (.lf 29575081 29849779))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_178 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14790199 14790199) (.lf 16078956 16238070)) (.spT (.lf 14782811 14782811) (.lf 16078956 16222353))) (.lf 21671021 21671021)) (.spT (.spC (.spT (.lf 14775457 14775457) (.lf 16063284 16222424)) (.spT (.lf 14768135 14768135) (.lf 16063284 16206722))) (.lf 21649464 21649464))) (.spC (.spT (.lf 27178638 27178638) (.lf 29763429 30062054)) (.spT (.lf 27151602 27151602) (.lf 29734349 30032974)))) (.spT (.spC (.spT (.spC (.spT (.lf 14760846 14760846) (.lf 16047582 16205614)) (.spT (.lf 14753590 14753590) (.lf 16047582 16189927))) (.lf 21628099 21628099)) (.spT (.spC (.spT (.lf 14746366 14746366) (.lf 16031941 16179397)) (.spT (.lf 14739175 14739175) (.lf 16031941 16179397))) (.lf 21606925 21606925))) (.spC (.spT (.lf 27124807 27124807) (.lf 29705354 29992023)) (.spT (.lf 27098251 27098251) (.lf 29676330 29962999))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14732016 14732016) (.lf 16016270 16163882)) (.spT (.lf 14724889 14724889) (.lf 16016270 16163882))) (.lf 21585940 21585940)) (.spT (.spC (.spT (.lf 14717794 14717794) (.lf 16000659 16148297)) (.spT (.lf 14710732 14710732) (.lf 16000659 16148297))) (.lf 21565144 21565144))) (.spC (.spT (.lf 27071933 27071933) (.lf 29647392 29933971)) (.spT (.lf 27045852 27045852) (.lf 29632909 29905004)))) (.spT (.spC (.spT (.spC (.spT (.lf 14703701 14703701) (.lf 15992831 16139330)) (.spT (.lf 14696702 14696702) (.lf 15977198 16123697))) (.lf 21544536 21544536)) (.spT (.spC (.spT (.lf 14689735 14689735) (.lf 15977244 16115949)) (.spT (.lf 14682800 14682800) (.lf 15961626 16108140))) (.lf 21524114 21524114))) (.spC (.spT (.lf 27020007 27020007) (.lf 29589543 29864241)) (.spT (.lf 26994395 26994395) (.lf 29575081 29849779)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235597438238731836916446003200, 0, true⟩) (by decide +kernel) c4_B0c_sub_178_p0 c4_B0c_sub_178_p1) c4_B0c_sub_178_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235752180743642509450808393728, 0, true⟩) (by decide +kernel) c4_B0c_sub_178_p3 c4_B0c_sub_178_p4) c4_B0c_sub_178_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235906923248553181985170784256, 0, true⟩) (by decide +kernel) c4_B0c_sub_178_p6 c4_B0c_sub_178_p7) c4_B0c_sub_178_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236061665753463854519533174784, 0, true⟩) (by decide +kernel) c4_B0c_sub_178_p9 c4_B0c_sub_178_p10) c4_B0c_sub_178_p11)))

private theorem c4_B0c_sub_179_p0 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236216408258374527053895565312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14675896 14675896) (.lf 15961759 16100627)) (.spT (.lf 14669024 14669024) (.lf 15961759 16092826))) (.lf 21503878 21503878)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_179_p1 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423236216408258374527053895565312, 0, true⟩ ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14662183 14662183) (.lf 15946202 16092887)) (.spT (.lf 14655373 14655373) (.lf 15946202 16077299))) (.lf 21483826 21483826)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_179_p2 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26969015 26969015) (.lf 29532054 29806674)) (.spT (.lf 26943867 26943867) (.lf 29517620 29792239))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_179_p3 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩ ⟨6277101735386680763835789423236371150763285199588257955840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14648595 14648595) (.lf 15930614 16077421)) (.spT (.lf 14641847 14641847) (.lf 15930614 16061849))) (.lf 21463957 21463957)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_179_p4 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423236371150763285199588257955840, 0, true⟩ ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14635131 14635131) (.lf 15915087 16061909)) (.spT (.lf 14628446 14628446) (.lf 15915087 16046352))) (.lf 21444270 21444270)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_179_p5 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩ ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26918949 26918949) (.lf 29488837 29763343)) (.spT (.lf 26894259 26894259) (.lf 29474431 29734531))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_179_p6 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩ ⟨6277101735386680763835789423236525893268195872122620346368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14621791 14621791) (.lf 15907309 16042485)) (.spT (.lf 14615168 14615168) (.lf 15891759 16026935))) (.lf 21424765 21424765)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_179_p7 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423236525893268195872122620346368, 0, true⟩ ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14608575 14608575) (.lf 15891805 16026995)) (.spT (.lf 14602012 14602012) (.lf 15891805 16026995))) (.lf 21405439 21405439)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_179_p8 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩ ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26869796 26869796) (.lf 29431312 29694000)) (.spT (.lf 26845559 26845559) (.lf 29416927 29679615))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_179_p9 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩ ⟨6277101735386680763835789423236680635773106544656982736896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14595480 14595480) (.lf 15876270 16011582)) (.spT (.lf 14588979 14588979) (.lf 15876270 16011582))) (.lf 21386293 21386293)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_179_p10 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423236680635773106544656982736896, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14582508 14582508) (.lf 15860796 15994699)) (.spT (.lf 14576067 14576067) (.lf 15860796 15994699))) (.lf 21367325 21367325)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_179_p11 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26821547 26821547) (.lf 29388241 29650818)) (.spT (.lf 26797758 26797758) (.lf 29373885 29622104))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_179 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14675896 14675896) (.lf 15961759 16100627)) (.spT (.lf 14669024 14669024) (.lf 15961759 16092826))) (.lf 21503878 21503878)) (.spT (.spC (.spT (.lf 14662183 14662183) (.lf 15946202 16092887)) (.spT (.lf 14655373 14655373) (.lf 15946202 16077299))) (.lf 21483826 21483826))) (.spC (.spT (.lf 26969015 26969015) (.lf 29532054 29806674)) (.spT (.lf 26943867 26943867) (.lf 29517620 29792239)))) (.spT (.spC (.spT (.spC (.spT (.lf 14648595 14648595) (.lf 15930614 16077421)) (.spT (.lf 14641847 14641847) (.lf 15930614 16061849))) (.lf 21463957 21463957)) (.spT (.spC (.spT (.lf 14635131 14635131) (.lf 15915087 16061909)) (.spT (.lf 14628446 14628446) (.lf 15915087 16046352))) (.lf 21444270 21444270))) (.spC (.spT (.lf 26918949 26918949) (.lf 29488837 29763343)) (.spT (.lf 26894259 26894259) (.lf 29474431 29734531))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14621791 14621791) (.lf 15907309 16042485)) (.spT (.lf 14615168 14615168) (.lf 15891759 16026935))) (.lf 21424765 21424765)) (.spT (.spC (.spT (.lf 14608575 14608575) (.lf 15891805 16026995)) (.spT (.lf 14602012 14602012) (.lf 15891805 16026995))) (.lf 21405439 21405439))) (.spC (.spT (.lf 26869796 26869796) (.lf 29431312 29694000)) (.spT (.lf 26845559 26845559) (.lf 29416927 29679615)))) (.spT (.spC (.spT (.spC (.spT (.lf 14595480 14595480) (.lf 15876270 16011582)) (.spT (.lf 14588979 14588979) (.lf 15876270 16011582))) (.lf 21386293 21386293)) (.spT (.spC (.spT (.lf 14582508 14582508) (.lf 15860796 15994699)) (.spT (.lf 14576067 14576067) (.lf 15860796 15994699))) (.lf 21367325 21367325))) (.spC (.spT (.lf 26821547 26821547) (.lf 29388241 29650818)) (.spT (.lf 26797758 26797758) (.lf 29373885 29622104)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236216408258374527053895565312, 0, true⟩) (by decide +kernel) c4_B0c_sub_179_p0 c4_B0c_sub_179_p1) c4_B0c_sub_179_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236371150763285199588257955840, 0, true⟩) (by decide +kernel) c4_B0c_sub_179_p3 c4_B0c_sub_179_p4) c4_B0c_sub_179_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236525893268195872122620346368, 0, true⟩) (by decide +kernel) c4_B0c_sub_179_p6 c4_B0c_sub_179_p7) c4_B0c_sub_179_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236680635773106544656982736896, 0, true⟩) (by decide +kernel) c4_B0c_sub_179_p9 c4_B0c_sub_179_p10) c4_B0c_sub_179_p11)))

private theorem c4_B0c_sub_180_p0 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423236835378278017217191345127424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14569656 14569656) (.lf 15853055 15988475)) (.spT (.lf 14563276 14563276) (.lf 15837559 15972979))) (.lf 21348534 21348534)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_180_p1 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423236835378278017217191345127424, 0, true⟩ ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14556925 14556925) (.lf 15837604 15965298)) (.spT (.lf 14550604 14550604) (.lf 15837604 15957558))) (.lf 21329919 21329919)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_180_p2 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26774191 26774191) (.lf 29330933 29593431)) (.spT (.lf 26750846 26750846) (.lf 29316597 29564759))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_180_p3 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩ ⟨6277101735386680763835789423236990120782927889725707517952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14544314 14544314) (.lf 15822122 15949945)) (.spT (.lf 14538053 14538053) (.lf 15822122 15942212))) (.lf 21311480 21311480)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_180_p4 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423236990120782927889725707517952, 0, true⟩ ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14531821 14531821) (.lf 15814427 15942272)) (.spT (.lf 14525620 14525620) (.lf 15806701 15926821))) (.lf 21293214 21293214)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_180_p5 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩ ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26727720 26727720) (.lf 29273702 29536088)) (.spT (.lf 26704813 26704813) (.lf 29259394 29521780))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_180_p6 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩ ⟨6277101735386680763835789423237144863287838562260069908480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14519447 14519447) (.lf 15798949 15931957)) (.spT (.lf 14513305 14513305) (.lf 15798949 15916513))) (.lf 21275122 21275122)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_180_p7 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423237144863287838562260069908480, 0, true⟩ ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14507191 14507191) (.lf 15783551 15915156)) (.spT (.lf 14501107 14501107) (.lf 15775836 15907441))) (.lf 21257203 21257203)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_180_p8 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩ ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26682123 26682123) (.lf 29245114 29495757)) (.spT (.lf 26659649 26659649) (.lf 29216540 29467184))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_180_p9 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩ ⟨6277101735386680763835789423237299605792749234794432299008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14495052 14495052) (.lf 15775829 15899929)) (.spT (.lf 14489026 14489026) (.lf 15760408 15884508))) (.lf 21239455 21239455)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_180_p10 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423237299605792749234794432299008, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14483030 14483030) (.lf 15760453 15884568)) (.spT (.lf 14477062 14477062) (.lf 15760453 15884568))) (.lf 21221877 21221877)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_180_p11 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26637390 26637390) (.lf 29188050 29438610)) (.spT (.lf 26615345 26615345) (.lf 29173785 29410078))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_180 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14569656 14569656) (.lf 15853055 15988475)) (.spT (.lf 14563276 14563276) (.lf 15837559 15972979))) (.lf 21348534 21348534)) (.spT (.spC (.spT (.lf 14556925 14556925) (.lf 15837604 15965298)) (.spT (.lf 14550604 14550604) (.lf 15837604 15957558))) (.lf 21329919 21329919))) (.spC (.spT (.lf 26774191 26774191) (.lf 29330933 29593431)) (.spT (.lf 26750846 26750846) (.lf 29316597 29564759)))) (.spT (.spC (.spT (.spC (.spT (.lf 14544314 14544314) (.lf 15822122 15949945)) (.spT (.lf 14538053 14538053) (.lf 15822122 15942212))) (.lf 21311480 21311480)) (.spT (.spC (.spT (.lf 14531821 14531821) (.lf 15814427 15942272)) (.spT (.lf 14525620 14525620) (.lf 15806701 15926821))) (.lf 21293214 21293214))) (.spC (.spT (.lf 26727720 26727720) (.lf 29273702 29536088)) (.spT (.lf 26704813 26704813) (.lf 29259394 29521780))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14519447 14519447) (.lf 15798949 15931957)) (.spT (.lf 14513305 14513305) (.lf 15798949 15916513))) (.lf 21275122 21275122)) (.spT (.spC (.spT (.lf 14507191 14507191) (.lf 15783551 15915156)) (.spT (.lf 14501107 14501107) (.lf 15775836 15907441))) (.lf 21257203 21257203))) (.spC (.spT (.lf 26682123 26682123) (.lf 29245114 29495757)) (.spT (.lf 26659649 26659649) (.lf 29216540 29467184)))) (.spT (.spC (.spT (.spC (.spT (.lf 14495052 14495052) (.lf 15775829 15899929)) (.spT (.lf 14489026 14489026) (.lf 15760408 15884508))) (.lf 21239455 21239455)) (.spT (.spC (.spT (.lf 14483030 14483030) (.lf 15760453 15884568)) (.spT (.lf 14477062 14477062) (.lf 15760453 15884568))) (.lf 21221877 21221877))) (.spC (.spT (.lf 26637390 26637390) (.lf 29188050 29438610)) (.spT (.lf 26615345 26615345) (.lf 29173785 29410078)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236835378278017217191345127424, 0, true⟩) (by decide +kernel) c4_B0c_sub_180_p0 c4_B0c_sub_180_p1) c4_B0c_sub_180_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236990120782927889725707517952, 0, true⟩) (by decide +kernel) c4_B0c_sub_180_p3 c4_B0c_sub_180_p4) c4_B0c_sub_180_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237144863287838562260069908480, 0, true⟩) (by decide +kernel) c4_B0c_sub_180_p6 c4_B0c_sub_180_p7) c4_B0c_sub_180_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237299605792749234794432299008, 0, true⟩) (by decide +kernel) c4_B0c_sub_180_p9 c4_B0c_sub_180_p10) c4_B0c_sub_180_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15044608 15044608) (.lf 16347501 16512861)) (.spT (.lf 15036110 15036110) (.lf 16347501 16512861))) (.lf 22043068 22043068)) (.spT (.spC (.spT (.lf 15027649 15027649) (.lf 16336452 16496897)) (.spT (.lf 15019225 15019225) (.lf 16320560 16496897))) (.lf 22018267 22018267))) (.spC (.spT (.lf 27645239 27645239) (.lf 30260527 30598491)) (.spT (.lf 27614135 27614135) (.lf 30230962 30554142)))) (.spT (.spC (.spT (.spC (.spT (.lf 15010836 15010836) (.lf 16315603 16485064)) (.spT (.lf 15002484 15002484) (.lf 16299655 16469115))) (.lf 21993679 21993679)) (.spT (.spC (.spT (.lf 14994168 14994168) (.lf 16299701 16469188)) (.spT (.lf 14985887 14985887) (.lf 16283768 16453255))) (.lf 21969302 21969302))) (.spC (.spT (.lf 27583298 27583298) (.lf 30208249 30527073)) (.spT (.lf 27552726 27552726) (.lf 30178834 30497659))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14977642 14977642) (.lf 16280692 16438334)) (.spT (.lf 14969433 14969433) (.lf 16264855 16438334))) (.lf 21945135 21945135)) (.spT (.spC (.spT (.lf 14961260 14961260) (.lf 16259961 16422712)) (.spT (.lf 14953121 14953121) (.lf 16259961 16414765))) (.lf 21921177 21921177))) (.spC (.spT (.lf 27522417 27522417) (.lf 30127849 30450747)) (.spT (.lf 27492370 27492370) (.lf 30098413 30421311)))) (.spT (.spC (.spT (.spC (.spT (.lf 14945019 14945019) (.lf 16244052 16413898)) (.spT (.lf 14936951 14936951) (.lf 16244052 16398019))) (.lf 21897426 21897426)) (.spT (.spC (.spT (.lf 14928918 14928918) (.lf 16228219 16382228)) (.spT (.lf 14920920 14920920) (.lf 16228219 16382228))) (.lf 21873881 21873881))) (.spC (.spT (.lf 27462582 27462582) (.lf 30054345 30394513)) (.spT (.lf 27433053 27433053) (.lf 30039655 30350445)))))) = true) ∧
    (evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14912958 14912958) (.lf 16212986 16375500)) (.spT (.lf 14905029 14905029) (.lf 16205065 16367580))) (.lf 21850540 21850540)) (.spT (.spC (.spT (.lf 14897136 14897136) (.lf 16189271 16359732)) (.spT (.lf 14889277 14889277) (.lf 16189271 16343907))) (.lf 21827402 21827402))) (.spC (.spT (.lf 27403780 27403780) (.lf 30011521 30322561)) (.spT (.lf 27374762 27374762) (.lf 29967559 30278599)))) (.spT (.spC (.spT (.spC (.spT (.lf 14881452 14881452) (.lf 16178282 16336028)) (.spT (.lf 14873662 14873662) (.lf 16178282 16328159))) (.lf 21804466 21804466)) (.spT (.spC (.spT (.lf 14865905 14865905) (.lf 16165579 16320532)) (.spT (.lf 14858183 14858183) (.lf 16157682 16304738))) (.lf 21781731 21781731))) (.spC (.spT (.lf 27345997 27345997) (.lf 29938337 30249262)) (.spT (.lf 27317484 27317484) (.lf 29923711 30220012))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14850495 14850495) (.lf 16141888 16300730)) (.spT (.lf 14842840 14842840) (.lf 16141888 16292841))) (.lf 21759196 21759196)) (.spT (.spC (.spT (.lf 14835220 14835220) (.lf 16126155 16285023)) (.spT (.lf 14827633 14827633) (.lf 16118273 16277141))) (.lf 21736858 21736858))) (.spC (.spT (.lf 27289221 27289221) (.lf 29879920 30193417)) (.spT (.lf 27261207 27261207) (.lf 29865324 30164223)))) (.spT (.spC (.spT (.spC (.spT (.lf 14820079 14820079) (.lf 16110391 16269393)) (.spT (.lf 14812559 14812559) (.lf 16110391 16261519))) (.lf 21714717 21714717)) (.spT (.spC (.spT (.lf 14805073 14805073) (.lf 16094689 16253717)) (.spT (.lf 14797619 14797619) (.lf 16094689 16237984))) (.lf 21692772 21692772))) (.spC (.spT (.lf 27233439 27233439) (.lf 29821618 30120403)) (.spT (.lf 27205916 27205916) (.lf 29792481 30091266)))))) = true) ∧
    (evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14790199 14790199) (.lf 16078956 16238070)) (.spT (.lf 14782811 14782811) (.lf 16078956 16222353))) (.lf 21671021 21671021)) (.spT (.spC (.spT (.lf 14775457 14775457) (.lf 16063284 16222424)) (.spT (.lf 14768135 14768135) (.lf 16063284 16206722))) (.lf 21649464 21649464))) (.spC (.spT (.lf 27178638 27178638) (.lf 29763429 30062054)) (.spT (.lf 27151602 27151602) (.lf 29734349 30032974)))) (.spT (.spC (.spT (.spC (.spT (.lf 14760846 14760846) (.lf 16047582 16205614)) (.spT (.lf 14753590 14753590) (.lf 16047582 16189927))) (.lf 21628099 21628099)) (.spT (.spC (.spT (.lf 14746366 14746366) (.lf 16031941 16179397)) (.spT (.lf 14739175 14739175) (.lf 16031941 16179397))) (.lf 21606925 21606925))) (.spC (.spT (.lf 27124807 27124807) (.lf 29705354 29992023)) (.spT (.lf 27098251 27098251) (.lf 29676330 29962999))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14732016 14732016) (.lf 16016270 16163882)) (.spT (.lf 14724889 14724889) (.lf 16016270 16163882))) (.lf 21585940 21585940)) (.spT (.spC (.spT (.lf 14717794 14717794) (.lf 16000659 16148297)) (.spT (.lf 14710732 14710732) (.lf 16000659 16148297))) (.lf 21565144 21565144))) (.spC (.spT (.lf 27071933 27071933) (.lf 29647392 29933971)) (.spT (.lf 27045852 27045852) (.lf 29632909 29905004)))) (.spT (.spC (.spT (.spC (.spT (.lf 14703701 14703701) (.lf 15992831 16139330)) (.spT (.lf 14696702 14696702) (.lf 15977198 16123697))) (.lf 21544536 21544536)) (.spT (.spC (.spT (.lf 14689735 14689735) (.lf 15977244 16115949)) (.spT (.lf 14682800 14682800) (.lf 15961626 16108140))) (.lf 21524114 21524114))) (.spC (.spT (.lf 27020007 27020007) (.lf 29589543 29864241)) (.spT (.lf 26994395 26994395) (.lf 29575081 29849779)))))) = true) ∧
    (evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14675896 14675896) (.lf 15961759 16100627)) (.spT (.lf 14669024 14669024) (.lf 15961759 16092826))) (.lf 21503878 21503878)) (.spT (.spC (.spT (.lf 14662183 14662183) (.lf 15946202 16092887)) (.spT (.lf 14655373 14655373) (.lf 15946202 16077299))) (.lf 21483826 21483826))) (.spC (.spT (.lf 26969015 26969015) (.lf 29532054 29806674)) (.spT (.lf 26943867 26943867) (.lf 29517620 29792239)))) (.spT (.spC (.spT (.spC (.spT (.lf 14648595 14648595) (.lf 15930614 16077421)) (.spT (.lf 14641847 14641847) (.lf 15930614 16061849))) (.lf 21463957 21463957)) (.spT (.spC (.spT (.lf 14635131 14635131) (.lf 15915087 16061909)) (.spT (.lf 14628446 14628446) (.lf 15915087 16046352))) (.lf 21444270 21444270))) (.spC (.spT (.lf 26918949 26918949) (.lf 29488837 29763343)) (.spT (.lf 26894259 26894259) (.lf 29474431 29734531))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14621791 14621791) (.lf 15907309 16042485)) (.spT (.lf 14615168 14615168) (.lf 15891759 16026935))) (.lf 21424765 21424765)) (.spT (.spC (.spT (.lf 14608575 14608575) (.lf 15891805 16026995)) (.spT (.lf 14602012 14602012) (.lf 15891805 16026995))) (.lf 21405439 21405439))) (.spC (.spT (.lf 26869796 26869796) (.lf 29431312 29694000)) (.spT (.lf 26845559 26845559) (.lf 29416927 29679615)))) (.spT (.spC (.spT (.spC (.spT (.lf 14595480 14595480) (.lf 15876270 16011582)) (.spT (.lf 14588979 14588979) (.lf 15876270 16011582))) (.lf 21386293 21386293)) (.spT (.spC (.spT (.lf 14582508 14582508) (.lf 15860796 15994699)) (.spT (.lf 14576067 14576067) (.lf 15860796 15994699))) (.lf 21367325 21367325))) (.spC (.spT (.lf 26821547 26821547) (.lf 29388241 29650818)) (.spT (.lf 26797758 26797758) (.lf 29373885 29622104)))))) = true) ∧
    (evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14569656 14569656) (.lf 15853055 15988475)) (.spT (.lf 14563276 14563276) (.lf 15837559 15972979))) (.lf 21348534 21348534)) (.spT (.spC (.spT (.lf 14556925 14556925) (.lf 15837604 15965298)) (.spT (.lf 14550604 14550604) (.lf 15837604 15957558))) (.lf 21329919 21329919))) (.spC (.spT (.lf 26774191 26774191) (.lf 29330933 29593431)) (.spT (.lf 26750846 26750846) (.lf 29316597 29564759)))) (.spT (.spC (.spT (.spC (.spT (.lf 14544314 14544314) (.lf 15822122 15949945)) (.spT (.lf 14538053 14538053) (.lf 15822122 15942212))) (.lf 21311480 21311480)) (.spT (.spC (.spT (.lf 14531821 14531821) (.lf 15814427 15942272)) (.spT (.lf 14525620 14525620) (.lf 15806701 15926821))) (.lf 21293214 21293214))) (.spC (.spT (.lf 26727720 26727720) (.lf 29273702 29536088)) (.spT (.lf 26704813 26704813) (.lf 29259394 29521780))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14519447 14519447) (.lf 15798949 15931957)) (.spT (.lf 14513305 14513305) (.lf 15798949 15916513))) (.lf 21275122 21275122)) (.spT (.spC (.spT (.lf 14507191 14507191) (.lf 15783551 15915156)) (.spT (.lf 14501107 14501107) (.lf 15775836 15907441))) (.lf 21257203 21257203))) (.spC (.spT (.lf 26682123 26682123) (.lf 29245114 29495757)) (.spT (.lf 26659649 26659649) (.lf 29216540 29467184)))) (.spT (.spC (.spT (.spC (.spT (.lf 14495052 14495052) (.lf 15775829 15899929)) (.spT (.lf 14489026 14489026) (.lf 15760408 15884508))) (.lf 21239455 21239455)) (.spT (.spC (.spT (.lf 14483030 14483030) (.lf 15760453 15884568)) (.spT (.lf 14477062 14477062) (.lf 15760453 15884568))) (.lf 21221877 21221877))) (.spC (.spT (.lf 26637390 26637390) (.lf 29188050 29438610)) (.spT (.lf 26615345 26615345) (.lf 29173785 29410078)))))) = true) :=
  ⟨c4_B0c_sub_176, c4_B0c_sub_177, c4_B0c_sub_178, c4_B0c_sub_179, c4_B0c_sub_180⟩

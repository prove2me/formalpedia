-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1a_P05_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:37:25.174386+00:00
-- url     : https://prove2.me/submissions/4ee180a3-ea89-4801-95b0-3c791bd8605e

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

private theorem c4_B1a_sub_94_p0 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 67912020 72066540) (.spT (.lf 64270656 64270656) (.lf 67713059 71933899))) (.lf 92472753 92472753)) (.spT (.spC (.lf 67185335 71273194) (.spT (.lf 63537103 63537103) (.lf 66988503 71076362))) (.lf 91495174 91495174))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_94_p1 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.lf 66384001 70478177) (.spT (.lf 62851365 62851365) (.lf 66286759 70316107))) (.lf 90583488 90583488)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_94_p2 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 62525180 62525180) (.lf 65931465 69958055)) (.spT (.lf 62209507 62209507) (.lf 65610474 69637064))) (.lf 89732223 89732223)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_94_p3 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 61903920 61903920) (.lf 65293687 69324183)) (.spT (.lf 61608016 61608016) (.lf 64943843 68974339))) (.lf 88936501 88936501)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_94_p4 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 61321413 61321413) (.lf 64627565 68638331)) (.spT (.lf 61043749 61043749) (.lf 64343973 68386249))) (.lf 88191960 88191960)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_94_p5 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 60774681 60774681) (.lf 64103975 68120751)) (.spT (.lf 60513883 60513883) (.lf 63823227 67840004))) (.lf 87494686 87494686)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_94_p6 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 60261046 60261046) (.lf 63543511 67561356)) (.spT (.lf 60015876 60015876) (.lf 63265082 67282927))) (.lf 86841156 86841156)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_94_p7 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59778094 59778094) (.lf 63037372 67063435)) (.spT (.lf 59547433 59547433) (.lf 62791851 66817914))) (.lf 86228196 86228196)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_94_p8 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59323641 59323641) (.lf 62546809 66598361)) (.spT (.lf 59106476 59106476) (.lf 62303199 66354752))) (.lf 85652931 85652931)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_94_p9 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 58895709 58895709) (.lf 62121014 66177255)) (.spT (.lf 58691120 58691120) (.lf 61879062 65935304))) (.lf 85112756 85112756)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_94_p10 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 58492501 58492501) (.lf 61637876 65664124)) (.spT (.lf 58299651 58299651) (.lf 61457561 65513861))) (.lf 84605302 84605302)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_94_p11 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 58112380 58112380) (.lf 61279152 65339767)) (.spT (.lf 57930505 57930505) (.lf 61070110 65130725))) (.lf 84128414 84128414)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_94_p12 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57753852 57753852) (.lf 60861766 64926556)) (.spT (.lf 57582255 57582255) (.lf 60653945 64718735))) (.lf 83680121 83680121)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_94_p13 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57415553 57415553) (.lf 60447621 64491804)) (.spT (.lf 57253594 57253594) (.lf 60270529 64314711))) (.lf 83258624 83258624)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_94_p14 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57096230 57096230) (.lf 60123671 64196047)) (.spT (.lf 56943323 56943323) (.lf 59976813 64049189))) (.lf 82862272 82862272)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_94 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 67912020 72066540) (.spT (.lf 64270656 64270656) (.lf 67713059 71933899))) (.lf 92472753 92472753)) (.spT (.spC (.lf 67185335 71273194) (.spT (.lf 63537103 63537103) (.lf 66988503 71076362))) (.lf 91495174 91495174))) (.spC (.spT (.spC (.lf 66384001 70478177) (.spT (.lf 62851365 62851365) (.lf 66286759 70316107))) (.lf 90583488 90583488)) (.spT (.spC (.spT (.lf 62525180 62525180) (.lf 65931465 69958055)) (.spT (.lf 62209507 62209507) (.lf 65610474 69637064))) (.lf 89732223 89732223)))) (.spC (.spC (.spT (.spC (.spT (.lf 61903920 61903920) (.lf 65293687 69324183)) (.spT (.lf 61608016 61608016) (.lf 64943843 68974339))) (.lf 88936501 88936501)) (.spT (.spC (.spT (.lf 61321413 61321413) (.lf 64627565 68638331)) (.spT (.lf 61043749 61043749) (.lf 64343973 68386249))) (.lf 88191960 88191960))) (.spC (.spT (.spC (.spT (.lf 60774681 60774681) (.lf 64103975 68120751)) (.spT (.lf 60513883 60513883) (.lf 63823227 67840004))) (.lf 87494686 87494686)) (.spT (.spC (.spT (.lf 60261046 60261046) (.lf 63543511 67561356)) (.spT (.lf 60015876 60015876) (.lf 63265082 67282927))) (.lf 86841156 86841156))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 59778094 59778094) (.lf 63037372 67063435)) (.spT (.lf 59547433 59547433) (.lf 62791851 66817914))) (.lf 86228196 86228196)) (.spT (.spC (.spT (.lf 59323641 59323641) (.lf 62546809 66598361)) (.spT (.lf 59106476 59106476) (.lf 62303199 66354752))) (.lf 85652931 85652931))) (.spC (.spT (.spC (.spT (.lf 58895709 58895709) (.lf 62121014 66177255)) (.spT (.lf 58691120 58691120) (.lf 61879062 65935304))) (.lf 85112756 85112756)) (.spT (.spC (.spT (.lf 58492501 58492501) (.lf 61637876 65664124)) (.spT (.lf 58299651 58299651) (.lf 61457561 65513861))) (.lf 84605302 84605302)))) (.spC (.spC (.spT (.spC (.spT (.lf 58112380 58112380) (.lf 61279152 65339767)) (.spT (.lf 57930505 57930505) (.lf 61070110 65130725))) (.lf 84128414 84128414)) (.spT (.spC (.spT (.lf 57753852 57753852) (.lf 60861766 64926556)) (.spT (.lf 57582255 57582255) (.lf 60653945 64718735))) (.lf 83680121 83680121))) (.spC (.spT (.spC (.spT (.lf 57415553 57415553) (.lf 60447621 64491804)) (.spT (.lf 57253594 57253594) (.lf 60270529 64314711))) (.lf 83258624 83258624)) (.spT (.spC (.spT (.lf 57096230 57096230) (.lf 60123671 64196047)) (.spT (.lf 56943323 56943323) (.lf 59976813 64049189))) (.lf 82862272 82862272)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩) (by decide +kernel) c4_B1a_sub_94_p0 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩) (by decide +kernel) c4_B1a_sub_94_p1 c4_B1a_sub_94_p2)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩) (by decide +kernel) c4_B1a_sub_94_p3 c4_B1a_sub_94_p4) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩) (by decide +kernel) c4_B1a_sub_94_p5 c4_B1a_sub_94_p6))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩) (by decide +kernel) c4_B1a_sub_94_p7 c4_B1a_sub_94_p8) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩) (by decide +kernel) c4_B1a_sub_94_p9 c4_B1a_sub_94_p10)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩) (by decide +kernel) c4_B1a_sub_94_p11 c4_B1a_sub_94_p12) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩) (by decide +kernel) c4_B1a_sub_94_p13 c4_B1a_sub_94_p14))))

private theorem c4_B1a_sub_95_p0 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56794736 56794736) (.lf 59812446 63887579)) (.spT (.lf 56650342 56650342) (.lf 59666348 63741481))) (.lf 82489549 82489549)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_95_p1 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56510015 56510015) (.lf 59501732 63609436)) (.spT (.lf 56373637 56373637) (.lf 59356676 63464380))) (.lf 82139061 82139061)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_95_p2 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56241094 56241094) (.lf 59212211 63327977)) (.spT (.lf 56112275 56112275) (.lf 59096675 63154673))) (.lf 81809525 81809525)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_95_p3 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 55987075 55987075) (.lf 58952593 63032814)) (.spT (.lf 55865392 55865392) (.lf 58837508 62888957))) (.lf 81499755 81499755)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_95_p4 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 55747129 55747129) (.lf 58752133 62748675)) (.spT (.lf 55632192 55632192) (.lf 58637495 62634037))) (.lf 81208656 81208656)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_95_p5 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 55520490 55520490) (.lf 58503757 62459490)) (.spT (.lf 55411935 55411935) (.lf 58418225 62345448))) (.lf 80935215 80935215)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_95_p6 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 55306444 55306444) (.lf 58332748 62224209)) (.spT (.lf 55203937 55203937) (.lf 58219039 62110499))) (.lf 80678491 80678491)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_95_p7 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 55104334 55104334) (.lf 58133827 62017446)) (.spT (.lf 55007560 55007560) (.lf 58048753 61875656))) (.lf 80437612 80437612)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_95_p8 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 54913544 54913544) (.lf 57937887 61766713)) (.spT (.lf 54822214 54822214) (.lf 57881363 61681926))) (.lf 80211767 80211767)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_95_p9 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 54733503 54733503) (.lf 57796575 61561187)) (.spT (.lf 54647347 54647347) (.lf 57711995 61448413))) (.lf 80000201 80000201)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_95_p10 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 54563681 54563681) (.lf 57655814 61361052)) (.spT (.lf 54482445 54482445) (.lf 57571440 61276678))) (.lf 79802212 79802212)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_95_p11 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 54403580 54403580) (.lf 57487175 61184349)) (.spT (.lf 54327029 54327029) (.lf 57431035 61100139))) (.lf 79617143 79617143)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_95_p12 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 54252737 54252737) (.lf 57375044 61008083)) (.spT (.lf 54180651 54180651) (.lf 57291039 60924079))) (.lf 79444381 79444381)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_95_p13 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 54110719 54110719) (.lf 57235200 60831857)) (.spT (.lf 54042891 54042891) (.lf 57179279 60747976))) (.lf 79283353 79283353)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_95_p14 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 53977120 53977120) (.lf 57123413 60684080)) (.spT (.lf 53913358 53913358) (.lf 57067601 60600362))) (.lf 79133523 79133523)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_95_p15 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 53851560 53851560) (.lf 56984101 60518172)) (.spT (.lf 53791682 53791682) (.lf 56956249 60462469))) (.lf 78994389 78994389)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_95 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 56794736 56794736) (.lf 59812446 63887579)) (.spT (.lf 56650342 56650342) (.lf 59666348 63741481))) (.lf 82489549 82489549)) (.spT (.spC (.spT (.lf 56510015 56510015) (.lf 59501732 63609436)) (.spT (.lf 56373637 56373637) (.lf 59356676 63464380))) (.lf 82139061 82139061))) (.spC (.spT (.spC (.spT (.lf 56241094 56241094) (.lf 59212211 63327977)) (.spT (.lf 56112275 56112275) (.lf 59096675 63154673))) (.lf 81809525 81809525)) (.spT (.spC (.spT (.lf 55987075 55987075) (.lf 58952593 63032814)) (.spT (.lf 55865392 55865392) (.lf 58837508 62888957))) (.lf 81499755 81499755)))) (.spC (.spC (.spT (.spC (.spT (.lf 55747129 55747129) (.lf 58752133 62748675)) (.spT (.lf 55632192 55632192) (.lf 58637495 62634037))) (.lf 81208656 81208656)) (.spT (.spC (.spT (.lf 55520490 55520490) (.lf 58503757 62459490)) (.spT (.lf 55411935 55411935) (.lf 58418225 62345448))) (.lf 80935215 80935215))) (.spC (.spT (.spC (.spT (.lf 55306444 55306444) (.lf 58332748 62224209)) (.spT (.lf 55203937 55203937) (.lf 58219039 62110499))) (.lf 80678491 80678491)) (.spT (.spC (.spT (.lf 55104334 55104334) (.lf 58133827 62017446)) (.spT (.lf 55007560 55007560) (.lf 58048753 61875656))) (.lf 80437612 80437612))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 54913544 54913544) (.lf 57937887 61766713)) (.spT (.lf 54822214 54822214) (.lf 57881363 61681926))) (.lf 80211767 80211767)) (.spT (.spC (.spT (.lf 54733503 54733503) (.lf 57796575 61561187)) (.spT (.lf 54647347 54647347) (.lf 57711995 61448413))) (.lf 80000201 80000201))) (.spC (.spT (.spC (.spT (.lf 54563681 54563681) (.lf 57655814 61361052)) (.spT (.lf 54482445 54482445) (.lf 57571440 61276678))) (.lf 79802212 79802212)) (.spT (.spC (.spT (.lf 54403580 54403580) (.lf 57487175 61184349)) (.spT (.lf 54327029 54327029) (.lf 57431035 61100139))) (.lf 79617143 79617143)))) (.spC (.spC (.spT (.spC (.spT (.lf 54252737 54252737) (.lf 57375044 61008083)) (.spT (.lf 54180651 54180651) (.lf 57291039 60924079))) (.lf 79444381 79444381)) (.spT (.spC (.spT (.lf 54110719 54110719) (.lf 57235200 60831857)) (.spT (.lf 54042891 54042891) (.lf 57179279 60747976))) (.lf 79283353 79283353))) (.spC (.spT (.spC (.spT (.lf 53977120 53977120) (.lf 57123413 60684080)) (.spT (.lf 53913358 53913358) (.lf 57067601 60600362))) (.lf 79133523 79133523)) (.spT (.spC (.spT (.lf 53851560 53851560) (.lf 56984101 60518172)) (.spT (.lf 53791682 53791682) (.lf 56956249 60462469))) (.lf 78994389 78994389)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩) (by decide +kernel) c4_B1a_sub_95_p0 c4_B1a_sub_95_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩) (by decide +kernel) c4_B1a_sub_95_p2 c4_B1a_sub_95_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩) (by decide +kernel) c4_B1a_sub_95_p4 c4_B1a_sub_95_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩) (by decide +kernel) c4_B1a_sub_95_p6 c4_B1a_sub_95_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩) (by decide +kernel) c4_B1a_sub_95_p8 c4_B1a_sub_95_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩) (by decide +kernel) c4_B1a_sub_95_p10 c4_B1a_sub_95_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩) (by decide +kernel) c4_B1a_sub_95_p12 c4_B1a_sub_95_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩) (by decide +kernel) c4_B1a_sub_95_p14 c4_B1a_sub_95_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 67912020 72066540) (.spT (.lf 64270656 64270656) (.lf 67713059 71933899))) (.lf 92472753 92472753)) (.spT (.spC (.lf 67185335 71273194) (.spT (.lf 63537103 63537103) (.lf 66988503 71076362))) (.lf 91495174 91495174))) (.spC (.spT (.spC (.lf 66384001 70478177) (.spT (.lf 62851365 62851365) (.lf 66286759 70316107))) (.lf 90583488 90583488)) (.spT (.spC (.spT (.lf 62525180 62525180) (.lf 65931465 69958055)) (.spT (.lf 62209507 62209507) (.lf 65610474 69637064))) (.lf 89732223 89732223)))) (.spC (.spC (.spT (.spC (.spT (.lf 61903920 61903920) (.lf 65293687 69324183)) (.spT (.lf 61608016 61608016) (.lf 64943843 68974339))) (.lf 88936501 88936501)) (.spT (.spC (.spT (.lf 61321413 61321413) (.lf 64627565 68638331)) (.spT (.lf 61043749 61043749) (.lf 64343973 68386249))) (.lf 88191960 88191960))) (.spC (.spT (.spC (.spT (.lf 60774681 60774681) (.lf 64103975 68120751)) (.spT (.lf 60513883 60513883) (.lf 63823227 67840004))) (.lf 87494686 87494686)) (.spT (.spC (.spT (.lf 60261046 60261046) (.lf 63543511 67561356)) (.spT (.lf 60015876 60015876) (.lf 63265082 67282927))) (.lf 86841156 86841156))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 59778094 59778094) (.lf 63037372 67063435)) (.spT (.lf 59547433 59547433) (.lf 62791851 66817914))) (.lf 86228196 86228196)) (.spT (.spC (.spT (.lf 59323641 59323641) (.lf 62546809 66598361)) (.spT (.lf 59106476 59106476) (.lf 62303199 66354752))) (.lf 85652931 85652931))) (.spC (.spT (.spC (.spT (.lf 58895709 58895709) (.lf 62121014 66177255)) (.spT (.lf 58691120 58691120) (.lf 61879062 65935304))) (.lf 85112756 85112756)) (.spT (.spC (.spT (.lf 58492501 58492501) (.lf 61637876 65664124)) (.spT (.lf 58299651 58299651) (.lf 61457561 65513861))) (.lf 84605302 84605302)))) (.spC (.spC (.spT (.spC (.spT (.lf 58112380 58112380) (.lf 61279152 65339767)) (.spT (.lf 57930505 57930505) (.lf 61070110 65130725))) (.lf 84128414 84128414)) (.spT (.spC (.spT (.lf 57753852 57753852) (.lf 60861766 64926556)) (.spT (.lf 57582255 57582255) (.lf 60653945 64718735))) (.lf 83680121 83680121))) (.spC (.spT (.spC (.spT (.lf 57415553 57415553) (.lf 60447621 64491804)) (.spT (.lf 57253594 57253594) (.lf 60270529 64314711))) (.lf 83258624 83258624)) (.spT (.spC (.spT (.lf 57096230 57096230) (.lf 60123671 64196047)) (.spT (.lf 56943323 56943323) (.lf 59976813 64049189))) (.lf 82862272 82862272)))))) = true) ∧
    (evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 56794736 56794736) (.lf 59812446 63887579)) (.spT (.lf 56650342 56650342) (.lf 59666348 63741481))) (.lf 82489549 82489549)) (.spT (.spC (.spT (.lf 56510015 56510015) (.lf 59501732 63609436)) (.spT (.lf 56373637 56373637) (.lf 59356676 63464380))) (.lf 82139061 82139061))) (.spC (.spT (.spC (.spT (.lf 56241094 56241094) (.lf 59212211 63327977)) (.spT (.lf 56112275 56112275) (.lf 59096675 63154673))) (.lf 81809525 81809525)) (.spT (.spC (.spT (.lf 55987075 55987075) (.lf 58952593 63032814)) (.spT (.lf 55865392 55865392) (.lf 58837508 62888957))) (.lf 81499755 81499755)))) (.spC (.spC (.spT (.spC (.spT (.lf 55747129 55747129) (.lf 58752133 62748675)) (.spT (.lf 55632192 55632192) (.lf 58637495 62634037))) (.lf 81208656 81208656)) (.spT (.spC (.spT (.lf 55520490 55520490) (.lf 58503757 62459490)) (.spT (.lf 55411935 55411935) (.lf 58418225 62345448))) (.lf 80935215 80935215))) (.spC (.spT (.spC (.spT (.lf 55306444 55306444) (.lf 58332748 62224209)) (.spT (.lf 55203937 55203937) (.lf 58219039 62110499))) (.lf 80678491 80678491)) (.spT (.spC (.spT (.lf 55104334 55104334) (.lf 58133827 62017446)) (.spT (.lf 55007560 55007560) (.lf 58048753 61875656))) (.lf 80437612 80437612))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 54913544 54913544) (.lf 57937887 61766713)) (.spT (.lf 54822214 54822214) (.lf 57881363 61681926))) (.lf 80211767 80211767)) (.spT (.spC (.spT (.lf 54733503 54733503) (.lf 57796575 61561187)) (.spT (.lf 54647347 54647347) (.lf 57711995 61448413))) (.lf 80000201 80000201))) (.spC (.spT (.spC (.spT (.lf 54563681 54563681) (.lf 57655814 61361052)) (.spT (.lf 54482445 54482445) (.lf 57571440 61276678))) (.lf 79802212 79802212)) (.spT (.spC (.spT (.lf 54403580 54403580) (.lf 57487175 61184349)) (.spT (.lf 54327029 54327029) (.lf 57431035 61100139))) (.lf 79617143 79617143)))) (.spC (.spC (.spT (.spC (.spT (.lf 54252737 54252737) (.lf 57375044 61008083)) (.spT (.lf 54180651 54180651) (.lf 57291039 60924079))) (.lf 79444381 79444381)) (.spT (.spC (.spT (.lf 54110719 54110719) (.lf 57235200 60831857)) (.spT (.lf 54042891 54042891) (.lf 57179279 60747976))) (.lf 79283353 79283353))) (.spC (.spT (.spC (.spT (.lf 53977120 53977120) (.lf 57123413 60684080)) (.spT (.lf 53913358 53913358) (.lf 57067601 60600362))) (.lf 79133523 79133523)) (.spT (.spC (.spT (.lf 53851560 53851560) (.lf 56984101 60518172)) (.spT (.lf 53791682 53791682) (.lf 56956249 60462469))) (.lf 78994389 78994389)))))) = true) :=
  ⟨c4_B1a_sub_94, c4_B1a_sub_95⟩

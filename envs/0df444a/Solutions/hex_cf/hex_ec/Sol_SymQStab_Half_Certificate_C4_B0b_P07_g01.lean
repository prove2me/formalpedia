-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0b_P07_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:22:31.976713+00:00
-- url     : https://prove2.me/submissions/35831172-1ee0-4984-ad7d-76f57f6c6b19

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

private theorem c4_B0b_sub_112_p0 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spC (.spT (.lf 63727338 63727338) (.lf 68535003 69991481)) (.spT (.lf 63534057 63534057) (.lf 68334510 69757573))) (.spT (.lf 63250338 63250338) (.lf 68034943 69458006))) (.spC (.lf 89847698 92175920) (.lf 89847698 92175920))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_112_p1 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 62883242 62883242) (.lf 67637976 69034064)) (.spT (.lf 62528430 62528430) (.lf 67308356 68704444))) (.spC (.lf 88888159 91134696) (.lf 88888159 91134696))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_112_p2 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 62185375 62185375) (.lf 66894033 68292805)) (.spT (.lf 61853578 61853578) (.lf 66633237 67966811))) (.spC (.lf 88109831 90351754) (.lf 88109831 90351754))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_112_p3 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 61532571 61532571) (.lf 66265049 67591985)) (.spT (.lf 61221910 61221910) (.lf 65941805 67236416))) (.spC (.lf 87168853 89329788) (.lf 87168853 89329788))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_112_p4 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 60921174 60921174) (.lf 65666885 66945989)) (.spT (.lf 60629968 60629968) (.lf 65347183 66626287))) (.spC (.lf 86409268 88346190) (.lf 86409268 88346190))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_112_p5 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 60347915 60347915) (.lf 65070854 66300011)) (.spT (.lf 60074659 60074659) (.lf 64754669 66015444))) (.spC (.lf 85947106 87807483) (.lf 85947106 87807483))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_112_p6 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59809862 59809862) (.lf 64492922 65730537)) (.spT (.lf 59553204 59553204) (.lf 64209920 65447535))) (.spC (.lf 85280670 87102399) (.lf 85280670 87102399))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_112_p7 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59304381 59304381) (.lf 63939315 65205096)) (.spT (.lf 59063104 59063104) (.lf 63690281 64924933))) (.spC (.lf 84617007 86400099) (.lf 84617007 86400099))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_112 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 63727338 63727338) (.lf 68535003 69991481)) (.spT (.lf 63534057 63534057) (.lf 68334510 69757573))) (.spT (.lf 63250338 63250338) (.lf 68034943 69458006))) (.spC (.lf 89847698 92175920) (.lf 89847698 92175920))) (.spT (.spC (.spT (.lf 62883242 62883242) (.lf 67637976 69034064)) (.spT (.lf 62528430 62528430) (.lf 67308356 68704444))) (.spC (.lf 88888159 91134696) (.lf 88888159 91134696)))) (.spC (.spT (.spC (.spT (.lf 62185375 62185375) (.lf 66894033 68292805)) (.spT (.lf 61853578 61853578) (.lf 66633237 67966811))) (.spC (.lf 88109831 90351754) (.lf 88109831 90351754))) (.spT (.spC (.spT (.lf 61532571 61532571) (.lf 66265049 67591985)) (.spT (.lf 61221910 61221910) (.lf 65941805 67236416))) (.spC (.lf 87168853 89329788) (.lf 87168853 89329788))))) (.spC (.spC (.spT (.spC (.spT (.lf 60921174 60921174) (.lf 65666885 66945989)) (.spT (.lf 60629968 60629968) (.lf 65347183 66626287))) (.spC (.lf 86409268 88346190) (.lf 86409268 88346190))) (.spT (.spC (.spT (.lf 60347915 60347915) (.lf 65070854 66300011)) (.spT (.lf 60074659 60074659) (.lf 64754669 66015444))) (.spC (.lf 85947106 87807483) (.lf 85947106 87807483)))) (.spC (.spT (.spC (.spT (.lf 59809862 59809862) (.lf 64492922 65730537)) (.spT (.lf 59553204 59553204) (.lf 64209920 65447535))) (.spC (.lf 85280670 87102399) (.lf 85280670 87102399))) (.spT (.spC (.spT (.lf 59304381 59304381) (.lf 63939315 65205096)) (.spT (.lf 59063104 59063104) (.lf 63690281 64924933))) (.spC (.lf 84617007 86400099) (.lf 84617007 86400099)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩) (by decide +kernel) c4_B0b_sub_112_p0 c4_B0b_sub_112_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩) (by decide +kernel) c4_B0b_sub_112_p2 c4_B0b_sub_112_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩) (by decide +kernel) c4_B0b_sub_112_p4 c4_B0b_sub_112_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩) (by decide +kernel) c4_B0b_sub_112_p6 c4_B0b_sub_112_p7)))

private theorem c4_B0b_sub_113_p0 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 58829096 58829096) (.lf 63460225 64667589)) (.spT (.lf 58602097 58602097) (.lf 63213058 64451318))) (.spC (.lf 83982982 85765572) (.lf 83982982 85765572))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_113_p1 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 58381858 58381858) (.lf 62966312 64175636)) (.spT (.lf 58168141 58168141) (.lf 62751514 63960839))) (.spC (.lf 83410557 85191187) (.lf 83410557 85191187))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_113_p2 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57960720 57960720) (.lf 62537498 63748630)) (.spT (.lf 57759379 57759379) (.lf 62324060 63535191))) (.spC (.lf 82882906 84661728) (.lf 82882906 84661728))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_113_p3 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57563913 57563913) (.lf 62111586 63324513)) (.spT (.lf 57374124 57374124) (.lf 61899497 63112424))) (.spC (.lf 82358586 84135612) (.lf 82358586 84135612))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_113_p4 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57189826 57189826) (.lf 61719648 62934219)) (.spT (.lf 57010839 57010839) (.lf 61508796 62723366))) (.spC (.lf 81878826 83654210) (.lf 81878826 83654210))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_113_p5 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56836990 56836990) (.lf 61369003 62585211)) (.spT (.lf 56668117 56668117) (.lf 61159858 62376067))) (.spC (.lf 81400469 83174215) (.lf 81400469 83174215))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_113_p6 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56504061 56504061) (.lf 60981227 62198926)) (.spT (.lf 56344673 56344673) (.lf 60832637 62050337))) (.spC (.lf 80964955 82737209) (.lf 80964955 82737209))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_113_p7 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56189808 56189808) (.lf 60654488 61873674)) (.spT (.lf 56039328 56039328) (.lf 60506695 61725880))) (.spC (.lf 80531144 82301912) (.lf 80531144 82301912))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_113 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 58829096 58829096) (.lf 63460225 64667589)) (.spT (.lf 58602097 58602097) (.lf 63213058 64451318))) (.spC (.lf 83982982 85765572) (.lf 83982982 85765572))) (.spT (.spC (.spT (.lf 58381858 58381858) (.lf 62966312 64175636)) (.spT (.lf 58168141 58168141) (.lf 62751514 63960839))) (.spC (.lf 83410557 85191187) (.lf 83410557 85191187)))) (.spC (.spT (.spC (.spT (.lf 57960720 57960720) (.lf 62537498 63748630)) (.spT (.lf 57759379 57759379) (.lf 62324060 63535191))) (.spC (.lf 82882906 84661728) (.lf 82882906 84661728))) (.spT (.spC (.spT (.lf 57563913 57563913) (.lf 62111586 63324513)) (.spT (.lf 57374124 57374124) (.lf 61899497 63112424))) (.spC (.lf 82358586 84135612) (.lf 82358586 84135612))))) (.spC (.spC (.spT (.spC (.spT (.lf 57189826 57189826) (.lf 61719648 62934219)) (.spT (.lf 57010839 57010839) (.lf 61508796 62723366))) (.spC (.lf 81878826 83654210) (.lf 81878826 83654210))) (.spT (.spC (.spT (.lf 56836990 56836990) (.lf 61369003 62585211)) (.spT (.lf 56668117 56668117) (.lf 61159858 62376067))) (.spC (.lf 81400469 83174215) (.lf 81400469 83174215)))) (.spC (.spT (.spC (.spT (.lf 56504061 56504061) (.lf 60981227 62198926)) (.spT (.lf 56344673 56344673) (.lf 60832637 62050337))) (.spC (.lf 80964955 82737209) (.lf 80964955 82737209))) (.spT (.spC (.spT (.lf 56189808 56189808) (.lf 60654488 61873674)) (.spT (.lf 56039328 56039328) (.lf 60506695 61725880))) (.spC (.lf 80531144 82301912) (.lf 80531144 82301912)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩) (by decide +kernel) c4_B0b_sub_113_p0 c4_B0b_sub_113_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩) (by decide +kernel) c4_B0b_sub_113_p2 c4_B0b_sub_113_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩) (by decide +kernel) c4_B0b_sub_113_p4 c4_B0b_sub_113_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩) (by decide +kernel) c4_B0b_sub_113_p6 c4_B0b_sub_113_p7)))

private theorem c4_B0b_sub_114_p0 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 55893101 55893101) (.lf 60348087 61568487)) (.spT (.lf 55750998 55750998) (.lf 60200609 61421008))) (.spC (.lf 80176668 81946223) (.lf 80176668 81946223))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_114_p1 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 55612899 55612899) (.lf 60053993 61275731)) (.spT (.lf 55478686 55478686) (.lf 59907234 61128971))) (.spC (.lf 80059183 81827399) (.lf 80059183 81827399))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_114_p2 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 55348247 55348247) (.lf 59780975 61003910)) (.spT (.lf 55221473 55221473) (.lf 59635523 60858457))) (.spC (.lf 79708498 81475518) (.lf 79708498 81475518))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_114_p3 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 55098261 55098261) (.lf 59518934 60742929)) (.spT (.lf 54978510 54978510) (.lf 59374048 60598043))) (.spC (.lf 79397744 81163703) (.lf 79397744 81163703))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_114_p4 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 54862125 54862125) (.lf 59258689 60488682)) (.spT (.lf 54749012 54749012) (.lf 59143232 60373224))) (.spC (.lf 79089085 80887799) (.lf 79089085 80887799))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_114_p5 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 54639083 54639083) (.lf 59027774 60258785)) (.spT (.lf 54532252 54532252) (.lf 58912710 60143721))) (.spC (.lf 78819288 80617081) (.lf 78819288 80617081))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_114_p6 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 54428436 54428436) (.lf 58797645 60058340)) (.spT (.lf 54327555 54327555) (.lf 58711642 59972337))) (.spC (.lf 78550278 80347153) (.lf 78550278 80347153))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_114_p7 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 54229533 54229533) (.lf 58597068 59858678)) (.spT (.lf 54134296 54134296) (.lf 58482788 59744398))) (.spC (.lf 78282319 80078280) (.lf 78282319 80078280))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_114_p8 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 54041772 54041772) (.lf 58370723 59609184)) (.spT (.lf 53951892 53951892) (.lf 58313776 59580711))) (.spC (.lf 78017974 79845929) (.lf 78017974 79845929))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_114_p9 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 53864590 53864590) (.lf 58199951 59462758)) (.spT (.lf 53779801 53779801) (.lf 58114739 59377545))) (.spC (.lf 77827686 79621740) (.lf 77827686 79621740))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_114_p10 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 53697464 53697464) (.lf 58029692 59298206)) (.spT (.lf 53617517 53617517) (.lf 57944729 59213243))) (.spC (.lf 77600008 79426536) (.lf 77600008 79426536))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_114_p11 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 53539905 53539905) (.lf 57859973 59129202)) (.spT (.lf 53464569 53464569) (.lf 57775218 59044446))) (.spC (.lf 77410832 79236714) (.lf 77410832 79236714))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_114_p12 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 53391456 53391456) (.lf 57719563 58989644)) (.spT (.lf 53320515 53320515) (.lf 57635054 58905135))) (.spC (.lf 77185289 79010401) (.lf 77185289 79010401))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_114_p13 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 53251693 53251693) (.lf 57578825 58849474)) (.spT (.lf 53184942 53184942) (.lf 57494481 58765131))) (.spC (.lf 77034683 78859282) (.lf 77034683 78859282))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_114_p14 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 53120215 53120215) (.lf 57438416 58737757)) (.spT (.lf 53057465 53057465) (.lf 57354236 58653578))) (.spC (.lf 76884371 78708521) (.lf 76884371 78708521))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_114_p15 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 52996648 52996648) (.lf 57298322 58603081)) (.spT (.lf 52937721 52937721) (.lf 57214348 58491115))) (.spC (.lf 76696849 78553127) (.lf 76696849 78553127))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_114 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 55893101 55893101) (.lf 60348087 61568487)) (.spT (.lf 55750998 55750998) (.lf 60200609 61421008))) (.spC (.lf 80176668 81946223) (.lf 80176668 81946223))) (.spT (.spC (.spT (.lf 55612899 55612899) (.lf 60053993 61275731)) (.spT (.lf 55478686 55478686) (.lf 59907234 61128971))) (.spC (.lf 80059183 81827399) (.lf 80059183 81827399)))) (.spC (.spT (.spC (.spT (.lf 55348247 55348247) (.lf 59780975 61003910)) (.spT (.lf 55221473 55221473) (.lf 59635523 60858457))) (.spC (.lf 79708498 81475518) (.lf 79708498 81475518))) (.spT (.spC (.spT (.lf 55098261 55098261) (.lf 59518934 60742929)) (.spT (.lf 54978510 54978510) (.lf 59374048 60598043))) (.spC (.lf 79397744 81163703) (.lf 79397744 81163703))))) (.spC (.spC (.spT (.spC (.spT (.lf 54862125 54862125) (.lf 59258689 60488682)) (.spT (.lf 54749012 54749012) (.lf 59143232 60373224))) (.spC (.lf 79089085 80887799) (.lf 79089085 80887799))) (.spT (.spC (.spT (.lf 54639083 54639083) (.lf 59027774 60258785)) (.spT (.lf 54532252 54532252) (.lf 58912710 60143721))) (.spC (.lf 78819288 80617081) (.lf 78819288 80617081)))) (.spC (.spT (.spC (.spT (.lf 54428436 54428436) (.lf 58797645 60058340)) (.spT (.lf 54327555 54327555) (.lf 58711642 59972337))) (.spC (.lf 78550278 80347153) (.lf 78550278 80347153))) (.spT (.spC (.spT (.lf 54229533 54229533) (.lf 58597068 59858678)) (.spT (.lf 54134296 54134296) (.lf 58482788 59744398))) (.spC (.lf 78282319 80078280) (.lf 78282319 80078280)))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 54041772 54041772) (.lf 58370723 59609184)) (.spT (.lf 53951892 53951892) (.lf 58313776 59580711))) (.spC (.lf 78017974 79845929) (.lf 78017974 79845929))) (.spT (.spC (.spT (.lf 53864590 53864590) (.lf 58199951 59462758)) (.spT (.lf 53779801 53779801) (.lf 58114739 59377545))) (.spC (.lf 77827686 79621740) (.lf 77827686 79621740)))) (.spC (.spT (.spC (.spT (.lf 53697464 53697464) (.lf 58029692 59298206)) (.spT (.lf 53617517 53617517) (.lf 57944729 59213243))) (.spC (.lf 77600008 79426536) (.lf 77600008 79426536))) (.spT (.spC (.spT (.lf 53539905 53539905) (.lf 57859973 59129202)) (.spT (.lf 53464569 53464569) (.lf 57775218 59044446))) (.spC (.lf 77410832 79236714) (.lf 77410832 79236714))))) (.spC (.spC (.spT (.spC (.spT (.lf 53391456 53391456) (.lf 57719563 58989644)) (.spT (.lf 53320515 53320515) (.lf 57635054 58905135))) (.spC (.lf 77185289 79010401) (.lf 77185289 79010401))) (.spT (.spC (.spT (.lf 53251693 53251693) (.lf 57578825 58849474)) (.spT (.lf 53184942 53184942) (.lf 57494481 58765131))) (.spC (.lf 77034683 78859282) (.lf 77034683 78859282)))) (.spC (.spT (.spC (.spT (.lf 53120215 53120215) (.lf 57438416 58737757)) (.spT (.lf 53057465 53057465) (.lf 57354236 58653578))) (.spC (.lf 76884371 78708521) (.lf 76884371 78708521))) (.spT (.spC (.spT (.lf 52996648 52996648) (.lf 57298322 58603081)) (.spT (.lf 52937721 52937721) (.lf 57214348 58491115))) (.spC (.lf 76696849 78553127) (.lf 76696849 78553127))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩) (by decide +kernel) c4_B0b_sub_114_p0 c4_B0b_sub_114_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩) (by decide +kernel) c4_B0b_sub_114_p2 c4_B0b_sub_114_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩) (by decide +kernel) c4_B0b_sub_114_p4 c4_B0b_sub_114_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩) (by decide +kernel) c4_B0b_sub_114_p6 c4_B0b_sub_114_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩) (by decide +kernel) c4_B0b_sub_114_p8 c4_B0b_sub_114_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩) (by decide +kernel) c4_B0b_sub_114_p10 c4_B0b_sub_114_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩) (by decide +kernel) c4_B0b_sub_114_p12 c4_B0b_sub_114_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩) (by decide +kernel) c4_B0b_sub_114_p14 c4_B0b_sub_114_p15))))

private theorem c4_B0b_sub_115_p0 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 113057557 113057557) (.lf 135110397 135110397)) (.spT (.lf 111913315 111913315) (.lf 133783974 133783974))) (.spC (.spT (.lf 157163238 157163238) (.lf 165065070 171385087)) (.spT (.lf 155654632 155654632) (.lf 163700896 169780176)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_115_p1 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 110847321 110847321) (.lf 132549197 132549197)) (.spT (.lf 109853069 109853069) (.lf 131398445 131398445))) (.spC (.spT (.lf 154251073 154251073) (.lf 162186025 168163596)) (.spT (.lf 152943821 152943821) (.lf 160764726 166584375)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_115_p2 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 108924764 108924764) (.lf 130324925 130324925)) (.spT (.lf 108057222 108057222) (.lf 129322561 129322561))) (.spC (.spT (.lf 151725085 151725085) (.lf 159600858 165245206)) (.spT (.lf 150587901 150587901) (.lf 158360035 164004383)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_115_p3 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 107245791 107245791) (.lf 128385905 128385905)) (.spT (.lf 106486289 106486289) (.lf 127510054 127510054))) (.spC (.spT (.lf 149526019 149526019) (.lf 157359230 162795844)) (.spT (.lf 148533819 148533819) (.lf 156364738 161724852)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_115_p4 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 105774940 105774940) (.lf 126690586 126690586)) (.spT (.lf 105108332 105108332) (.lf 125923502 125923502))) (.spC (.spT (.lf 147606232 147606232) (.lf 155410960 160669478)) (.spT (.lf 146738672 146738672) (.lf 154577860 159684905)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_115_p5 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 104483369 104483369) (.lf 125205176 125205176)) (.spT (.lf 103897239 103897239) (.lf 124532314 124532314))) (.spC (.spT (.lf 145926983 145926983) (.lf 153749181 158715061)) (.spT (.lf 145167388 145167388) (.lf 152999185 157965065)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_115_p6 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 103347380 103347380) (.lf 123901914 123901914)) (.spT (.lf 102831454 102831454) (.lf 123311238 123311238))) (.spC (.spT (.lf 144456447 144456447) (.lf 152262200 157159324)) (.spT (.lf 143791021 143791021) (.lf 151593732 156416582)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_115_p7 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 102347323 102347323) (.lf 122757780 122757780)) (.spT (.lf 101893026 101893026) (.lf 122239247 122239247))) (.spC (.spT (.lf 143168238 143168238) (.lf 151002789 155688202)) (.spT (.lf 142585468 142585468) (.lf 150487421 155025586)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_115 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 113057557 113057557) (.lf 135110397 135110397)) (.spT (.lf 111913315 111913315) (.lf 133783974 133783974))) (.spC (.spT (.lf 157163238 157163238) (.lf 165065070 171385087)) (.spT (.lf 155654632 155654632) (.lf 163700896 169780176)))) (.spT (.spC (.spT (.lf 110847321 110847321) (.lf 132549197 132549197)) (.spT (.lf 109853069 109853069) (.lf 131398445 131398445))) (.spC (.spT (.lf 154251073 154251073) (.lf 162186025 168163596)) (.spT (.lf 152943821 152943821) (.lf 160764726 166584375))))) (.spC (.spT (.spC (.spT (.lf 108924764 108924764) (.lf 130324925 130324925)) (.spT (.lf 108057222 108057222) (.lf 129322561 129322561))) (.spC (.spT (.lf 151725085 151725085) (.lf 159600858 165245206)) (.spT (.lf 150587901 150587901) (.lf 158360035 164004383)))) (.spT (.spC (.spT (.lf 107245791 107245791) (.lf 128385905 128385905)) (.spT (.lf 106486289 106486289) (.lf 127510054 127510054))) (.spC (.spT (.lf 149526019 149526019) (.lf 157359230 162795844)) (.spT (.lf 148533819 148533819) (.lf 156364738 161724852)))))) (.spC (.spC (.spT (.spC (.spT (.lf 105774940 105774940) (.lf 126690586 126690586)) (.spT (.lf 105108332 105108332) (.lf 125923502 125923502))) (.spC (.spT (.lf 147606232 147606232) (.lf 155410960 160669478)) (.spT (.lf 146738672 146738672) (.lf 154577860 159684905)))) (.spT (.spC (.spT (.lf 104483369 104483369) (.lf 125205176 125205176)) (.spT (.lf 103897239 103897239) (.lf 124532314 124532314))) (.spC (.spT (.lf 145926983 145926983) (.lf 153749181 158715061)) (.spT (.lf 145167388 145167388) (.lf 152999185 157965065))))) (.spC (.spT (.spC (.spT (.lf 103347380 103347380) (.lf 123901914 123901914)) (.spT (.lf 102831454 102831454) (.lf 123311238 123311238))) (.spC (.spT (.lf 144456447 144456447) (.lf 152262200 157159324)) (.spT (.lf 143791021 143791021) (.lf 151593732 156416582)))) (.spT (.spC (.spT (.lf 102347323 102347323) (.lf 122757780 122757780)) (.spT (.lf 101893026 101893026) (.lf 122239247 122239247))) (.spC (.spT (.lf 143168238 143168238) (.lf 151002789 155688202)) (.spT (.lf 142585468 142585468) (.lf 150487421 155025586))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩) (by decide +kernel) c4_B0b_sub_115_p0 c4_B0b_sub_115_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩) (by decide +kernel) c4_B0b_sub_115_p2 c4_B0b_sub_115_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩) (by decide +kernel) c4_B0b_sub_115_p4 c4_B0b_sub_115_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩) (by decide +kernel) c4_B0b_sub_115_p6 c4_B0b_sub_115_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 63727338 63727338) (.lf 68535003 69991481)) (.spT (.lf 63534057 63534057) (.lf 68334510 69757573))) (.spT (.lf 63250338 63250338) (.lf 68034943 69458006))) (.spC (.lf 89847698 92175920) (.lf 89847698 92175920))) (.spT (.spC (.spT (.lf 62883242 62883242) (.lf 67637976 69034064)) (.spT (.lf 62528430 62528430) (.lf 67308356 68704444))) (.spC (.lf 88888159 91134696) (.lf 88888159 91134696)))) (.spC (.spT (.spC (.spT (.lf 62185375 62185375) (.lf 66894033 68292805)) (.spT (.lf 61853578 61853578) (.lf 66633237 67966811))) (.spC (.lf 88109831 90351754) (.lf 88109831 90351754))) (.spT (.spC (.spT (.lf 61532571 61532571) (.lf 66265049 67591985)) (.spT (.lf 61221910 61221910) (.lf 65941805 67236416))) (.spC (.lf 87168853 89329788) (.lf 87168853 89329788))))) (.spC (.spC (.spT (.spC (.spT (.lf 60921174 60921174) (.lf 65666885 66945989)) (.spT (.lf 60629968 60629968) (.lf 65347183 66626287))) (.spC (.lf 86409268 88346190) (.lf 86409268 88346190))) (.spT (.spC (.spT (.lf 60347915 60347915) (.lf 65070854 66300011)) (.spT (.lf 60074659 60074659) (.lf 64754669 66015444))) (.spC (.lf 85947106 87807483) (.lf 85947106 87807483)))) (.spC (.spT (.spC (.spT (.lf 59809862 59809862) (.lf 64492922 65730537)) (.spT (.lf 59553204 59553204) (.lf 64209920 65447535))) (.spC (.lf 85280670 87102399) (.lf 85280670 87102399))) (.spT (.spC (.spT (.lf 59304381 59304381) (.lf 63939315 65205096)) (.spT (.lf 59063104 59063104) (.lf 63690281 64924933))) (.spC (.lf 84617007 86400099) (.lf 84617007 86400099)))))) = true) ∧
    (evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 58829096 58829096) (.lf 63460225 64667589)) (.spT (.lf 58602097 58602097) (.lf 63213058 64451318))) (.spC (.lf 83982982 85765572) (.lf 83982982 85765572))) (.spT (.spC (.spT (.lf 58381858 58381858) (.lf 62966312 64175636)) (.spT (.lf 58168141 58168141) (.lf 62751514 63960839))) (.spC (.lf 83410557 85191187) (.lf 83410557 85191187)))) (.spC (.spT (.spC (.spT (.lf 57960720 57960720) (.lf 62537498 63748630)) (.spT (.lf 57759379 57759379) (.lf 62324060 63535191))) (.spC (.lf 82882906 84661728) (.lf 82882906 84661728))) (.spT (.spC (.spT (.lf 57563913 57563913) (.lf 62111586 63324513)) (.spT (.lf 57374124 57374124) (.lf 61899497 63112424))) (.spC (.lf 82358586 84135612) (.lf 82358586 84135612))))) (.spC (.spC (.spT (.spC (.spT (.lf 57189826 57189826) (.lf 61719648 62934219)) (.spT (.lf 57010839 57010839) (.lf 61508796 62723366))) (.spC (.lf 81878826 83654210) (.lf 81878826 83654210))) (.spT (.spC (.spT (.lf 56836990 56836990) (.lf 61369003 62585211)) (.spT (.lf 56668117 56668117) (.lf 61159858 62376067))) (.spC (.lf 81400469 83174215) (.lf 81400469 83174215)))) (.spC (.spT (.spC (.spT (.lf 56504061 56504061) (.lf 60981227 62198926)) (.spT (.lf 56344673 56344673) (.lf 60832637 62050337))) (.spC (.lf 80964955 82737209) (.lf 80964955 82737209))) (.spT (.spC (.spT (.lf 56189808 56189808) (.lf 60654488 61873674)) (.spT (.lf 56039328 56039328) (.lf 60506695 61725880))) (.spC (.lf 80531144 82301912) (.lf 80531144 82301912)))))) = true) ∧
    (evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 55893101 55893101) (.lf 60348087 61568487)) (.spT (.lf 55750998 55750998) (.lf 60200609 61421008))) (.spC (.lf 80176668 81946223) (.lf 80176668 81946223))) (.spT (.spC (.spT (.lf 55612899 55612899) (.lf 60053993 61275731)) (.spT (.lf 55478686 55478686) (.lf 59907234 61128971))) (.spC (.lf 80059183 81827399) (.lf 80059183 81827399)))) (.spC (.spT (.spC (.spT (.lf 55348247 55348247) (.lf 59780975 61003910)) (.spT (.lf 55221473 55221473) (.lf 59635523 60858457))) (.spC (.lf 79708498 81475518) (.lf 79708498 81475518))) (.spT (.spC (.spT (.lf 55098261 55098261) (.lf 59518934 60742929)) (.spT (.lf 54978510 54978510) (.lf 59374048 60598043))) (.spC (.lf 79397744 81163703) (.lf 79397744 81163703))))) (.spC (.spC (.spT (.spC (.spT (.lf 54862125 54862125) (.lf 59258689 60488682)) (.spT (.lf 54749012 54749012) (.lf 59143232 60373224))) (.spC (.lf 79089085 80887799) (.lf 79089085 80887799))) (.spT (.spC (.spT (.lf 54639083 54639083) (.lf 59027774 60258785)) (.spT (.lf 54532252 54532252) (.lf 58912710 60143721))) (.spC (.lf 78819288 80617081) (.lf 78819288 80617081)))) (.spC (.spT (.spC (.spT (.lf 54428436 54428436) (.lf 58797645 60058340)) (.spT (.lf 54327555 54327555) (.lf 58711642 59972337))) (.spC (.lf 78550278 80347153) (.lf 78550278 80347153))) (.spT (.spC (.spT (.lf 54229533 54229533) (.lf 58597068 59858678)) (.spT (.lf 54134296 54134296) (.lf 58482788 59744398))) (.spC (.lf 78282319 80078280) (.lf 78282319 80078280)))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 54041772 54041772) (.lf 58370723 59609184)) (.spT (.lf 53951892 53951892) (.lf 58313776 59580711))) (.spC (.lf 78017974 79845929) (.lf 78017974 79845929))) (.spT (.spC (.spT (.lf 53864590 53864590) (.lf 58199951 59462758)) (.spT (.lf 53779801 53779801) (.lf 58114739 59377545))) (.spC (.lf 77827686 79621740) (.lf 77827686 79621740)))) (.spC (.spT (.spC (.spT (.lf 53697464 53697464) (.lf 58029692 59298206)) (.spT (.lf 53617517 53617517) (.lf 57944729 59213243))) (.spC (.lf 77600008 79426536) (.lf 77600008 79426536))) (.spT (.spC (.spT (.lf 53539905 53539905) (.lf 57859973 59129202)) (.spT (.lf 53464569 53464569) (.lf 57775218 59044446))) (.spC (.lf 77410832 79236714) (.lf 77410832 79236714))))) (.spC (.spC (.spT (.spC (.spT (.lf 53391456 53391456) (.lf 57719563 58989644)) (.spT (.lf 53320515 53320515) (.lf 57635054 58905135))) (.spC (.lf 77185289 79010401) (.lf 77185289 79010401))) (.spT (.spC (.spT (.lf 53251693 53251693) (.lf 57578825 58849474)) (.spT (.lf 53184942 53184942) (.lf 57494481 58765131))) (.spC (.lf 77034683 78859282) (.lf 77034683 78859282)))) (.spC (.spT (.spC (.spT (.lf 53120215 53120215) (.lf 57438416 58737757)) (.spT (.lf 53057465 53057465) (.lf 57354236 58653578))) (.spC (.lf 76884371 78708521) (.lf 76884371 78708521))) (.spT (.spC (.spT (.lf 52996648 52996648) (.lf 57298322 58603081)) (.spT (.lf 52937721 52937721) (.lf 57214348 58491115))) (.spC (.lf 76696849 78553127) (.lf 76696849 78553127))))))) = true) ∧
    (evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 113057557 113057557) (.lf 135110397 135110397)) (.spT (.lf 111913315 111913315) (.lf 133783974 133783974))) (.spC (.spT (.lf 157163238 157163238) (.lf 165065070 171385087)) (.spT (.lf 155654632 155654632) (.lf 163700896 169780176)))) (.spT (.spC (.spT (.lf 110847321 110847321) (.lf 132549197 132549197)) (.spT (.lf 109853069 109853069) (.lf 131398445 131398445))) (.spC (.spT (.lf 154251073 154251073) (.lf 162186025 168163596)) (.spT (.lf 152943821 152943821) (.lf 160764726 166584375))))) (.spC (.spT (.spC (.spT (.lf 108924764 108924764) (.lf 130324925 130324925)) (.spT (.lf 108057222 108057222) (.lf 129322561 129322561))) (.spC (.spT (.lf 151725085 151725085) (.lf 159600858 165245206)) (.spT (.lf 150587901 150587901) (.lf 158360035 164004383)))) (.spT (.spC (.spT (.lf 107245791 107245791) (.lf 128385905 128385905)) (.spT (.lf 106486289 106486289) (.lf 127510054 127510054))) (.spC (.spT (.lf 149526019 149526019) (.lf 157359230 162795844)) (.spT (.lf 148533819 148533819) (.lf 156364738 161724852)))))) (.spC (.spC (.spT (.spC (.spT (.lf 105774940 105774940) (.lf 126690586 126690586)) (.spT (.lf 105108332 105108332) (.lf 125923502 125923502))) (.spC (.spT (.lf 147606232 147606232) (.lf 155410960 160669478)) (.spT (.lf 146738672 146738672) (.lf 154577860 159684905)))) (.spT (.spC (.spT (.lf 104483369 104483369) (.lf 125205176 125205176)) (.spT (.lf 103897239 103897239) (.lf 124532314 124532314))) (.spC (.spT (.lf 145926983 145926983) (.lf 153749181 158715061)) (.spT (.lf 145167388 145167388) (.lf 152999185 157965065))))) (.spC (.spT (.spC (.spT (.lf 103347380 103347380) (.lf 123901914 123901914)) (.spT (.lf 102831454 102831454) (.lf 123311238 123311238))) (.spC (.spT (.lf 144456447 144456447) (.lf 152262200 157159324)) (.spT (.lf 143791021 143791021) (.lf 151593732 156416582)))) (.spT (.spC (.spT (.lf 102347323 102347323) (.lf 122757780 122757780)) (.spT (.lf 101893026 101893026) (.lf 122239247 122239247))) (.spC (.spT (.lf 143168238 143168238) (.lf 151002789 155688202)) (.spT (.lf 142585468 142585468) (.lf 150487421 155025586))))))) = true) :=
  ⟨c4_B0b_sub_112, c4_B0b_sub_113, c4_B0b_sub_114, c4_B0b_sub_115⟩

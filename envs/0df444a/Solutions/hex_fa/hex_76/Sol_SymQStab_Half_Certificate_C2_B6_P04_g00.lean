-- Prove2me | solution 1 for SymQStab.Half.Certificate.C2_B6_P04_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:53:15.227429+00:00
-- url     : https://prove2.me/submissions/fa56f387-60de-4139-a4fa-f263fdfe12c1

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
import Definitions.hex_82.hex_1a.Def_YuHalf_Cert_Data_C2_B6_Base

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval
open YuHalf.Cert.Data

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval

theorem c2_B6_sub_77 :
    evalC2Tree fn4a_B6 ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423276991058302336739858385469440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423209013294865097938203124760051, 0, true⟩ ⟨6277101735386680763835789423209250979352640731215905391903, 0, true⟩
      (.spX (.spX (.spX (.spX (.spX (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0))))) (.spX (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.lf 0))))) (.spX (.spX (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spX (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))))) (.spX (.spX (.spX (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spX (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))))) (.spX (.spX (.spX (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spX (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))))) (.spX (.spX (.spX (.spX (.lf 0) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spX (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))) (.spX (.spX (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.spY (.lf 0) (.lf 0)))) (.spY (.lf 0) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))) (.spX (.spY (.lf 0) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.spX (.lf 0) (.lf 0))))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))))))))) = true := by
  decide +kernel

theorem c2_B6_sub_78 :
    evalC2Tree fn4a_B6 ⟨6277101735386680763835789423276991058302336739858385469440, 0, true⟩ ⟨6277101735386680763835789423284418698538049021507780214784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423209250979352640731215905391903, 0, true⟩
      (.spX (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spX (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spX (.spX (.lf 0) (.lf 0)) (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))))) = true := by
  decide +kernel

theorem c2_B6_sub_79 :
    evalC2Tree fn4a_B6 ⟨6277101735386680763835789423284418698538049021507780214784, 0, true⟩ ⟨6277101735386680763835789423285734009829789738049860534272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423209250979352640731215905391903, 0, true⟩
      (.spX (.spX (.lf 0) (.lf 0)) (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) = true := by
  decide +kernel

theorem c2_B6_sub_80 :
    evalC2Tree fn4b_B6 ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423209250979352640731215905391903, 0, true⟩
      (.spY (.spY (.spY (.spY (.spY (.spY (.spY (.spX (.spZ (.spZ (.spY (.spX (.lf 2) (.spX (.lf 2) (.spY (.lf 2) (.lf 2)))) (.lf 2)) (.spY (.spX (.lf 2) (.spX (.lf 2) (.spY (.lf 2) (.lf 2)))) (.lf 2))) (.spZ (.spY (.spX (.lf 2) (.spX (.lf 2) (.spY (.lf 2) (.lf 2)))) (.lf 2)) (.spY (.spX (.lf 2) (.spX (.lf 2) (.spY (.lf 2) (.lf 2)))) (.lf 2)))) (.spY (.spX (.spY (.spX (.lf 2) (.spY (.lf 1) (.lf 2))) (.lf 2)) (.spY (.lf 1) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 1) (.lf 2))))) (.spX (.spX (.lf 2) (.lf 2)) (.spY (.spX (.lf 2) (.lf 2)) (.lf 2))))) (.spZ (.spX (.lf 2) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2)))) (.spX (.lf 2) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2)))))) (.spZ (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)) (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)))) (.spY (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 2))) (.spY (.spY (.lf 2) (.lf 2)) (.lf 2))) (.spY (.spY (.lf 2) (.lf 2)) (.lf 2))) (.spY (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2)))) (.spY (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2)))) = true := by
  decide +kernel

theorem c2_B6_sub_81 :
    evalC2Tree fn4b_B6 ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423266932795483143025124830085120, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423209250979352640731215905391903, 0, true⟩
      (.spY (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.spY (.lf 2) (.lf 2)))) = true := by
  decide +kernel

theorem c2_B6_sub_82 :
    evalC2Tree fn4b_B6 ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423266932795483143025124830085120, 0, true⟩ ⟨6277101735386680763835789423276758944544970731056841883648, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423209250979352640731215905391903, 0, true⟩
      (.spY (.spY (.lf 2) (.lf 2)) (.spY (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2)))) = true := by
  decide +kernel

theorem c2_B6_sub_83 :
    evalC2Tree fn4b_B6 ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423276758944544970731056841883648, 0, true⟩ ⟨6277101735386680763835789423281672019075884584022847782912, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423209250979352640731215905391903, 0, true⟩
      (.spY (.spY (.lf 2) (.spY (.lf 2) (.lf 2))) (.spY (.spY (.lf 2) (.lf 2)) (.spY (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2)))))) = true := by
  decide +kernel

theorem c2_B6_sub_84 :
    evalC2Tree fn4b_B6 ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423281672019075884584022847782912, 0, true⟩ ⟨6277101735386680763835789423284128556341341510505850732544, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423209250979352640731215905391903, 0, true⟩
      (.spY (.spY (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.spZ (.spY (.spX (.lf 2) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.lf 2) (.lf 2)))) (.spY (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)))) (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.spX (.lf 2) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))))) = true := by
  decide +kernel

theorem c2_B6_sub_85 :
    evalC2Tree fn4b_B6 ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423284128556341341510505850732544, 0, true⟩ ⟨6277101735386680763835789423284742690657705742126601469952, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423209250979352640731215905391903, 0, true⟩
      (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)))) (.spY (.lf 3) (.lf 3))) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.spZ (.spY (.lf 3) (.lf 3)) (.lf 3)))) (.spY (.spX (.spZ (.spY (.lf 2) (.spX (.lf 2) (.lf 3))) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)))) (.lf 3)))) = true := by
  decide +kernel

theorem c2_B6_sub_86 :
    evalC2Tree fn4b_B6 ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423284742690657705742126601469952, 0, true⟩ ⟨6277101735386680763835789423285356824974069973747352207360, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423209013294865097938203124760051, 0, true⟩
      (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.lf 2) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.spZ (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.spY (.lf 3) (.lf 3))) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.spZ (.lf 3) (.lf 3)))) (.spY (.spX (.spZ (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3))) (.spY (.lf 2) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)))) (.lf 3)))) (.spZ (.spZ (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3))))) = true := by
  decide +kernel

theorem c2_B6_sub_87 :
    evalC2Tree fn4b_B6 ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423284742690657705742126601469952, 0, true⟩ ⟨6277101735386680763835789423285356824974069973747352207360, 0, true⟩ ⟨6277101735386680763835789423209013294865097938203124760051, 0, true⟩ ⟨6277101735386680763835789423209250979352640731215905391903, 0, true⟩
      (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.spY (.lf 3) (.lf 3))) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.spX (.lf 2) (.lf 2)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.spZ (.spY (.lf 3) (.lf 3)) (.lf 3)))) = true := by
  decide +kernel

theorem c2_B6_sub_88 :
    evalC2Tree fn4b_B6 ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423285356824974069973747352207360, 0, true⟩ ⟨6277101735386680763835789423285663892132252089557727576064, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423208894452621326541696734444125, 0, true⟩
      (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.lf 2) (.spX (.lf 2) (.lf 2)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.spZ (.spY (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.lf 2) (.spX (.lf 2) (.lf 2)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)))) (.lf 3)))) (.spZ (.spY (.lf 3) (.spY (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3))))) = true := by
  decide +kernel

theorem c2_B6_sub_89 :
    evalC2Tree fn4b_B6 ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423285356824974069973747352207360, 0, true⟩ ⟨6277101735386680763835789423285663892132252089557727576064, 0, true⟩ ⟨6277101735386680763835789423208894452621326541696734444125, 0, true⟩ ⟨6277101735386680763835789423209013294865097938203124760051, 0, true⟩
      (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.spY (.lf 3) (.lf 3))) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.spZ (.lf 3) (.lf 3)))) = true := by
  decide +kernel

theorem c2_B6_sub_90 :
    evalC2Tree fn4b_B6 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423285356824974069973747352207360, 0, true⟩ ⟨6277101735386680763835789423285663892132252089557727576064, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423209013294865097938203124760051, 0, true⟩
      (.spZ (.spZ (.spY (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.spY (.lf 3) (.lf 3)))) (.spY (.lf 3) (.spY (.lf 3) (.lf 3)))) (.spZ (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) = true := by
  decide +kernel

theorem c2_B6_sub_91 :
    evalC2Tree fn4b_B6 ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423285663892132252089557727576064, 0, true⟩ ⟨6277101735386680763835789423285817425711343147462915260416, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423208894452621326541696734444125, 0, true⟩
      (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.spY (.lf 3) (.lf 3))) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.spX (.lf 2) (.lf 2)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.spZ (.lf 3) (.lf 3)))) (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)))) (.spZ (.spZ (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3)))) = true := by
  decide +kernel

theorem c2_B6_sub_92 :
    evalC2Tree fn4b_B6 ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207743787354810780731215708160, 0, true⟩ ⟨6277101735386680763835789423285817425711343147462915260416, 0, true⟩ ⟨6277101735386680763835789423285970959290434205368102944768, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423208835031499440843443539286162, 0, true⟩
      (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.spZ (.lf 3) (.lf 3))) (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.spX (.lf 2) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)))) (.lf 3)))) (.spZ (.lf 3) (.lf 3)))) = true := by
  decide +kernel

theorem c2_B6_sub_93 :
    evalC2Tree fn4b_B6 ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207743787354810780731215708160, 0, true⟩ ⟨6277101735386680763835789423285817425711343147462915260416, 0, true⟩ ⟨6277101735386680763835789423285970959290434205368102944768, 0, true⟩ ⟨6277101735386680763835789423208835031499440843443539286162, 0, true⟩ ⟨6277101735386680763835789423208894452621326541696734444125, 0, true⟩
      (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.spY (.lf 3) (.lf 3)))) = true := by
  decide +kernel

theorem c2_B6_sub_94 :
    evalC2Tree fn4b_B6 ⟨6277101735386680763835789423207743787354810780731215708160, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423285817425711343147462915260416, 0, true⟩ ⟨6277101735386680763835789423285970959290434205368102944768, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423208894452621326541696734444125, 0, true⟩
      (.spZ (.spZ (.spY (.lf 3) (.spY (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3))) (.spY (.spY (.lf 3) (.lf 3)) (.spZ (.lf 3) (.lf 3)))) = true := by
  decide +kernel

theorem c2_B6_sub_95 :
    evalC2Tree fn4b_B6 ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423285663892132252089557727576064, 0, true⟩ ⟨6277101735386680763835789423285970959290434205368102944768, 0, true⟩ ⟨6277101735386680763835789423208894452621326541696734444125, 0, true⟩ ⟨6277101735386680763835789423209013294865097938203124760051, 0, true⟩
      (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.lf 2) (.spX (.lf 2) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.spZ (.spY (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.lf 2) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)))) (.lf 3)))) (.spZ (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) = true := by
  decide +kernel

theorem c2_B6_sub_96 :
    evalC2Tree fn4b_B6 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423285663892132252089557727576064, 0, true⟩ ⟨6277101735386680763835789423285970959290434205368102944768, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423209013294865097938203124760051, 0, true⟩
      (.spZ (.spZ (.spZ (.spY (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.spY (.lf 3) (.lf 3)))) (.spY (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spY (.lf 3) (.lf 3)) (.spZ (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spZ (.spY (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spY (.lf 3) (.spY (.lf 3) (.lf 3))))) = true := by
  decide +kernel

theorem c2_B6_sub_97 :
    evalC2Tree fn4b_B6 ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423285356824974069973747352207360, 0, true⟩ ⟨6277101735386680763835789423285663892132252089557727576064, 0, true⟩ ⟨6277101735386680763835789423209013294865097938203124760051, 0, true⟩ ⟨6277101735386680763835789423209250979352640731215905391903, 0, true⟩
      (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)))) (.lf 3)))) (.spZ (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) = true := by
  decide +kernel

theorem c2_B6_sub_98 :
    evalC2Tree fn4b_B6 ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423285663892132252089557727576064, 0, true⟩ ⟨6277101735386680763835789423285970959290434205368102944768, 0, true⟩ ⟨6277101735386680763835789423209013294865097938203124760051, 0, true⟩ ⟨6277101735386680763835789423209250979352640731215905391903, 0, true⟩
      (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.spY (.lf 3) (.lf 3))) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.spX (.lf 2) (.lf 2)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.spZ (.lf 3) (.lf 3)))) (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)))) (.spZ (.spY (.spY (.lf 3) (.lf 3)) (.spZ (.lf 3) (.lf 3))) (.spY (.lf 3) (.spY (.lf 3) (.lf 3))))) = true := by
  decide +kernel

theorem c2_B6_sub_99 :
    evalC2Tree fn4b_B6 ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207743787354810780731215708160, 0, true⟩ ⟨6277101735386680763835789423285970959290434205368102944768, 0, true⟩ ⟨6277101735386680763835789423286047726079979734320696786944, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423208835031499440843443539286162, 0, true⟩
      (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)))) (.lf 3)))) (.spZ (.spY (.lf 3) (.lf 3)) (.lf 3))) = true := by
  decide +kernel

theorem c2_B6_sub_100 :
    evalC2Tree fn4b_B6 ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207743787354810780731215708160, 0, true⟩ ⟨6277101735386680763835789423286047726079979734320696786944, 0, true⟩ ⟨6277101735386680763835789423286124492869525263273290629120, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423208835031499440843443539286162, 0, true⟩
      (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)))) (.spZ (.spY (.lf 3) (.lf 3)) (.lf 3))) = true := by
  decide +kernel

theorem c2_B6_sub_101 :
    evalC2Tree fn4b_B6 ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207743787354810780731215708160, 0, true⟩ ⟨6277101735386680763835789423285970959290434205368102944768, 0, true⟩ ⟨6277101735386680763835789423286124492869525263273290629120, 0, true⟩ ⟨6277101735386680763835789423208835031499440843443539286162, 0, true⟩ ⟨6277101735386680763835789423208894452621326541696734444125, 0, true⟩
      (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 3))) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.lf 2) (.spX (.lf 2) (.lf 2)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.spZ (.lf 3) (.lf 3))) (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.spX (.lf 2) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 3))) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.spZ (.lf 3) (.lf 3)))) = true := by
  decide +kernel

theorem c2_B6_sub_102 :
    evalC2Tree fn4b_B6 ⟨6277101735386680763835789423207743787354810780731215708160, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423285970959290434205368102944768, 0, true⟩ ⟨6277101735386680763835789423286124492869525263273290629120, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423208894452621326541696734444125, 0, true⟩
      (.spZ (.spZ (.spY (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spY (.lf 3) (.spY (.lf 3) (.lf 3)))) (.spZ (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) = true := by
  decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC2Tree fn4a_B6 ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423276991058302336739858385469440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423209013294865097938203124760051, 0, true⟩ ⟨6277101735386680763835789423209250979352640731215905391903, 0, true⟩
      (.spX (.spX (.spX (.spX (.spX (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0))))) (.spX (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.lf 0))))) (.spX (.spX (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spX (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))))) (.spX (.spX (.spX (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spX (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))))) (.spX (.spX (.spX (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spX (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))))) (.spX (.spX (.spX (.spX (.lf 0) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spX (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))) (.spX (.spX (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.spY (.lf 0) (.lf 0)))) (.spY (.lf 0) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))) (.spX (.spY (.lf 0) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.spX (.lf 0) (.lf 0))))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))))))))) = true) ∧
    (evalC2Tree fn4a_B6 ⟨6277101735386680763835789423276991058302336739858385469440, 0, true⟩ ⟨6277101735386680763835789423284418698538049021507780214784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423209250979352640731215905391903, 0, true⟩
      (.spX (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spX (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spX (.spX (.lf 0) (.lf 0)) (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))))) = true) ∧
    (evalC2Tree fn4a_B6 ⟨6277101735386680763835789423284418698538049021507780214784, 0, true⟩ ⟨6277101735386680763835789423285734009829789738049860534272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423209250979352640731215905391903, 0, true⟩
      (.spX (.spX (.lf 0) (.lf 0)) (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) = true) ∧
    (evalC2Tree fn4b_B6 ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423209250979352640731215905391903, 0, true⟩
      (.spY (.spY (.spY (.spY (.spY (.spY (.spY (.spX (.spZ (.spZ (.spY (.spX (.lf 2) (.spX (.lf 2) (.spY (.lf 2) (.lf 2)))) (.lf 2)) (.spY (.spX (.lf 2) (.spX (.lf 2) (.spY (.lf 2) (.lf 2)))) (.lf 2))) (.spZ (.spY (.spX (.lf 2) (.spX (.lf 2) (.spY (.lf 2) (.lf 2)))) (.lf 2)) (.spY (.spX (.lf 2) (.spX (.lf 2) (.spY (.lf 2) (.lf 2)))) (.lf 2)))) (.spY (.spX (.spY (.spX (.lf 2) (.spY (.lf 1) (.lf 2))) (.lf 2)) (.spY (.lf 1) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 1) (.lf 2))))) (.spX (.spX (.lf 2) (.lf 2)) (.spY (.spX (.lf 2) (.lf 2)) (.lf 2))))) (.spZ (.spX (.lf 2) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2)))) (.spX (.lf 2) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2)))))) (.spZ (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)) (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)))) (.spY (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 2))) (.spY (.spY (.lf 2) (.lf 2)) (.lf 2))) (.spY (.spY (.lf 2) (.lf 2)) (.lf 2))) (.spY (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2)))) (.spY (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2)))) = true) ∧
    (evalC2Tree fn4b_B6 ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423266932795483143025124830085120, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423209250979352640731215905391903, 0, true⟩
      (.spY (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.spY (.lf 2) (.lf 2)))) = true) ∧
    (evalC2Tree fn4b_B6 ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423266932795483143025124830085120, 0, true⟩ ⟨6277101735386680763835789423276758944544970731056841883648, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423209250979352640731215905391903, 0, true⟩
      (.spY (.spY (.lf 2) (.lf 2)) (.spY (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2)))) = true) ∧
    (evalC2Tree fn4b_B6 ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423276758944544970731056841883648, 0, true⟩ ⟨6277101735386680763835789423281672019075884584022847782912, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423209250979352640731215905391903, 0, true⟩
      (.spY (.spY (.lf 2) (.spY (.lf 2) (.lf 2))) (.spY (.spY (.lf 2) (.lf 2)) (.spY (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2)))))) = true) ∧
    (evalC2Tree fn4b_B6 ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423281672019075884584022847782912, 0, true⟩ ⟨6277101735386680763835789423284128556341341510505850732544, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423209250979352640731215905391903, 0, true⟩
      (.spY (.spY (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.spZ (.spY (.spX (.lf 2) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.lf 2) (.lf 2)))) (.spY (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)))) (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.spX (.lf 2) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))))) = true) ∧
    (evalC2Tree fn4b_B6 ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423284128556341341510505850732544, 0, true⟩ ⟨6277101735386680763835789423284742690657705742126601469952, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423209250979352640731215905391903, 0, true⟩
      (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)))) (.spY (.lf 3) (.lf 3))) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.spZ (.spY (.lf 3) (.lf 3)) (.lf 3)))) (.spY (.spX (.spZ (.spY (.lf 2) (.spX (.lf 2) (.lf 3))) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)))) (.lf 3)))) = true) ∧
    (evalC2Tree fn4b_B6 ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423284742690657705742126601469952, 0, true⟩ ⟨6277101735386680763835789423285356824974069973747352207360, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423209013294865097938203124760051, 0, true⟩
      (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.lf 2) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.spZ (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.spY (.lf 3) (.lf 3))) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.spZ (.lf 3) (.lf 3)))) (.spY (.spX (.spZ (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3))) (.spY (.lf 2) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)))) (.lf 3)))) (.spZ (.spZ (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3))))) = true) ∧
    (evalC2Tree fn4b_B6 ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423284742690657705742126601469952, 0, true⟩ ⟨6277101735386680763835789423285356824974069973747352207360, 0, true⟩ ⟨6277101735386680763835789423209013294865097938203124760051, 0, true⟩ ⟨6277101735386680763835789423209250979352640731215905391903, 0, true⟩
      (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.spY (.lf 3) (.lf 3))) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.spX (.lf 2) (.lf 2)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.spZ (.spY (.lf 3) (.lf 3)) (.lf 3)))) = true) ∧
    (evalC2Tree fn4b_B6 ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423285356824974069973747352207360, 0, true⟩ ⟨6277101735386680763835789423285663892132252089557727576064, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423208894452621326541696734444125, 0, true⟩
      (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.lf 2) (.spX (.lf 2) (.lf 2)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.spZ (.spY (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.lf 2) (.spX (.lf 2) (.lf 2)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)))) (.lf 3)))) (.spZ (.spY (.lf 3) (.spY (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3))))) = true) ∧
    (evalC2Tree fn4b_B6 ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423285356824974069973747352207360, 0, true⟩ ⟨6277101735386680763835789423285663892132252089557727576064, 0, true⟩ ⟨6277101735386680763835789423208894452621326541696734444125, 0, true⟩ ⟨6277101735386680763835789423209013294865097938203124760051, 0, true⟩
      (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.spY (.lf 3) (.lf 3))) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.spZ (.lf 3) (.lf 3)))) = true) ∧
    (evalC2Tree fn4b_B6 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423285356824974069973747352207360, 0, true⟩ ⟨6277101735386680763835789423285663892132252089557727576064, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423209013294865097938203124760051, 0, true⟩
      (.spZ (.spZ (.spY (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.spY (.lf 3) (.lf 3)))) (.spY (.lf 3) (.spY (.lf 3) (.lf 3)))) (.spZ (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) = true) ∧
    (evalC2Tree fn4b_B6 ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423285663892132252089557727576064, 0, true⟩ ⟨6277101735386680763835789423285817425711343147462915260416, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423208894452621326541696734444125, 0, true⟩
      (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.spY (.lf 3) (.lf 3))) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.spX (.lf 2) (.lf 2)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.spZ (.lf 3) (.lf 3)))) (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)))) (.spZ (.spZ (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3)))) = true) ∧
    (evalC2Tree fn4b_B6 ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207743787354810780731215708160, 0, true⟩ ⟨6277101735386680763835789423285817425711343147462915260416, 0, true⟩ ⟨6277101735386680763835789423285970959290434205368102944768, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423208835031499440843443539286162, 0, true⟩
      (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.spZ (.lf 3) (.lf 3))) (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.spX (.lf 2) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)))) (.lf 3)))) (.spZ (.lf 3) (.lf 3)))) = true) ∧
    (evalC2Tree fn4b_B6 ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207743787354810780731215708160, 0, true⟩ ⟨6277101735386680763835789423285817425711343147462915260416, 0, true⟩ ⟨6277101735386680763835789423285970959290434205368102944768, 0, true⟩ ⟨6277101735386680763835789423208835031499440843443539286162, 0, true⟩ ⟨6277101735386680763835789423208894452621326541696734444125, 0, true⟩
      (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.spY (.lf 3) (.lf 3)))) = true) ∧
    (evalC2Tree fn4b_B6 ⟨6277101735386680763835789423207743787354810780731215708160, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423285817425711343147462915260416, 0, true⟩ ⟨6277101735386680763835789423285970959290434205368102944768, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423208894452621326541696734444125, 0, true⟩
      (.spZ (.spZ (.spY (.lf 3) (.spY (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3))) (.spY (.spY (.lf 3) (.lf 3)) (.spZ (.lf 3) (.lf 3)))) = true) ∧
    (evalC2Tree fn4b_B6 ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423285663892132252089557727576064, 0, true⟩ ⟨6277101735386680763835789423285970959290434205368102944768, 0, true⟩ ⟨6277101735386680763835789423208894452621326541696734444125, 0, true⟩ ⟨6277101735386680763835789423209013294865097938203124760051, 0, true⟩
      (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.lf 2) (.spX (.lf 2) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.spZ (.spY (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.lf 2) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)))) (.lf 3)))) (.spZ (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) = true) ∧
    (evalC2Tree fn4b_B6 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423285663892132252089557727576064, 0, true⟩ ⟨6277101735386680763835789423285970959290434205368102944768, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423209013294865097938203124760051, 0, true⟩
      (.spZ (.spZ (.spZ (.spY (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.spY (.lf 3) (.lf 3)))) (.spY (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spY (.lf 3) (.lf 3)) (.spZ (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spZ (.spY (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spY (.lf 3) (.spY (.lf 3) (.lf 3))))) = true) ∧
    (evalC2Tree fn4b_B6 ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423285356824974069973747352207360, 0, true⟩ ⟨6277101735386680763835789423285663892132252089557727576064, 0, true⟩ ⟨6277101735386680763835789423209013294865097938203124760051, 0, true⟩ ⟨6277101735386680763835789423209250979352640731215905391903, 0, true⟩
      (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)))) (.lf 3)))) (.spZ (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) = true) ∧
    (evalC2Tree fn4b_B6 ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423285663892132252089557727576064, 0, true⟩ ⟨6277101735386680763835789423285970959290434205368102944768, 0, true⟩ ⟨6277101735386680763835789423209013294865097938203124760051, 0, true⟩ ⟨6277101735386680763835789423209250979352640731215905391903, 0, true⟩
      (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.spY (.lf 3) (.lf 3))) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.spX (.lf 2) (.lf 2)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.spZ (.lf 3) (.lf 3)))) (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)))) (.spZ (.spY (.spY (.lf 3) (.lf 3)) (.spZ (.lf 3) (.lf 3))) (.spY (.lf 3) (.spY (.lf 3) (.lf 3))))) = true) ∧
    (evalC2Tree fn4b_B6 ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207743787354810780731215708160, 0, true⟩ ⟨6277101735386680763835789423285970959290434205368102944768, 0, true⟩ ⟨6277101735386680763835789423286047726079979734320696786944, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423208835031499440843443539286162, 0, true⟩
      (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)))) (.lf 3)))) (.spZ (.spY (.lf 3) (.lf 3)) (.lf 3))) = true) ∧
    (evalC2Tree fn4b_B6 ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207743787354810780731215708160, 0, true⟩ ⟨6277101735386680763835789423286047726079979734320696786944, 0, true⟩ ⟨6277101735386680763835789423286124492869525263273290629120, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423208835031499440843443539286162, 0, true⟩
      (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)))) (.spZ (.spY (.lf 3) (.lf 3)) (.lf 3))) = true) ∧
    (evalC2Tree fn4b_B6 ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207743787354810780731215708160, 0, true⟩ ⟨6277101735386680763835789423285970959290434205368102944768, 0, true⟩ ⟨6277101735386680763835789423286124492869525263273290629120, 0, true⟩ ⟨6277101735386680763835789423208835031499440843443539286162, 0, true⟩ ⟨6277101735386680763835789423208894452621326541696734444125, 0, true⟩
      (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 3))) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.lf 2) (.spX (.lf 2) (.lf 2)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.spZ (.lf 3) (.lf 3))) (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.spX (.lf 2) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 3))) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.spZ (.lf 3) (.lf 3)))) = true) ∧
    (evalC2Tree fn4b_B6 ⟨6277101735386680763835789423207743787354810780731215708160, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423285970959290434205368102944768, 0, true⟩ ⟨6277101735386680763835789423286124492869525263273290629120, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423208894452621326541696734444125, 0, true⟩
      (.spZ (.spZ (.spY (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spY (.lf 3) (.spY (.lf 3) (.lf 3)))) (.spZ (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) = true) :=
  ⟨c2_B6_sub_77, c2_B6_sub_78, c2_B6_sub_79, c2_B6_sub_80, c2_B6_sub_81, c2_B6_sub_82, c2_B6_sub_83, c2_B6_sub_84, c2_B6_sub_85, c2_B6_sub_86, c2_B6_sub_87, c2_B6_sub_88, c2_B6_sub_89, c2_B6_sub_90, c2_B6_sub_91, c2_B6_sub_92, c2_B6_sub_93, c2_B6_sub_94, c2_B6_sub_95, c2_B6_sub_96, c2_B6_sub_97, c2_B6_sub_98, c2_B6_sub_99, c2_B6_sub_100, c2_B6_sub_101, c2_B6_sub_102⟩

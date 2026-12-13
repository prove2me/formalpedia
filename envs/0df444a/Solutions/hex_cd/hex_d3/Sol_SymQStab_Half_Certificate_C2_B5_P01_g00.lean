-- Prove2me | solution 1 for SymQStab.Half.Certificate.C2_B5_P01_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:53:54.737233+00:00
-- url     : https://prove2.me/submissions/bcede6d9-de84-4fed-8389-7f464c2a7f67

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
import Definitions.hex_57.hex_77.Def_YuHalf_Cert_Data_C2_B5_Base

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

theorem c2_B5_sub_16 :
    evalC2Tree fn3a_B5 ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spX (.spY (.spZ (.spY (.spX (.spZ (.lf 0) (.lf 0)) (.spZ (.lf 0) (.lf 0))) (.spX (.spZ (.lf 0) (.lf 0)) (.spZ (.lf 0) (.lf 0)))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spZ (.spY (.spX (.spZ (.spY (.lf 0) (.lf 0)) (.lf 0)) (.spZ (.spY (.lf 0) (.lf 0)) (.lf 0))) (.spZ (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))) (.spY (.spX (.spZ (.lf 0) (.lf 0)) (.spZ (.lf 0) (.lf 0))) (.spX (.spZ (.lf 0) (.lf 0)) (.spZ (.lf 0) (.lf 0)))))) (.spY (.spZ (.spY (.spX (.spZ (.lf 0) (.lf 0)) (.lf 0)) (.spX (.spZ (.lf 0) (.lf 0)) (.spZ (.lf 0) (.lf 0)))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spZ (.spY (.spX (.spZ (.lf 0) (.lf 0)) (.spZ (.lf 0) (.lf 0))) (.spX (.spZ (.spY (.lf 0) (.lf 0)) (.lf 0)) (.spZ (.lf 0) (.lf 0)))) (.spX (.spY (.spZ (.lf 0) (.lf 0)) (.spZ (.lf 0) (.lf 0))) (.spY (.lf 0) (.lf 0)))))) = true := by
  decide +kernel

theorem c2_B5_sub_17 :
    evalC2Tree fn3a_B5 ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spY (.spZ (.spY (.spZ (.spX (.spY (.spZ (.lf 0) (.lf 0)) (.spZ (.lf 0) (.lf 0))) (.spY (.spZ (.lf 0) (.lf 0)) (.spZ (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spZ (.spX (.spY (.spZ (.lf 0) (.lf 0)) (.spZ (.spX (.lf 0) (.lf 0)) (.lf 0))) (.spY (.spZ (.lf 0) (.lf 0)) (.spZ (.spX (.lf 0) (.lf 0)) (.lf 0)))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.spZ (.lf 0) (.lf 0)))))) (.spY (.spX (.spZ (.lf 0) (.lf 0)) (.spZ (.lf 0) (.lf 0))) (.spX (.spZ (.spY (.lf 0) (.lf 0)) (.lf 0)) (.spZ (.spY (.lf 0) (.lf 0)) (.lf 0))))) (.spZ (.spY (.spZ (.spX (.spZ (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.lf 0))) (.spZ (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0))))) (.spX (.spZ (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spY (.spZ (.lf 0) (.lf 0)) (.spZ (.lf 0) (.lf 0))))) (.spZ (.spX (.spZ (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spZ (.lf 0) (.lf 0)) (.spZ (.lf 0) (.lf 0)))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spZ (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spZ (.lf 0) (.lf 0)) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))))) (.spX (.spZ (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spZ (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))))) (.spY (.spX (.spZ (.spY (.lf 0) (.lf 0)) (.lf 0)) (.spZ (.spY (.lf 0) (.lf 0)) (.lf 0))) (.spX (.spZ (.spZ (.lf 0) (.lf 0)) (.lf 0)) (.spZ (.spZ (.spY (.lf 0) (.lf 0)) (.lf 0)) (.lf 0)))))) = true := by
  decide +kernel

theorem c2_B5_sub_18 :
    evalC2Tree fn3a_B5 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spY (.spZ (.spX (.spY (.spZ (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spZ (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spX (.lf 0) (.lf 0)))) (.spY (.spZ (.spX (.lf 0) (.lf 0)) (.lf 0)) (.spZ (.spX (.lf 0) (.lf 0)) (.lf 0)))) (.spX (.spY (.spZ (.lf 0) (.lf 0)) (.spZ (.lf 0) (.lf 0))) (.spY (.spZ (.lf 0) (.lf 0)) (.spZ (.lf 0) (.lf 0))))) (.spZ (.spX (.spY (.spZ (.spZ (.spX (.spY (.lf 0) (.lf 0)) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.lf 0))) (.spZ (.spZ (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.lf 0))) (.spX (.spZ (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))) (.spY (.spZ (.spX (.spY (.lf 0) (.lf 0)) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spZ (.spX (.spZ (.lf 0) (.lf 0)) (.lf 0)) (.spX (.lf 0) (.lf 0))))) (.spX (.spY (.spZ (.spX (.lf 0) (.lf 0)) (.lf 0)) (.spZ (.spX (.lf 0) (.lf 0)) (.lf 0))) (.spY (.spZ (.lf 0) (.lf 0)) (.spZ (.lf 0) (.lf 0)))))) = true := by
  decide +kernel

theorem c2_B5_sub_19 :
    evalC2Tree fn3a_B5 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spY (.spX (.spY (.spZ (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.lf 0))) (.spZ (.spX (.spY (.lf 0) (.spZ (.lf 0) (.lf 0))) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))) (.spY (.spZ (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spZ (.spX (.spY (.lf 0) (.lf 0)) (.lf 0)) (.spX (.lf 0) (.lf 0))))) (.spX (.spY (.spZ (.spX (.spY (.spZ (.lf 0) (.lf 0)) (.spZ (.lf 0) (.lf 0))) (.spY (.lf 0) (.spZ (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spZ (.spX (.spY (.spZ (.lf 0) (.lf 0)) (.spZ (.spX (.lf 0) (.lf 0)) (.lf 0))) (.spY (.spZ (.lf 0) (.lf 0)) (.spZ (.lf 0) (.lf 0)))) (.spX (.spY (.spZ (.lf 0) (.lf 0)) (.spZ (.lf 0) (.lf 0))) (.spY (.lf 0) (.lf 0))))) (.spY (.spZ (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.lf 0))) (.spZ (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.lf 0)))))) = true := by
  decide +kernel

theorem c2_B5_sub_20 :
    evalC2Tree fn3a_B5 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spX (.spY (.spX (.spY (.spZ (.spX (.lf 0) (.lf 0)) (.lf 0)) (.spZ (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spZ (.lf 0) (.lf 0)) (.lf 0)))) (.spX (.spY (.spZ (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spZ (.spX (.spY (.lf 0) (.lf 0)) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spY (.spX (.spZ (.lf 0) (.lf 0)) (.spZ (.lf 0) (.lf 0))) (.spX (.spZ (.lf 0) (.lf 0)) (.spZ (.lf 0) (.lf 0)))))) (.spX (.spY (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.spZ (.lf 0) (.lf 0)) (.spZ (.lf 0) (.lf 0))) (.spX (.spZ (.lf 0) (.lf 0)) (.spZ (.lf 0) (.lf 0))))) (.spY (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spX (.spY (.spZ (.lf 0) (.lf 0)) (.spZ (.lf 0) (.lf 0))) (.spY (.spZ (.lf 0) (.lf 0)) (.spZ (.lf 0) (.lf 0))))))) = true := by
  decide +kernel

theorem c2_B5_sub_21 :
    evalC2Tree fn3c_B5 ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423266468567968411007521742913536, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spX (.spX (.spX (.spY (.lf 0) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.lf 0) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))) (.spX (.spY (.lf 0) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.lf 0) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))))) (.spX (.spX (.spY (.lf 0) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.lf 0) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))) (.spX (.spY (.lf 0) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.lf 0) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))))) = true := by
  decide +kernel

theorem c2_B5_sub_22 :
    evalC2Tree fn3c_B5 ⟨6277101735386680763835789423266468567968411007521742913536, 0, true⟩ ⟨6277101735386680763835789423276062603272872704652211126272, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spX (.spX (.spY (.lf 0) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.lf 0) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.lf 0) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.spX (.lf 0) (.lf 0))))))) = true := by
  decide +kernel

theorem c2_B5_sub_23 :
    evalC2Tree fn3c_B5 ⟨6277101735386680763835789423276062603272872704652211126272, 0, true⟩ ⟨6277101735386680763835789423280859620925103553217445232640, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spX (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.spY (.lf 0) (.lf 0)))) (.spY (.lf 0) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))))) (.spY (.spX (.spY (.spX (.lf 0) (.lf 0)) (.lf 0)) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))))) = true := by
  decide +kernel

theorem c2_B5_sub_24 :
    evalC2Tree fn3c_B5 ⟨6277101735386680763835789423280859620925103553217445232640, 0, true⟩ ⟨6277101735386680763835789423283258129751218977500062285824, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spY (.spX (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.lf 0) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))))) (.spX (.spY (.spX (.lf 0) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.spZ (.lf 0) (.lf 0)) (.spZ (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))))))) = true := by
  decide +kernel

theorem c2_B5_sub_25 :
    evalC2Tree fn3c_B5 ⟨6277101735386680763835789423283258129751218977500062285824, 0, true⟩ ⟨6277101735386680763835789423284457384164276689641370812416, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423286739836111709109523216072704, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spY (.spX (.spY (.spX (.lf 1) (.spZ (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spX (.lf 0) (.spZ (.lf 1) (.lf 1)))) (.spY (.spX (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spZ (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))))) (.spX (.spZ (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spZ (.spY (.spX (.lf 0) (.lf 0)) (.lf 1)) (.spY (.lf 1) (.lf 1)))))) (.spX (.spY (.spX (.lf 0) (.lf 1)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.spZ (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spX (.spZ (.lf 1) (.lf 1)) (.spZ (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))))) = true := by
  decide +kernel

theorem c2_B5_sub_26 :
    evalC2Tree fn3c_B5 ⟨6277101735386680763835789423284457384164276689641370812416, 0, true⟩ ⟨6277101735386680763835789423285057011370805545712025075712, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423286662464859253773256034877440, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spY (.spX (.spZ (.spY (.spX (.lf 0) (.lf 1)) (.spX (.lf 0) (.lf 1))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spZ (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1))) (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1))))) (.spX (.spZ (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spZ (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1))) (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 0) (.lf 1)))))) = true := by
  decide +kernel

theorem c2_B5_sub_27 :
    evalC2Tree fn3c_B5 ⟨6277101735386680763835789423285057011370805545712025075712, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423286623779233026105122444279808, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spZ (.spY (.spX (.lf 0) (.lf 0)) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spX (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spX (.spZ (.lf 1) (.lf 1)) (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spX (.lf 1) (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))))) (.spZ (.spY (.spX (.spZ (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 0) (.lf 1))) (.spY (.spX (.lf 0) (.lf 1)) (.spX (.lf 0) (.lf 1)))) (.spZ (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1))) (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1))))) (.spX (.spZ (.spY (.spX (.lf 0) (.lf 1)) (.spX (.lf 0) (.lf 1))) (.spY (.spX (.lf 0) (.lf 1)) (.spX (.lf 0) (.lf 0)))) (.spZ (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1))) (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1)))))) (.spY (.spX (.spZ (.spY (.spX (.lf 0) (.lf 1)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.lf 1))) (.spZ (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1))) (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1))))) (.spX (.spZ (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.lf 1) (.lf 1))) (.spZ (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1))) (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1)))))))) = true := by
  decide +kernel

theorem c2_B5_sub_28 :
    evalC2Tree fn3c_B5 ⟨6277101735386680763835789423285057011370805545712025075712, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423286623779233026105122444279808, 0, true⟩ ⟨6277101735386680763835789423286662464859253773256034877440, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 1) (.lf 1)) (.lf 1)) (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spX (.lf 1) (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spX (.lf 1) (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spX (.lf 1) (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))))) (.spZ (.spY (.spX (.spZ (.spY (.spX (.lf 0) (.lf 1)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spZ (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1))) (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1))))) (.spX (.spZ (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.lf 1))) (.spZ (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1))) (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 0) (.lf 1)))))) (.spY (.spX (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spZ (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1))) (.spY (.spX (.lf 0) (.lf 1)) (.spX (.lf 0) (.lf 1))))) (.spX (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spZ (.spY (.spX (.lf 0) (.lf 1)) (.spX (.lf 0) (.lf 1))) (.spY (.spX (.lf 0) (.lf 1)) (.spX (.lf 0) (.lf 1)))))))) = true := by
  decide +kernel

theorem c2_B5_sub_29 :
    evalC2Tree fn3c_B5 ⟨6277101735386680763835789423284457384164276689641370812416, 0, true⟩ ⟨6277101735386680763835789423285057011370805545712025075712, 0, true⟩ ⟨6277101735386680763835789423286662464859253773256034877440, 0, true⟩ ⟨6277101735386680763835789423286739836111709109523216072704, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spY (.spX (.spZ (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spZ (.spY (.spX (.lf 0) (.lf 1)) (.spX (.lf 0) (.lf 1))) (.spY (.spX (.lf 0) (.lf 1)) (.spX (.lf 0) (.lf 1))))) (.spX (.spZ (.spY (.spX (.lf 0) (.lf 0)) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spZ (.spY (.spX (.lf 0) (.lf 1)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))))) = true := by
  decide +kernel

theorem c2_B5_sub_30 :
    evalC2Tree fn3c_B5 ⟨6277101735386680763835789423285057011370805545712025075712, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423286662464859253773256034877440, 0, true⟩ ⟨6277101735386680763835789423286739836111709109523216072704, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spY (.spX (.spZ (.spY (.spX (.lf 1) (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spX (.lf 1) (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spX (.lf 1) (.spZ (.spY (.lf 1) (.lf 1)) (.lf 1))) (.spX (.lf 1) (.lf 1)))) (.spZ (.spY (.spX (.spZ (.spY (.spX (.lf 0) (.lf 0)) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spZ (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 0) (.lf 1))) (.spY (.spX (.lf 0) (.lf 1)) (.spX (.lf 0) (.lf 1))))) (.spX (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spZ (.spY (.spX (.lf 0) (.lf 1)) (.spX (.lf 0) (.lf 1))) (.spY (.spX (.lf 0) (.lf 1)) (.spX (.lf 0) (.lf 0)))))) (.spY (.spX (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spZ (.spY (.spX (.lf 0) (.lf 1)) (.spX (.lf 0) (.lf 1))) (.spY (.spX (.lf 0) (.lf 1)) (.spX (.lf 0) (.lf 0))))) (.spX (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spZ (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))))))) (.spX (.spZ (.spY (.spX (.lf 1) (.spZ (.lf 1) (.lf 1))) (.spX (.lf 1) (.lf 1))) (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1)))) (.spZ (.spY (.spX (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spZ (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))))) (.spX (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spZ (.spY (.spX (.lf 0) (.lf 0)) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spX (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spZ (.spY (.spX (.lf 0) (.lf 0)) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spX (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))))))) = true := by
  decide +kernel

theorem c2_B5_sub_31 :
    evalC2Tree fn3c_B5 ⟨6277101735386680763835789423283258129751218977500062285824, 0, true⟩ ⟨6277101735386680763835789423284457384164276689641370812416, 0, true⟩ ⟨6277101735386680763835789423286739836111709109523216072704, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spY (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 1) (.spZ (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spX (.lf 0) (.spZ (.lf 1) (.lf 1))))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spZ (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spZ (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))) (.spY (.spX (.lf 0) (.spZ (.lf 0) (.lf 0))) (.spX (.spZ (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spZ (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))))) = true := by
  decide +kernel

theorem c2_B5_sub_32 :
    evalC2Tree fn3c_B5 ⟨6277101735386680763835789423284457384164276689641370812416, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423286739836111709109523216072704, 0, true⟩ ⟨6277101735386680763835789423286817207364164445790397267968, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spX (.spY (.spX (.spZ (.spY (.lf 1) (.lf 0)) (.spY (.lf 1) (.lf 0))) (.spZ (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))))) (.spX (.spZ (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spX (.spZ (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 0) (.lf 1))) (.spY (.spX (.lf 0) (.lf 1)) (.spX (.lf 0) (.lf 1)))) (.spZ (.spY (.spX (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spX (.lf 1) (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spX (.spZ (.lf 1) (.lf 1)) (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spX (.lf 1) (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))))) (.spX (.spZ (.spY (.spX (.lf 0) (.lf 1)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spZ (.spY (.spX (.lf 1) (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spX (.lf 1) (.spZ (.spY (.lf 0) (.lf 0)) (.lf 1)))) (.spY (.spX (.lf 1) (.spZ (.spY (.lf 1) (.lf 0)) (.spY (.lf 1) (.lf 0)))) (.spX (.lf 1) (.spZ (.lf 1) (.lf 1)))))))) = true := by
  decide +kernel

theorem c2_B5_sub_33 :
    evalC2Tree fn3c_B5 ⟨6277101735386680763835789423284457384164276689641370812416, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423286817207364164445790397267968, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spX (.spY (.spX (.spZ (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spZ (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spX (.spZ (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spZ (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))))) (.spY (.spX (.spZ (.spY (.spX (.lf 0) (.lf 0)) (.lf 1)) (.spY (.spX (.lf 0) (.lf 0)) (.lf 1))) (.spZ (.spY (.spX (.lf 0) (.lf 1)) (.spX (.lf 0) (.lf 1))) (.spY (.spX (.lf 0) (.lf 1)) (.spX (.lf 0) (.lf 1))))) (.spX (.spZ (.spY (.lf 0) (.spX (.spZ (.lf 0) (.spY (.lf 0) (.lf 0))) (.spZ (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))) (.spY (.lf 0) (.spX (.spZ (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spZ (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))))) (.spZ (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spZ (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spZ (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spZ (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spZ (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))))))) = true := by
  decide +kernel

theorem c2_B5_sub_34 :
    evalC2Tree fn4a_B5 ⟨6277101735386680763835789423207898529859721453265578098688, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spX (.spX (.spX (.spX (.spX (.lf 1) (.lf 1)) (.lf 1)) (.spX (.lf 1) (.lf 1))) (.spX (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1)))) (.spX (.spX (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1))) (.spX (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.spX (.lf 0) (.lf 0)))))) = true := by
  decide +kernel

theorem c2_B5_sub_35 :
    evalC2Tree fn4a_B5 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spX (.spX (.spX (.spX (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0))))) (.spX (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))))) (.spX (.spX (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0))))) (.spX (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0))))))) (.spX (.spX (.spX (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0))))) (.spX (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))))) (.spX (.spX (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.lf 0)))) (.spX (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))))) = true := by
  decide +kernel

theorem c2_B5_sub_36 :
    evalC2Tree fn4a_B5 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spX (.spX (.spX (.spX (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0))))) (.spX (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))))) (.spX (.spX (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0))))) (.spX (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0))))))) (.spX (.spX (.spX (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0))))) (.spX (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))))) (.spX (.spX (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0))))) (.spX (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))))))) = true := by
  decide +kernel

theorem c2_B5_sub_37 :
    evalC2Tree fn4a_B5 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spX (.spX (.spX (.spX (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0))))) (.spX (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))))) (.spX (.spX (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0))))) (.spX (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0))))))) (.spX (.spX (.spX (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0))))) (.spX (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))))) (.spX (.spX (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spX (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))))) = true := by
  decide +kernel

theorem c2_B5_sub_38 :
    evalC2Tree fn4a_B5 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spX (.spX (.spX (.spX (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spX (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))) (.spX (.spX (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spX (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))))) (.spX (.spX (.spX (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spX (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))))) = true := by
  decide +kernel

theorem c2_B5_sub_39 :
    evalC2Tree fn4a_B5 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208577539971269484346360268324, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))))) (.spY (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))))) = true := by
  decide +kernel

theorem c2_B5_sub_40 :
    evalC2Tree fn4a_B5 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208577539971269484346360268324, 0, true⟩
      (.spY (.spX (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))))) (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))))) (.spX (.spY (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))))) (.spY (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))))))) = true := by
  decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC2Tree fn3a_B5 ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spX (.spY (.spZ (.spY (.spX (.spZ (.lf 0) (.lf 0)) (.spZ (.lf 0) (.lf 0))) (.spX (.spZ (.lf 0) (.lf 0)) (.spZ (.lf 0) (.lf 0)))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spZ (.spY (.spX (.spZ (.spY (.lf 0) (.lf 0)) (.lf 0)) (.spZ (.spY (.lf 0) (.lf 0)) (.lf 0))) (.spZ (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))) (.spY (.spX (.spZ (.lf 0) (.lf 0)) (.spZ (.lf 0) (.lf 0))) (.spX (.spZ (.lf 0) (.lf 0)) (.spZ (.lf 0) (.lf 0)))))) (.spY (.spZ (.spY (.spX (.spZ (.lf 0) (.lf 0)) (.lf 0)) (.spX (.spZ (.lf 0) (.lf 0)) (.spZ (.lf 0) (.lf 0)))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spZ (.spY (.spX (.spZ (.lf 0) (.lf 0)) (.spZ (.lf 0) (.lf 0))) (.spX (.spZ (.spY (.lf 0) (.lf 0)) (.lf 0)) (.spZ (.lf 0) (.lf 0)))) (.spX (.spY (.spZ (.lf 0) (.lf 0)) (.spZ (.lf 0) (.lf 0))) (.spY (.lf 0) (.lf 0)))))) = true) ∧
    (evalC2Tree fn3a_B5 ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spY (.spZ (.spY (.spZ (.spX (.spY (.spZ (.lf 0) (.lf 0)) (.spZ (.lf 0) (.lf 0))) (.spY (.spZ (.lf 0) (.lf 0)) (.spZ (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spZ (.spX (.spY (.spZ (.lf 0) (.lf 0)) (.spZ (.spX (.lf 0) (.lf 0)) (.lf 0))) (.spY (.spZ (.lf 0) (.lf 0)) (.spZ (.spX (.lf 0) (.lf 0)) (.lf 0)))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.spZ (.lf 0) (.lf 0)))))) (.spY (.spX (.spZ (.lf 0) (.lf 0)) (.spZ (.lf 0) (.lf 0))) (.spX (.spZ (.spY (.lf 0) (.lf 0)) (.lf 0)) (.spZ (.spY (.lf 0) (.lf 0)) (.lf 0))))) (.spZ (.spY (.spZ (.spX (.spZ (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.lf 0))) (.spZ (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0))))) (.spX (.spZ (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spY (.spZ (.lf 0) (.lf 0)) (.spZ (.lf 0) (.lf 0))))) (.spZ (.spX (.spZ (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spZ (.lf 0) (.lf 0)) (.spZ (.lf 0) (.lf 0)))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spZ (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spZ (.lf 0) (.lf 0)) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))))) (.spX (.spZ (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spZ (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))))) (.spY (.spX (.spZ (.spY (.lf 0) (.lf 0)) (.lf 0)) (.spZ (.spY (.lf 0) (.lf 0)) (.lf 0))) (.spX (.spZ (.spZ (.lf 0) (.lf 0)) (.lf 0)) (.spZ (.spZ (.spY (.lf 0) (.lf 0)) (.lf 0)) (.lf 0)))))) = true) ∧
    (evalC2Tree fn3a_B5 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spY (.spZ (.spX (.spY (.spZ (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spZ (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spX (.lf 0) (.lf 0)))) (.spY (.spZ (.spX (.lf 0) (.lf 0)) (.lf 0)) (.spZ (.spX (.lf 0) (.lf 0)) (.lf 0)))) (.spX (.spY (.spZ (.lf 0) (.lf 0)) (.spZ (.lf 0) (.lf 0))) (.spY (.spZ (.lf 0) (.lf 0)) (.spZ (.lf 0) (.lf 0))))) (.spZ (.spX (.spY (.spZ (.spZ (.spX (.spY (.lf 0) (.lf 0)) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.lf 0))) (.spZ (.spZ (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.lf 0))) (.spX (.spZ (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))) (.spY (.spZ (.spX (.spY (.lf 0) (.lf 0)) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spZ (.spX (.spZ (.lf 0) (.lf 0)) (.lf 0)) (.spX (.lf 0) (.lf 0))))) (.spX (.spY (.spZ (.spX (.lf 0) (.lf 0)) (.lf 0)) (.spZ (.spX (.lf 0) (.lf 0)) (.lf 0))) (.spY (.spZ (.lf 0) (.lf 0)) (.spZ (.lf 0) (.lf 0)))))) = true) ∧
    (evalC2Tree fn3a_B5 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spY (.spX (.spY (.spZ (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.lf 0))) (.spZ (.spX (.spY (.lf 0) (.spZ (.lf 0) (.lf 0))) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))) (.spY (.spZ (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spZ (.spX (.spY (.lf 0) (.lf 0)) (.lf 0)) (.spX (.lf 0) (.lf 0))))) (.spX (.spY (.spZ (.spX (.spY (.spZ (.lf 0) (.lf 0)) (.spZ (.lf 0) (.lf 0))) (.spY (.lf 0) (.spZ (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spZ (.spX (.spY (.spZ (.lf 0) (.lf 0)) (.spZ (.spX (.lf 0) (.lf 0)) (.lf 0))) (.spY (.spZ (.lf 0) (.lf 0)) (.spZ (.lf 0) (.lf 0)))) (.spX (.spY (.spZ (.lf 0) (.lf 0)) (.spZ (.lf 0) (.lf 0))) (.spY (.lf 0) (.lf 0))))) (.spY (.spZ (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.lf 0))) (.spZ (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.lf 0)))))) = true) ∧
    (evalC2Tree fn3a_B5 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spX (.spY (.spX (.spY (.spZ (.spX (.lf 0) (.lf 0)) (.lf 0)) (.spZ (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spZ (.lf 0) (.lf 0)) (.lf 0)))) (.spX (.spY (.spZ (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spZ (.spX (.spY (.lf 0) (.lf 0)) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spY (.spX (.spZ (.lf 0) (.lf 0)) (.spZ (.lf 0) (.lf 0))) (.spX (.spZ (.lf 0) (.lf 0)) (.spZ (.lf 0) (.lf 0)))))) (.spX (.spY (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.spZ (.lf 0) (.lf 0)) (.spZ (.lf 0) (.lf 0))) (.spX (.spZ (.lf 0) (.lf 0)) (.spZ (.lf 0) (.lf 0))))) (.spY (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spX (.spY (.spZ (.lf 0) (.lf 0)) (.spZ (.lf 0) (.lf 0))) (.spY (.spZ (.lf 0) (.lf 0)) (.spZ (.lf 0) (.lf 0))))))) = true) ∧
    (evalC2Tree fn3c_B5 ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423266468567968411007521742913536, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spX (.spX (.spX (.spY (.lf 0) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.lf 0) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))) (.spX (.spY (.lf 0) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.lf 0) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))))) (.spX (.spX (.spY (.lf 0) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.lf 0) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))) (.spX (.spY (.lf 0) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.lf 0) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))))) = true) ∧
    (evalC2Tree fn3c_B5 ⟨6277101735386680763835789423266468567968411007521742913536, 0, true⟩ ⟨6277101735386680763835789423276062603272872704652211126272, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spX (.spX (.spY (.lf 0) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.lf 0) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.lf 0) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.spX (.lf 0) (.lf 0))))))) = true) ∧
    (evalC2Tree fn3c_B5 ⟨6277101735386680763835789423276062603272872704652211126272, 0, true⟩ ⟨6277101735386680763835789423280859620925103553217445232640, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spX (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.spY (.lf 0) (.lf 0)))) (.spY (.lf 0) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))))) (.spY (.spX (.spY (.spX (.lf 0) (.lf 0)) (.lf 0)) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))))) = true) ∧
    (evalC2Tree fn3c_B5 ⟨6277101735386680763835789423280859620925103553217445232640, 0, true⟩ ⟨6277101735386680763835789423283258129751218977500062285824, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spY (.spX (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.lf 0) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))))) (.spX (.spY (.spX (.lf 0) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.spZ (.lf 0) (.lf 0)) (.spZ (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))))))) = true) ∧
    (evalC2Tree fn3c_B5 ⟨6277101735386680763835789423283258129751218977500062285824, 0, true⟩ ⟨6277101735386680763835789423284457384164276689641370812416, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423286739836111709109523216072704, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spY (.spX (.spY (.spX (.lf 1) (.spZ (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spX (.lf 0) (.spZ (.lf 1) (.lf 1)))) (.spY (.spX (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spZ (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))))) (.spX (.spZ (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spZ (.spY (.spX (.lf 0) (.lf 0)) (.lf 1)) (.spY (.lf 1) (.lf 1)))))) (.spX (.spY (.spX (.lf 0) (.lf 1)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.spZ (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spX (.spZ (.lf 1) (.lf 1)) (.spZ (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))))) = true) ∧
    (evalC2Tree fn3c_B5 ⟨6277101735386680763835789423284457384164276689641370812416, 0, true⟩ ⟨6277101735386680763835789423285057011370805545712025075712, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423286662464859253773256034877440, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spY (.spX (.spZ (.spY (.spX (.lf 0) (.lf 1)) (.spX (.lf 0) (.lf 1))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spZ (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1))) (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1))))) (.spX (.spZ (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spZ (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1))) (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 0) (.lf 1)))))) = true) ∧
    (evalC2Tree fn3c_B5 ⟨6277101735386680763835789423285057011370805545712025075712, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423286623779233026105122444279808, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spZ (.spY (.spX (.lf 0) (.lf 0)) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spX (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spX (.spZ (.lf 1) (.lf 1)) (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spX (.lf 1) (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))))) (.spZ (.spY (.spX (.spZ (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 0) (.lf 1))) (.spY (.spX (.lf 0) (.lf 1)) (.spX (.lf 0) (.lf 1)))) (.spZ (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1))) (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1))))) (.spX (.spZ (.spY (.spX (.lf 0) (.lf 1)) (.spX (.lf 0) (.lf 1))) (.spY (.spX (.lf 0) (.lf 1)) (.spX (.lf 0) (.lf 0)))) (.spZ (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1))) (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1)))))) (.spY (.spX (.spZ (.spY (.spX (.lf 0) (.lf 1)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.lf 1))) (.spZ (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1))) (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1))))) (.spX (.spZ (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.lf 1) (.lf 1))) (.spZ (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1))) (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1)))))))) = true) ∧
    (evalC2Tree fn3c_B5 ⟨6277101735386680763835789423285057011370805545712025075712, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423286623779233026105122444279808, 0, true⟩ ⟨6277101735386680763835789423286662464859253773256034877440, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 1) (.lf 1)) (.lf 1)) (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spX (.lf 1) (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spX (.lf 1) (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spX (.lf 1) (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))))) (.spZ (.spY (.spX (.spZ (.spY (.spX (.lf 0) (.lf 1)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spZ (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1))) (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1))))) (.spX (.spZ (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.lf 1))) (.spZ (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1))) (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 0) (.lf 1)))))) (.spY (.spX (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spZ (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1))) (.spY (.spX (.lf 0) (.lf 1)) (.spX (.lf 0) (.lf 1))))) (.spX (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spZ (.spY (.spX (.lf 0) (.lf 1)) (.spX (.lf 0) (.lf 1))) (.spY (.spX (.lf 0) (.lf 1)) (.spX (.lf 0) (.lf 1)))))))) = true) ∧
    (evalC2Tree fn3c_B5 ⟨6277101735386680763835789423284457384164276689641370812416, 0, true⟩ ⟨6277101735386680763835789423285057011370805545712025075712, 0, true⟩ ⟨6277101735386680763835789423286662464859253773256034877440, 0, true⟩ ⟨6277101735386680763835789423286739836111709109523216072704, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spY (.spX (.spZ (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spZ (.spY (.spX (.lf 0) (.lf 1)) (.spX (.lf 0) (.lf 1))) (.spY (.spX (.lf 0) (.lf 1)) (.spX (.lf 0) (.lf 1))))) (.spX (.spZ (.spY (.spX (.lf 0) (.lf 0)) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spZ (.spY (.spX (.lf 0) (.lf 1)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))))) = true) ∧
    (evalC2Tree fn3c_B5 ⟨6277101735386680763835789423285057011370805545712025075712, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423286662464859253773256034877440, 0, true⟩ ⟨6277101735386680763835789423286739836111709109523216072704, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spY (.spX (.spZ (.spY (.spX (.lf 1) (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spX (.lf 1) (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spX (.lf 1) (.spZ (.spY (.lf 1) (.lf 1)) (.lf 1))) (.spX (.lf 1) (.lf 1)))) (.spZ (.spY (.spX (.spZ (.spY (.spX (.lf 0) (.lf 0)) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spZ (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 0) (.lf 1))) (.spY (.spX (.lf 0) (.lf 1)) (.spX (.lf 0) (.lf 1))))) (.spX (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spZ (.spY (.spX (.lf 0) (.lf 1)) (.spX (.lf 0) (.lf 1))) (.spY (.spX (.lf 0) (.lf 1)) (.spX (.lf 0) (.lf 0)))))) (.spY (.spX (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spZ (.spY (.spX (.lf 0) (.lf 1)) (.spX (.lf 0) (.lf 1))) (.spY (.spX (.lf 0) (.lf 1)) (.spX (.lf 0) (.lf 0))))) (.spX (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spZ (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))))))) (.spX (.spZ (.spY (.spX (.lf 1) (.spZ (.lf 1) (.lf 1))) (.spX (.lf 1) (.lf 1))) (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1)))) (.spZ (.spY (.spX (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spZ (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))))) (.spX (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spZ (.spY (.spX (.lf 0) (.lf 0)) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spX (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spZ (.spY (.spX (.lf 0) (.lf 0)) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spX (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))))))) = true) ∧
    (evalC2Tree fn3c_B5 ⟨6277101735386680763835789423283258129751218977500062285824, 0, true⟩ ⟨6277101735386680763835789423284457384164276689641370812416, 0, true⟩ ⟨6277101735386680763835789423286739836111709109523216072704, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spY (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 1) (.spZ (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spX (.lf 0) (.spZ (.lf 1) (.lf 1))))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spZ (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spZ (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))) (.spY (.spX (.lf 0) (.spZ (.lf 0) (.lf 0))) (.spX (.spZ (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spZ (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))))) = true) ∧
    (evalC2Tree fn3c_B5 ⟨6277101735386680763835789423284457384164276689641370812416, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423286739836111709109523216072704, 0, true⟩ ⟨6277101735386680763835789423286817207364164445790397267968, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spX (.spY (.spX (.spZ (.spY (.lf 1) (.lf 0)) (.spY (.lf 1) (.lf 0))) (.spZ (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))))) (.spX (.spZ (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spX (.spZ (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 0) (.lf 1))) (.spY (.spX (.lf 0) (.lf 1)) (.spX (.lf 0) (.lf 1)))) (.spZ (.spY (.spX (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spX (.lf 1) (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spX (.spZ (.lf 1) (.lf 1)) (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spX (.lf 1) (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))))) (.spX (.spZ (.spY (.spX (.lf 0) (.lf 1)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spZ (.spY (.spX (.lf 1) (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spX (.lf 1) (.spZ (.spY (.lf 0) (.lf 0)) (.lf 1)))) (.spY (.spX (.lf 1) (.spZ (.spY (.lf 1) (.lf 0)) (.spY (.lf 1) (.lf 0)))) (.spX (.lf 1) (.spZ (.lf 1) (.lf 1)))))))) = true) ∧
    (evalC2Tree fn3c_B5 ⟨6277101735386680763835789423284457384164276689641370812416, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423286817207364164445790397267968, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spX (.spY (.spX (.spZ (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spZ (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spX (.spZ (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spZ (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))))) (.spY (.spX (.spZ (.spY (.spX (.lf 0) (.lf 0)) (.lf 1)) (.spY (.spX (.lf 0) (.lf 0)) (.lf 1))) (.spZ (.spY (.spX (.lf 0) (.lf 1)) (.spX (.lf 0) (.lf 1))) (.spY (.spX (.lf 0) (.lf 1)) (.spX (.lf 0) (.lf 1))))) (.spX (.spZ (.spY (.lf 0) (.spX (.spZ (.lf 0) (.spY (.lf 0) (.lf 0))) (.spZ (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))) (.spY (.lf 0) (.spX (.spZ (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spZ (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))))) (.spZ (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spZ (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spZ (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spZ (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spZ (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))))))) = true) ∧
    (evalC2Tree fn4a_B5 ⟨6277101735386680763835789423207898529859721453265578098688, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spX (.spX (.spX (.spX (.spX (.lf 1) (.lf 1)) (.lf 1)) (.spX (.lf 1) (.lf 1))) (.spX (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1)))) (.spX (.spX (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1))) (.spX (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.spX (.lf 0) (.lf 0)))))) = true) ∧
    (evalC2Tree fn4a_B5 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spX (.spX (.spX (.spX (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0))))) (.spX (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))))) (.spX (.spX (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0))))) (.spX (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0))))))) (.spX (.spX (.spX (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0))))) (.spX (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))))) (.spX (.spX (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.lf 0)))) (.spX (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))))) = true) ∧
    (evalC2Tree fn4a_B5 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spX (.spX (.spX (.spX (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0))))) (.spX (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))))) (.spX (.spX (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0))))) (.spX (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0))))))) (.spX (.spX (.spX (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0))))) (.spX (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))))) (.spX (.spX (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0))))) (.spX (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))))))) = true) ∧
    (evalC2Tree fn4a_B5 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spX (.spX (.spX (.spX (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0))))) (.spX (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))))) (.spX (.spX (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0))))) (.spX (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0))))))) (.spX (.spX (.spX (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0))))) (.spX (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))))) (.spX (.spX (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spX (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))))) = true) ∧
    (evalC2Tree fn4a_B5 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spX (.spX (.spX (.spX (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spX (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))) (.spX (.spX (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spX (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))))) (.spX (.spX (.spX (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spX (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))))) = true) ∧
    (evalC2Tree fn4a_B5 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208577539971269484346360268324, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))))) (.spY (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))))) = true) ∧
    (evalC2Tree fn4a_B5 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208577539971269484346360268324, 0, true⟩
      (.spY (.spX (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))))) (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))))) (.spX (.spY (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))))) (.spY (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))))))) = true) :=
  ⟨c2_B5_sub_16, c2_B5_sub_17, c2_B5_sub_18, c2_B5_sub_19, c2_B5_sub_20, c2_B5_sub_21, c2_B5_sub_22, c2_B5_sub_23, c2_B5_sub_24, c2_B5_sub_25, c2_B5_sub_26, c2_B5_sub_27, c2_B5_sub_28, c2_B5_sub_29, c2_B5_sub_30, c2_B5_sub_31, c2_B5_sub_32, c2_B5_sub_33, c2_B5_sub_34, c2_B5_sub_35, c2_B5_sub_36, c2_B5_sub_37, c2_B5_sub_38, c2_B5_sub_39, c2_B5_sub_40⟩

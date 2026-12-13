-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P01_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:30:00.855189+00:00
-- url     : https://prove2.me/submissions/07f8da2b-1e12-4469-b731-dec25f35772a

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
import Definitions.hex_be.hex_ca.Def_YuHalf_Cert_Data_C4_B0a_Base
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

private theorem c4_B0a_sub_27_p0 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208831820592463946988451266560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8949048 8949048) (.lf 10029484 10064288)) (.spT (.lf 8934810 8934810) (.lf 10014814 10049618))) (.lf 14425716 14425716)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_27_p1 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208831820592463946988451266560, 0, true⟩ ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8920631 8920631) (.lf 10000144 10032829)) (.spT (.lf 8906510 8906510) (.lf 9985502 10018187))) (.lf 14399967 14399967)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_27_p2 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 18812751 18812751) (.lf 20950293 21055393)) (.spT (.lf 18789090 18789090) (.lf 20929874 21034974))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_27_p3 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩ ⟨6277101735386680763835789423208841491999020864021848915968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8892447 8892447) (.lf 9971480 10007984)) (.spT (.lf 8878442 8878442) (.lf 9956888 9993391))) (.lf 14374447 14374447)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_27_p4 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208841491999020864021848915968, 0, true⟩ ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8864494 8864494) (.lf 9940181 9981549)) (.spT (.lf 8850603 8850603) (.lf 9930483 9967002))) (.lf 14349153 14349153)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_27_p5 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩ ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 18765655 18765655) (.lf 20912862 21017767)) (.spT (.lf 18742442 18742442) (.lf 20892439 20987133))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_27_p6 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩ ⟨6277101735386680763835789423208851163405577781055246565376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8836769 8836769) (.lf 9915927 9952544)) (.spT (.lf 8822990 8822990) (.lf 9901416 9938033))) (.lf 14324082 14324082)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_27_p7 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208851163405577781055246565376, 0, true⟩ ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8809268 8809268) (.lf 9891742 9928369)) (.spT (.lf 8795601 8795601) (.lf 9877259 9913886))) (.lf 14299230 14299230)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_27_p8 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩ ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 18719449 18719449) (.lf 20872016 20966641)) (.spT (.lf 18696673 18696673) (.lf 20841472 20946278))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_27_p9 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩ ⟨6277101735386680763835789423208860834812134698088644214784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8781989 8781989) (.lf 9863107 9899989)) (.spT (.lf 8768432 8768432) (.lf 9853475 9885541))) (.lf 14274597 14274597)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_27_p10 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208860834812134698088644214784, 0, true⟩ ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8754930 8754930) (.lf 9839615 9871722)) (.spT (.lf 8741482 8741482) (.lf 9825229 9857336))) (.lf 14250178 14250178)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_27_p11 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩ ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 18674111 18674111) (.lf 20821139 20925846)) (.spT (.lf 18651761 18651761) (.lf 20800835 20905542))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_27 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8949048 8949048) (.lf 10029484 10064288)) (.spT (.lf 8934810 8934810) (.lf 10014814 10049618))) (.lf 14425716 14425716)) (.spT (.spC (.spT (.lf 8920631 8920631) (.lf 10000144 10032829)) (.spT (.lf 8906510 8906510) (.lf 9985502 10018187))) (.lf 14399967 14399967))) (.spC (.spT (.lf 18812751 18812751) (.lf 20950293 21055393)) (.spT (.lf 18789090 18789090) (.lf 20929874 21034974)))) (.spT (.spC (.spT (.spC (.spT (.lf 8892447 8892447) (.lf 9971480 10007984)) (.spT (.lf 8878442 8878442) (.lf 9956888 9993391))) (.lf 14374447 14374447)) (.spT (.spC (.spT (.lf 8864494 8864494) (.lf 9940181 9981549)) (.spT (.lf 8850603 8850603) (.lf 9930483 9967002))) (.lf 14349153 14349153))) (.spC (.spT (.lf 18765655 18765655) (.lf 20912862 21017767)) (.spT (.lf 18742442 18742442) (.lf 20892439 20987133))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8836769 8836769) (.lf 9915927 9952544)) (.spT (.lf 8822990 8822990) (.lf 9901416 9938033))) (.lf 14324082 14324082)) (.spT (.spC (.spT (.lf 8809268 8809268) (.lf 9891742 9928369)) (.spT (.lf 8795601 8795601) (.lf 9877259 9913886))) (.lf 14299230 14299230))) (.spC (.spT (.lf 18719449 18719449) (.lf 20872016 20966641)) (.spT (.lf 18696673 18696673) (.lf 20841472 20946278)))) (.spT (.spC (.spT (.spC (.spT (.lf 8781989 8781989) (.lf 9863107 9899989)) (.spT (.lf 8768432 8768432) (.lf 9853475 9885541))) (.lf 14274597 14274597)) (.spT (.spC (.spT (.lf 8754930 8754930) (.lf 9839615 9871722)) (.spT (.lf 8741482 8741482) (.lf 9825229 9857336))) (.lf 14250178 14250178))) (.spC (.spT (.lf 18674111 18674111) (.lf 20821139 20925846)) (.spT (.lf 18651761 18651761) (.lf 20800835 20905542)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208831820592463946988451266560, 0, true⟩) (by decide +kernel) c4_B0a_sub_27_p0 c4_B0a_sub_27_p1) c4_B0a_sub_27_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208841491999020864021848915968, 0, true⟩) (by decide +kernel) c4_B0a_sub_27_p3 c4_B0a_sub_27_p4) c4_B0a_sub_27_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208851163405577781055246565376, 0, true⟩) (by decide +kernel) c4_B0a_sub_27_p6 c4_B0a_sub_27_p7) c4_B0a_sub_27_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208860834812134698088644214784, 0, true⟩) (by decide +kernel) c4_B0a_sub_27_p9 c4_B0a_sub_27_p10) c4_B0a_sub_27_p11)))

private theorem c4_B0a_sub_28_p0 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208870506218691615122041864192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8728087 8728087) (.lf 9810782 9843995)) (.spT (.lf 8714746 8714746) (.lf 9801215 9834428))) (.lf 14225971 14225971)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_28_p1 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208870506218691615122041864192, 0, true⟩ ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8701459 8701459) (.lf 9786902 9819075)) (.spT (.lf 8688224 8688224) (.lf 9772580 9804753))) (.lf 14201974 14201974)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_28_p2 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 18629620 18629620) (.lf 20780381 20884927)) (.spT (.lf 18607685 18607685) (.lf 20760137 20864683))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_28_p3 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩ ⟨6277101735386680763835789423208880177625248532155439513600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8675042 8675042) (.lf 9758288 9792081)) (.spT (.lf 8661912 8661912) (.lf 9748758 9782551))) (.lf 14178184 14178184)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_28_p4 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208880177625248532155439513600, 0, true⟩ ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8648834 8648834) (.lf 9734933 9770911)) (.spT (.lf 8635807 8635807) (.lf 9720701 9756678))) (.lf 14154598 14154598)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_28_p5 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩ ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 18585955 18585955) (.lf 20743085 20839474)) (.spT (.lf 18564425 18564425) (.lf 20722828 20829345))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_28_p6 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩ ⟨6277101735386680763835789423208889849031805449188837163008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8622832 8622832) (.lf 9706432 9742514)) (.spT (.lf 8609908 8609908) (.lf 9696967 9733049))) (.lf 14131214 14131214)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_28_p7 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208889849031805449188837163008, 0, true⟩ ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8597035 8597035) (.lf 9682750 9717787)) (.spT (.lf 8584212 8584212) (.lf 9668581 9703617))) (.lf 14108031 14108031)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_28_p8 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩ ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 18543095 18543095) (.lf 20699238 20798884)) (.spT (.lf 18521961 18521961) (.lf 20679103 20788817))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_28_p9 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩ ⟨6277101735386680763835789423208899520438362366222234812416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8571439 8571439) (.lf 9659182 9693290)) (.spT (.lf 8558716 8558716) (.lf 9645040 9679147))) (.lf 14085044 14085044)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_28_p10 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208899520438362366222234812416, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8546043 8546043) (.lf 9633530 9667660)) (.spT (.lf 8533419 8533419) (.lf 9619432 9653562))) (.lf 14062252 14062252)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_28_p11 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 18501021 18501021) (.lf 20658820 20758377)) (.spT (.lf 18480274 18480274) (.lf 20628690 20738291))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_28 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8728087 8728087) (.lf 9810782 9843995)) (.spT (.lf 8714746 8714746) (.lf 9801215 9834428))) (.lf 14225971 14225971)) (.spT (.spC (.spT (.lf 8701459 8701459) (.lf 9786902 9819075)) (.spT (.lf 8688224 8688224) (.lf 9772580 9804753))) (.lf 14201974 14201974))) (.spC (.spT (.lf 18629620 18629620) (.lf 20780381 20884927)) (.spT (.lf 18607685 18607685) (.lf 20760137 20864683)))) (.spT (.spC (.spT (.spC (.spT (.lf 8675042 8675042) (.lf 9758288 9792081)) (.spT (.lf 8661912 8661912) (.lf 9748758 9782551))) (.lf 14178184 14178184)) (.spT (.spC (.spT (.lf 8648834 8648834) (.lf 9734933 9770911)) (.spT (.lf 8635807 8635807) (.lf 9720701 9756678))) (.lf 14154598 14154598))) (.spC (.spT (.lf 18585955 18585955) (.lf 20743085 20839474)) (.spT (.lf 18564425 18564425) (.lf 20722828 20829345))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8622832 8622832) (.lf 9706432 9742514)) (.spT (.lf 8609908 8609908) (.lf 9696967 9733049))) (.lf 14131214 14131214)) (.spT (.spC (.spT (.lf 8597035 8597035) (.lf 9682750 9717787)) (.spT (.lf 8584212 8584212) (.lf 9668581 9703617))) (.lf 14108031 14108031))) (.spC (.spT (.lf 18543095 18543095) (.lf 20699238 20798884)) (.spT (.lf 18521961 18521961) (.lf 20679103 20788817)))) (.spT (.spC (.spT (.spC (.spT (.lf 8571439 8571439) (.lf 9659182 9693290)) (.spT (.lf 8558716 8558716) (.lf 9645040 9679147))) (.lf 14085044 14085044)) (.spT (.spC (.spT (.lf 8546043 8546043) (.lf 9633530 9667660)) (.spT (.lf 8533419 8533419) (.lf 9619432 9653562))) (.lf 14062252 14062252))) (.spC (.spT (.lf 18501021 18501021) (.lf 20658820 20758377)) (.spT (.lf 18480274 18480274) (.lf 20628690 20738291)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208870506218691615122041864192, 0, true⟩) (by decide +kernel) c4_B0a_sub_28_p0 c4_B0a_sub_28_p1) c4_B0a_sub_28_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208880177625248532155439513600, 0, true⟩) (by decide +kernel) c4_B0a_sub_28_p3 c4_B0a_sub_28_p4) c4_B0a_sub_28_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208889849031805449188837163008, 0, true⟩) (by decide +kernel) c4_B0a_sub_28_p6 c4_B0a_sub_28_p7) c4_B0a_sub_28_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208899520438362366222234812416, 0, true⟩) (by decide +kernel) c4_B0a_sub_28_p9 c4_B0a_sub_28_p10) c4_B0a_sub_28_p11)))

private theorem c4_B0a_sub_29_p0 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34494521 34494521) (.lf 38433157 38834746)) (.spT (.lf 34321987 34321987) (.lf 38283320 38666180))) (.spC (.spT (.lf 34155401 34155401) (.lf 38097007 38498433)) (.spT (.lf 33994484 33994484) (.lf 37948481 38331340)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_29_p1 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩ ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33838978 33838978) (.lf 37800523 38183672)) (.spT (.lf 33688638 33688638) (.lf 37653153 38036302))) (.spC (.spT (.lf 33543235 33543235) (.lf 37524741 37889603)) (.spT (.lf 33402551 33402551) (.lf 37378446 37761595)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_29_p2 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33266384 33266384) (.lf 37250716 37615782)) (.spT (.lf 33134539 33134539) (.lf 37123581 37488647))) (.spC (.spT (.lf 33006836 33006836) (.lf 36997249 37380327)) (.spT (.lf 32883102 32883102) (.lf 36888964 37253995)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_29_p3 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 32763175 32763175) (.lf 36780957 37128098)) (.spT (.lf 32646900 32646900) (.lf 36673410 37038476))) (.spC (.spT (.lf 32534132 32534132) (.lf 36566073 36913267)) (.spT (.lf 32424733 32424733) (.lf 36459155 36806349)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_29_p4 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 32318572 32318572) (.lf 36361077 36707324)) (.spT (.lf 32215523 32215523) (.lf 36254758 36601005))) (.spC (.spT (.lf 32115470 32115470) (.lf 36166245 36512493)) (.spT (.lf 32018299 32018299) (.lf 36078078 36406692)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_29_p5 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩ ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 31923903 31923903) (.lf 35972961 36318865)) (.spT (.lf 31832181 31832181) (.lf 35902770 36248674))) (.spC (.spT (.lf 31743036 31743036) (.lf 35797654 36143558)) (.spT (.lf 31656376 31656376) (.lf 35727805 36056247)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_29_p6 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 31572112 31572112) (.lf 35658622 35987812)) (.spT (.lf 31490161 31490161) (.lf 35571650 35900840))) (.spC (.spT (.lf 31410443 31410443) (.lf 35502276 35831432)) (.spT (.lf 31332880 31332880) (.lf 35450296 35762125)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_29_p7 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 31257400 31257400) (.lf 35364066 35693146)) (.spT (.lf 31183934 31183934) (.lf 35295063 35606892))) (.spC (.spT (.lf 31112413 31112413) (.lf 35226194 35538024)) (.spT (.lf 31042775 31042775) (.lf 35174644 35486473)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_29 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 34494521 34494521) (.lf 38433157 38834746)) (.spT (.lf 34321987 34321987) (.lf 38283320 38666180))) (.spC (.spT (.lf 34155401 34155401) (.lf 38097007 38498433)) (.spT (.lf 33994484 33994484) (.lf 37948481 38331340)))) (.spC (.spC (.spT (.lf 33838978 33838978) (.lf 37800523 38183672)) (.spT (.lf 33688638 33688638) (.lf 37653153 38036302))) (.spC (.spT (.lf 33543235 33543235) (.lf 37524741 37889603)) (.spT (.lf 33402551 33402551) (.lf 37378446 37761595))))) (.spC (.spC (.spC (.spT (.lf 33266384 33266384) (.lf 37250716 37615782)) (.spT (.lf 33134539 33134539) (.lf 37123581 37488647))) (.spC (.spT (.lf 33006836 33006836) (.lf 36997249 37380327)) (.spT (.lf 32883102 32883102) (.lf 36888964 37253995)))) (.spC (.spC (.spT (.lf 32763175 32763175) (.lf 36780957 37128098)) (.spT (.lf 32646900 32646900) (.lf 36673410 37038476))) (.spC (.spT (.lf 32534132 32534132) (.lf 36566073 36913267)) (.spT (.lf 32424733 32424733) (.lf 36459155 36806349)))))) (.spC (.spC (.spC (.spC (.spT (.lf 32318572 32318572) (.lf 36361077 36707324)) (.spT (.lf 32215523 32215523) (.lf 36254758 36601005))) (.spC (.spT (.lf 32115470 32115470) (.lf 36166245 36512493)) (.spT (.lf 32018299 32018299) (.lf 36078078 36406692)))) (.spC (.spC (.spT (.lf 31923903 31923903) (.lf 35972961 36318865)) (.spT (.lf 31832181 31832181) (.lf 35902770 36248674))) (.spC (.spT (.lf 31743036 31743036) (.lf 35797654 36143558)) (.spT (.lf 31656376 31656376) (.lf 35727805 36056247))))) (.spC (.spC (.spC (.spT (.lf 31572112 31572112) (.lf 35658622 35987812)) (.spT (.lf 31490161 31490161) (.lf 35571650 35900840))) (.spC (.spT (.lf 31410443 31410443) (.lf 35502276 35831432)) (.spT (.lf 31332880 31332880) (.lf 35450296 35762125)))) (.spC (.spC (.spT (.lf 31257400 31257400) (.lf 35364066 35693146)) (.spT (.lf 31183934 31183934) (.lf 35295063 35606892))) (.spC (.spT (.lf 31112413 31112413) (.lf 35226194 35538024)) (.spT (.lf 31042775 31042775) (.lf 35174644 35486473))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩) (by decide +kernel) c4_B0a_sub_29_p0 c4_B0a_sub_29_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩) (by decide +kernel) c4_B0a_sub_29_p2 c4_B0a_sub_29_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩) (by decide +kernel) c4_B0a_sub_29_p4 c4_B0a_sub_29_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩) (by decide +kernel) c4_B0a_sub_29_p6 c4_B0a_sub_29_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8949048 8949048) (.lf 10029484 10064288)) (.spT (.lf 8934810 8934810) (.lf 10014814 10049618))) (.lf 14425716 14425716)) (.spT (.spC (.spT (.lf 8920631 8920631) (.lf 10000144 10032829)) (.spT (.lf 8906510 8906510) (.lf 9985502 10018187))) (.lf 14399967 14399967))) (.spC (.spT (.lf 18812751 18812751) (.lf 20950293 21055393)) (.spT (.lf 18789090 18789090) (.lf 20929874 21034974)))) (.spT (.spC (.spT (.spC (.spT (.lf 8892447 8892447) (.lf 9971480 10007984)) (.spT (.lf 8878442 8878442) (.lf 9956888 9993391))) (.lf 14374447 14374447)) (.spT (.spC (.spT (.lf 8864494 8864494) (.lf 9940181 9981549)) (.spT (.lf 8850603 8850603) (.lf 9930483 9967002))) (.lf 14349153 14349153))) (.spC (.spT (.lf 18765655 18765655) (.lf 20912862 21017767)) (.spT (.lf 18742442 18742442) (.lf 20892439 20987133))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8836769 8836769) (.lf 9915927 9952544)) (.spT (.lf 8822990 8822990) (.lf 9901416 9938033))) (.lf 14324082 14324082)) (.spT (.spC (.spT (.lf 8809268 8809268) (.lf 9891742 9928369)) (.spT (.lf 8795601 8795601) (.lf 9877259 9913886))) (.lf 14299230 14299230))) (.spC (.spT (.lf 18719449 18719449) (.lf 20872016 20966641)) (.spT (.lf 18696673 18696673) (.lf 20841472 20946278)))) (.spT (.spC (.spT (.spC (.spT (.lf 8781989 8781989) (.lf 9863107 9899989)) (.spT (.lf 8768432 8768432) (.lf 9853475 9885541))) (.lf 14274597 14274597)) (.spT (.spC (.spT (.lf 8754930 8754930) (.lf 9839615 9871722)) (.spT (.lf 8741482 8741482) (.lf 9825229 9857336))) (.lf 14250178 14250178))) (.spC (.spT (.lf 18674111 18674111) (.lf 20821139 20925846)) (.spT (.lf 18651761 18651761) (.lf 20800835 20905542)))))) = true) ∧
    (evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8728087 8728087) (.lf 9810782 9843995)) (.spT (.lf 8714746 8714746) (.lf 9801215 9834428))) (.lf 14225971 14225971)) (.spT (.spC (.spT (.lf 8701459 8701459) (.lf 9786902 9819075)) (.spT (.lf 8688224 8688224) (.lf 9772580 9804753))) (.lf 14201974 14201974))) (.spC (.spT (.lf 18629620 18629620) (.lf 20780381 20884927)) (.spT (.lf 18607685 18607685) (.lf 20760137 20864683)))) (.spT (.spC (.spT (.spC (.spT (.lf 8675042 8675042) (.lf 9758288 9792081)) (.spT (.lf 8661912 8661912) (.lf 9748758 9782551))) (.lf 14178184 14178184)) (.spT (.spC (.spT (.lf 8648834 8648834) (.lf 9734933 9770911)) (.spT (.lf 8635807 8635807) (.lf 9720701 9756678))) (.lf 14154598 14154598))) (.spC (.spT (.lf 18585955 18585955) (.lf 20743085 20839474)) (.spT (.lf 18564425 18564425) (.lf 20722828 20829345))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8622832 8622832) (.lf 9706432 9742514)) (.spT (.lf 8609908 8609908) (.lf 9696967 9733049))) (.lf 14131214 14131214)) (.spT (.spC (.spT (.lf 8597035 8597035) (.lf 9682750 9717787)) (.spT (.lf 8584212 8584212) (.lf 9668581 9703617))) (.lf 14108031 14108031))) (.spC (.spT (.lf 18543095 18543095) (.lf 20699238 20798884)) (.spT (.lf 18521961 18521961) (.lf 20679103 20788817)))) (.spT (.spC (.spT (.spC (.spT (.lf 8571439 8571439) (.lf 9659182 9693290)) (.spT (.lf 8558716 8558716) (.lf 9645040 9679147))) (.lf 14085044 14085044)) (.spT (.spC (.spT (.lf 8546043 8546043) (.lf 9633530 9667660)) (.spT (.lf 8533419 8533419) (.lf 9619432 9653562))) (.lf 14062252 14062252))) (.spC (.spT (.lf 18501021 18501021) (.lf 20658820 20758377)) (.spT (.lf 18480274 18480274) (.lf 20628690 20738291)))))) = true) ∧
    (evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 34494521 34494521) (.lf 38433157 38834746)) (.spT (.lf 34321987 34321987) (.lf 38283320 38666180))) (.spC (.spT (.lf 34155401 34155401) (.lf 38097007 38498433)) (.spT (.lf 33994484 33994484) (.lf 37948481 38331340)))) (.spC (.spC (.spT (.lf 33838978 33838978) (.lf 37800523 38183672)) (.spT (.lf 33688638 33688638) (.lf 37653153 38036302))) (.spC (.spT (.lf 33543235 33543235) (.lf 37524741 37889603)) (.spT (.lf 33402551 33402551) (.lf 37378446 37761595))))) (.spC (.spC (.spC (.spT (.lf 33266384 33266384) (.lf 37250716 37615782)) (.spT (.lf 33134539 33134539) (.lf 37123581 37488647))) (.spC (.spT (.lf 33006836 33006836) (.lf 36997249 37380327)) (.spT (.lf 32883102 32883102) (.lf 36888964 37253995)))) (.spC (.spC (.spT (.lf 32763175 32763175) (.lf 36780957 37128098)) (.spT (.lf 32646900 32646900) (.lf 36673410 37038476))) (.spC (.spT (.lf 32534132 32534132) (.lf 36566073 36913267)) (.spT (.lf 32424733 32424733) (.lf 36459155 36806349)))))) (.spC (.spC (.spC (.spC (.spT (.lf 32318572 32318572) (.lf 36361077 36707324)) (.spT (.lf 32215523 32215523) (.lf 36254758 36601005))) (.spC (.spT (.lf 32115470 32115470) (.lf 36166245 36512493)) (.spT (.lf 32018299 32018299) (.lf 36078078 36406692)))) (.spC (.spC (.spT (.lf 31923903 31923903) (.lf 35972961 36318865)) (.spT (.lf 31832181 31832181) (.lf 35902770 36248674))) (.spC (.spT (.lf 31743036 31743036) (.lf 35797654 36143558)) (.spT (.lf 31656376 31656376) (.lf 35727805 36056247))))) (.spC (.spC (.spC (.spT (.lf 31572112 31572112) (.lf 35658622 35987812)) (.spT (.lf 31490161 31490161) (.lf 35571650 35900840))) (.spC (.spT (.lf 31410443 31410443) (.lf 35502276 35831432)) (.spT (.lf 31332880 31332880) (.lf 35450296 35762125)))) (.spC (.spC (.spT (.lf 31257400 31257400) (.lf 35364066 35693146)) (.spT (.lf 31183934 31183934) (.lf 35295063 35606892))) (.spC (.spT (.lf 31112413 31112413) (.lf 35226194 35538024)) (.spT (.lf 31042775 31042775) (.lf 35174644 35486473))))))) = true) :=
  ⟨c4_B0a_sub_27, c4_B0a_sub_28, c4_B0a_sub_29⟩

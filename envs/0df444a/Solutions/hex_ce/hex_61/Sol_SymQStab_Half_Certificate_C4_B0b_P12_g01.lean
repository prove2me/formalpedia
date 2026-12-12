-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0b_P12_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:14:44.490767+00:00
-- url     : https://prove2.me/submissions/be40ca8d-7c15-444c-80be-8a00dbd7a82f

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

private theorem c4_B0b_sub_192_p0 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423236835378278017217191345127424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14496782 14496782) (.lf 15806058 15882073)) (.spT (.lf 14490433 14490433) (.lf 15806058 15882073))) (.lf 21241753 21241753)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_192_p1 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423236835378278017217191345127424, 0, true⟩ ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14484114 14484114) (.lf 15790615 15866645)) (.spT (.lf 14477825 14477825) (.lf 15790615 15866645))) (.lf 21223231 21223231)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_192_p2 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26640272 26640272) (.lf 29241569 29418741)) (.spT (.lf 26617044 26617044) (.lf 29227277 29390157))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_192_p3 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩ ⟨6277101735386680763835789423236990120782927889725707517952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14471566 14471566) (.lf 15773916 15854164)) (.spT (.lf 14465336 14465336) (.lf 15773916 15854164))) (.lf 21204884 21204884)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_192_p4 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423236990120782927889725707517952, 0, true⟩ ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14459136 14459136) (.lf 15766244 15838805)) (.spT (.lf 14452965 14452965) (.lf 15758542 15838805))) (.lf 21186710 21186710)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_192_p5 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩ ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26594033 26594033) (.lf 29195006 29358927)) (.spT (.lf 26571241 26571241) (.lf 29180764 29330444))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_192_p6 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩ ⟨6277101735386680763835789423237144863287838562260069908480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14446824 14446824) (.lf 15752113 15828295)) (.spT (.lf 14440712 14440712) (.lf 15736715 15812897))) (.lf 21168709 21168709)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_192_p7 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423237144863287838562260069908480, 0, true⟩ ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14434629 14434629) (.lf 15736722 15812919)) (.spT (.lf 14428575 14428575) (.lf 15736722 15812919))) (.lf 21150879 21150879)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_192_p8 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩ ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26548664 26548664) (.lf 29156012 29304520)) (.spT (.lf 26526303 26526303) (.lf 29127525 29290276))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_192_p9 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩ ⟨6277101735386680763835789423237299605792749234794432299008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14422551 14422551) (.lf 15721377 15797630)) (.spT (.lf 14416555 14416555) (.lf 15721377 15797630))) (.lf 21133219 21133219)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_192_p10 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423237299605792749234794432299008, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14410589 14410589) (.lf 15713685 15789954)) (.spT (.lf 14404651 14404651) (.lf 15706009 15782278))) (.lf 21115730 21115730)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_192_p11 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26504155 26504155) (.lf 29099122 29261811)) (.spT (.lf 26482221 26482221) (.lf 29070677 29233366))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_192 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14496782 14496782) (.lf 15806058 15882073)) (.spT (.lf 14490433 14490433) (.lf 15806058 15882073))) (.lf 21241753 21241753)) (.spT (.spC (.spT (.lf 14484114 14484114) (.lf 15790615 15866645)) (.spT (.lf 14477825 14477825) (.lf 15790615 15866645))) (.lf 21223231 21223231))) (.spC (.spT (.lf 26640272 26640272) (.lf 29241569 29418741)) (.spT (.lf 26617044 26617044) (.lf 29227277 29390157)))) (.spT (.spC (.spT (.spC (.spT (.lf 14471566 14471566) (.lf 15773916 15854164)) (.spT (.lf 14465336 14465336) (.lf 15773916 15854164))) (.lf 21204884 21204884)) (.spT (.spC (.spT (.lf 14459136 14459136) (.lf 15766244 15838805)) (.spT (.lf 14452965 14452965) (.lf 15758542 15838805))) (.lf 21186710 21186710))) (.spC (.spT (.lf 26594033 26594033) (.lf 29195006 29358927)) (.spT (.lf 26571241 26571241) (.lf 29180764 29330444))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14446824 14446824) (.lf 15752113 15828295)) (.spT (.lf 14440712 14440712) (.lf 15736715 15812897))) (.lf 21168709 21168709)) (.spT (.spC (.spT (.lf 14434629 14434629) (.lf 15736722 15812919)) (.spT (.lf 14428575 14428575) (.lf 15736722 15812919))) (.lf 21150879 21150879))) (.spC (.spT (.lf 26548664 26548664) (.lf 29156012 29304520)) (.spT (.lf 26526303 26526303) (.lf 29127525 29290276)))) (.spT (.spC (.spT (.spC (.spT (.lf 14422551 14422551) (.lf 15721377 15797630)) (.spT (.lf 14416555 14416555) (.lf 15721377 15797630))) (.lf 21133219 21133219)) (.spT (.spC (.spT (.lf 14410589 14410589) (.lf 15713685 15789954)) (.spT (.lf 14404651 14404651) (.lf 15706009 15782278))) (.lf 21115730 21115730))) (.spC (.spT (.lf 26504155 26504155) (.lf 29099122 29261811)) (.spT (.lf 26482221 26482221) (.lf 29070677 29233366)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236835378278017217191345127424, 0, true⟩) (by decide +kernel) c4_B0b_sub_192_p0 c4_B0b_sub_192_p1) c4_B0b_sub_192_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236990120782927889725707517952, 0, true⟩) (by decide +kernel) c4_B0b_sub_192_p3 c4_B0b_sub_192_p4) c4_B0b_sub_192_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237144863287838562260069908480, 0, true⟩) (by decide +kernel) c4_B0b_sub_192_p6 c4_B0b_sub_192_p7) c4_B0b_sub_192_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237299605792749234794432299008, 0, true⟩) (by decide +kernel) c4_B0b_sub_192_p9 c4_B0b_sub_192_p10) c4_B0b_sub_192_p11)))

private theorem c4_B0b_sub_193_p0 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42660282 42660282) (.lf 54136218 54136218)) (.spT (.lf 42546998 42546998) (.lf 53992459 53992459))) (.spC (.spT (.lf 42435591 42435591) (.lf 53851084 53851084)) (.spT (.lf 42326035 42326035) (.lf 53712056 53712056)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_193_p1 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42218301 42218301) (.lf 53575340 53575340)) (.spT (.lf 42112363 42112363) (.lf 53440904 53440904))) (.spC (.spT (.lf 42008194 42008194) (.lf 53308714 53308714)) (.spT (.lf 41905770 41905770) (.lf 53178737 53178737)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_193_p2 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41805066 41805066) (.lf 53050943 53050943)) (.spT (.lf 41706058 41706058) (.lf 52925300 52925300))) (.spC (.spT (.lf 41608721 41608721) (.lf 52801780 52801780)) (.spT (.lf 41513034 41513034) (.lf 52680352 52680352)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_193_p3 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41418974 41418974) (.lf 52560989 52560989)) (.spT (.lf 41326519 41326519) (.lf 52443663 52443663))) (.spC (.spT (.lf 41235648 41235648) (.lf 52328347 52328347)) (.spT (.lf 41146340 41146340) (.lf 52215015 52215015)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_193_p4 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41058575 41058575) (.lf 52103640 52103640)) (.spT (.lf 40972333 40972333) (.lf 51994199 51994199))) (.spC (.spT (.lf 40887596 40887596) (.lf 51886666 51886666)) (.spT (.lf 40804343 40804343) (.lf 51781018 51781018)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_193_p5 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40722557 40722557) (.lf 51677231 51677231)) (.spT (.lf 40642221 40642221) (.lf 51575283 51575283))) (.spC (.spT (.lf 40563316 40563316) (.lf 51475153 51475153)) (.spT (.lf 40485826 40485826) (.lf 51376817 51376817)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_193_p6 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40409734 40409734) (.lf 51280256 51280256)) (.spT (.lf 40335024 40335024) (.lf 51185449 51185449))) (.spC (.spT (.lf 40261681 40261681) (.lf 51092375 51092375)) (.spT (.lf 40189688 40189688) (.lf 51001016 51001016)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_193_p7 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40119031 40119031) (.lf 50911352 50911352)) (.spT (.lf 40049696 40049696) (.lf 50823364 50823364))) (.spC (.spT (.lf 39981667 39981667) (.lf 50737036 50737036)) (.spT (.lf 39914932 39914932) (.lf 50652348 50652348)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_193 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 42660282 42660282) (.lf 54136218 54136218)) (.spT (.lf 42546998 42546998) (.lf 53992459 53992459))) (.spC (.spT (.lf 42435591 42435591) (.lf 53851084 53851084)) (.spT (.lf 42326035 42326035) (.lf 53712056 53712056)))) (.spC (.spC (.spT (.lf 42218301 42218301) (.lf 53575340 53575340)) (.spT (.lf 42112363 42112363) (.lf 53440904 53440904))) (.spC (.spT (.lf 42008194 42008194) (.lf 53308714 53308714)) (.spT (.lf 41905770 41905770) (.lf 53178737 53178737))))) (.spC (.spC (.spC (.spT (.lf 41805066 41805066) (.lf 53050943 53050943)) (.spT (.lf 41706058 41706058) (.lf 52925300 52925300))) (.spC (.spT (.lf 41608721 41608721) (.lf 52801780 52801780)) (.spT (.lf 41513034 41513034) (.lf 52680352 52680352)))) (.spC (.spC (.spT (.lf 41418974 41418974) (.lf 52560989 52560989)) (.spT (.lf 41326519 41326519) (.lf 52443663 52443663))) (.spC (.spT (.lf 41235648 41235648) (.lf 52328347 52328347)) (.spT (.lf 41146340 41146340) (.lf 52215015 52215015)))))) (.spC (.spC (.spC (.spC (.spT (.lf 41058575 41058575) (.lf 52103640 52103640)) (.spT (.lf 40972333 40972333) (.lf 51994199 51994199))) (.spC (.spT (.lf 40887596 40887596) (.lf 51886666 51886666)) (.spT (.lf 40804343 40804343) (.lf 51781018 51781018)))) (.spC (.spC (.spT (.lf 40722557 40722557) (.lf 51677231 51677231)) (.spT (.lf 40642221 40642221) (.lf 51575283 51575283))) (.spC (.spT (.lf 40563316 40563316) (.lf 51475153 51475153)) (.spT (.lf 40485826 40485826) (.lf 51376817 51376817))))) (.spC (.spC (.spC (.spT (.lf 40409734 40409734) (.lf 51280256 51280256)) (.spT (.lf 40335024 40335024) (.lf 51185449 51185449))) (.spC (.spT (.lf 40261681 40261681) (.lf 51092375 51092375)) (.spT (.lf 40189688 40189688) (.lf 51001016 51001016)))) (.spC (.spC (.spT (.lf 40119031 40119031) (.lf 50911352 50911352)) (.spT (.lf 40049696 40049696) (.lf 50823364 50823364))) (.spC (.spT (.lf 39981667 39981667) (.lf 50737036 50737036)) (.spT (.lf 39914932 39914932) (.lf 50652348 50652348))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩) (by decide +kernel) c4_B0b_sub_193_p0 c4_B0b_sub_193_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩) (by decide +kernel) c4_B0b_sub_193_p2 c4_B0b_sub_193_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩) (by decide +kernel) c4_B0b_sub_193_p4 c4_B0b_sub_193_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩) (by decide +kernel) c4_B0b_sub_193_p6 c4_B0b_sub_193_p7)))

private theorem c4_B0b_sub_194_p0 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 65612154 65612154) (.lf 70969593 71705531)) (.spT (.lf 65437921 65437921) (.lf 70762079 71498017))) (.lf 94176262 94176262)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_194_p1 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 65266576 65266576) (.lf 70589320 71285965)) (.spT (.lf 65098077 65098077) (.lf 70417235 71113880))) (.lf 93683711 93683711)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_194_p2 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 64932380 64932380) (.lf 70211598 70909021)) (.spT (.lf 64769446 64769446) (.lf 70074600 70772023))) (.lf 93207397 93207397)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_194_p3 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 64609233 64609233) (.lf 69869770 70567812)) (.spT (.lf 64451704 64451704) (.lf 69733439 70363315))) (.lf 92746848 92746848)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_194_p4 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 64296819 64296819) (.lf 69564822 70218174)) (.spT (.lf 64144543 64144543) (.lf 69395234 70048587))) (.lf 92301615 92301615)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_194_p5 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 63994838 63994838) (.lf 69259829 69879724)) (.spT (.lf 63847670 63847670) (.lf 69124687 69744583))) (.lf 91871272 91871272)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_194_p6 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 63703004 63703004) (.lf 68921643 69542228)) (.spT (.lf 63560807 63560807) (.lf 68787162 69374126))) (.lf 91455413 91455413)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_194_p7 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 63421046 63421046) (.lf 68619650 69229798)) (.spT (.lf 63283689 63283689) (.lf 68519231 69095906))) (.lf 91053655 91053655)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_194_p8 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 63148705 63148705) (.lf 68354715 68933734)) (.spT (.lf 63016064 63016064) (.lf 68221405 68767096))) (.lf 90665629 90665629)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_194_p9 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 62885736 62885736) (.lf 68055028 68629099)) (.spT (.lf 62757692 62757692) (.lf 67955435 68496309))) (.lf 90290987 90290987)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_194_p10 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 62631905 62631905) (.lf 67789704 68364118)) (.spT (.lf 62508346 62508346) (.lf 67690499 68198777))) (.lf 89929397 89929397)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_194_p11 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 62386989 62386989) (.lf 67525417 68061854)) (.spT (.lf 62267808 62267808) (.lf 67426599 67930097))) (.lf 89580545 89580545)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_194_p12 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 62150778 62150778) (.lf 67295597 67805030)) (.spT (.lf 62035873 62035873) (.lf 67197116 67673722))) (.lf 89244128 89244128)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_194_p13 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 61923069 61923069) (.lf 67066031 67543009)) (.spT (.lf 61812343 61812343) (.lf 66967886 67444864))) (.lf 88919863 88919863)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_194_p14 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 61703672 61703672) (.lf 66837136 67309180)) (.spT (.lf 61597033 61597033) (.lf 66739325 67178766))) (.lf 88607476 88607476)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_194_p15 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 61492404 61492404) (.lf 66609134 67048944)) (.spT (.lf 61389764 61389764) (.lf 66511657 66951467))) (.lf 88306710 88306710)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_194 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 65612154 65612154) (.lf 70969593 71705531)) (.spT (.lf 65437921 65437921) (.lf 70762079 71498017))) (.lf 94176262 94176262)) (.spT (.spC (.spT (.lf 65266576 65266576) (.lf 70589320 71285965)) (.spT (.lf 65098077 65098077) (.lf 70417235 71113880))) (.lf 93683711 93683711))) (.spC (.spT (.spC (.spT (.lf 64932380 64932380) (.lf 70211598 70909021)) (.spT (.lf 64769446 64769446) (.lf 70074600 70772023))) (.lf 93207397 93207397)) (.spT (.spC (.spT (.lf 64609233 64609233) (.lf 69869770 70567812)) (.spT (.lf 64451704 64451704) (.lf 69733439 70363315))) (.lf 92746848 92746848)))) (.spC (.spC (.spT (.spC (.spT (.lf 64296819 64296819) (.lf 69564822 70218174)) (.spT (.lf 64144543 64144543) (.lf 69395234 70048587))) (.lf 92301615 92301615)) (.spT (.spC (.spT (.lf 63994838 63994838) (.lf 69259829 69879724)) (.spT (.lf 63847670 63847670) (.lf 69124687 69744583))) (.lf 91871272 91871272))) (.spC (.spT (.spC (.spT (.lf 63703004 63703004) (.lf 68921643 69542228)) (.spT (.lf 63560807 63560807) (.lf 68787162 69374126))) (.lf 91455413 91455413)) (.spT (.spC (.spT (.lf 63421046 63421046) (.lf 68619650 69229798)) (.spT (.lf 63283689 63283689) (.lf 68519231 69095906))) (.lf 91053655 91053655))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 63148705 63148705) (.lf 68354715 68933734)) (.spT (.lf 63016064 63016064) (.lf 68221405 68767096))) (.lf 90665629 90665629)) (.spT (.spC (.spT (.lf 62885736 62885736) (.lf 68055028 68629099)) (.spT (.lf 62757692 62757692) (.lf 67955435 68496309))) (.lf 90290987 90290987))) (.spC (.spT (.spC (.spT (.lf 62631905 62631905) (.lf 67789704 68364118)) (.spT (.lf 62508346 62508346) (.lf 67690499 68198777))) (.lf 89929397 89929397)) (.spT (.spC (.spT (.lf 62386989 62386989) (.lf 67525417 68061854)) (.spT (.lf 62267808 62267808) (.lf 67426599 67930097))) (.lf 89580545 89580545)))) (.spC (.spC (.spT (.spC (.spT (.lf 62150778 62150778) (.lf 67295597 67805030)) (.spT (.lf 62035873 62035873) (.lf 67197116 67673722))) (.lf 89244128 89244128)) (.spT (.spC (.spT (.lf 61923069 61923069) (.lf 67066031 67543009)) (.spT (.lf 61812343 61812343) (.lf 66967886 67444864))) (.lf 88919863 88919863))) (.spC (.spT (.spC (.spT (.lf 61703672 61703672) (.lf 66837136 67309180)) (.spT (.lf 61597033 61597033) (.lf 66739325 67178766))) (.lf 88607476 88607476)) (.spT (.spC (.spT (.lf 61492404 61492404) (.lf 66609134 67048944)) (.spT (.lf 61389764 61389764) (.lf 66511657 66951467))) (.lf 88306710 88306710)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩) (by decide +kernel) c4_B0b_sub_194_p0 c4_B0b_sub_194_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩) (by decide +kernel) c4_B0b_sub_194_p2 c4_B0b_sub_194_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩) (by decide +kernel) c4_B0b_sub_194_p4 c4_B0b_sub_194_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩) (by decide +kernel) c4_B0b_sub_194_p6 c4_B0b_sub_194_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩) (by decide +kernel) c4_B0b_sub_194_p8 c4_B0b_sub_194_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩) (by decide +kernel) c4_B0b_sub_194_p10 c4_B0b_sub_194_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩) (by decide +kernel) c4_B0b_sub_194_p12 c4_B0b_sub_194_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩) (by decide +kernel) c4_B0b_sub_194_p14 c4_B0b_sub_194_p15))))

private theorem c4_B0b_sub_195_p0 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 117097532 117097532) (.lf 127591990 129295085)) (.spT (.lf 116485101 116485101) (.lf 127033192 128612111))) (.lf 173940827 173940827)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_195_p1 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 115892858 115892858) (.lf 126317390 127918880)) (.spT (.lf 115320217 115320217) (.lf 125638596 127301794))) (.lf 172176480 172176480)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_195_p2 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 114766620 114766620) (.lf 125109021 126630335)) (.spT (.lf 114231538 114231538) (.lf 124620791 126020047))) (.lf 170527270 170527270)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_195_p3 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 113714465 113714465) (.lf 124014773 125438846)) (.spT (.lf 113214923 113214923) (.lf 123530813 124833896))) (.lf 168986874 168986874)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_195_p4 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 112732457 112732457) (.lf 122976417 124363109)) (.spT (.lf 112266632 112266632) (.lf 122495570 123762051))) (.lf 167549578 167549578)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_195_p5 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 111817036 111817036) (.lf 121994367 123256800)) (.spT (.lf 111383278 111383278) (.lf 121638006 122781652))) (.lf 166210209 166210209)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_195_p6 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 110964982 110964982) (.lf 121104739 122300232)) (.spT (.lf 110561794 110561794) (.lf 120750977 121828548))) (.lf 164964089 164964089)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_195_p7 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 110173377 110173377) (.lf 120397214 121455740)) (.spT (.lf 109799408 109799408) (.lf 119928743 120987268))) (.lf 163806980 163806980)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_195 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 117097532 117097532) (.lf 127591990 129295085)) (.spT (.lf 116485101 116485101) (.lf 127033192 128612111))) (.lf 173940827 173940827)) (.spT (.spC (.spT (.lf 115892858 115892858) (.lf 126317390 127918880)) (.spT (.lf 115320217 115320217) (.lf 125638596 127301794))) (.lf 172176480 172176480))) (.spC (.spT (.spC (.spT (.lf 114766620 114766620) (.lf 125109021 126630335)) (.spT (.lf 114231538 114231538) (.lf 124620791 126020047))) (.lf 170527270 170527270)) (.spT (.spC (.spT (.lf 113714465 113714465) (.lf 124014773 125438846)) (.spT (.lf 113214923 113214923) (.lf 123530813 124833896))) (.lf 168986874 168986874)))) (.spC (.spC (.spT (.spC (.spT (.lf 112732457 112732457) (.lf 122976417 124363109)) (.spT (.lf 112266632 112266632) (.lf 122495570 123762051))) (.lf 167549578 167549578)) (.spT (.spC (.spT (.lf 111817036 111817036) (.lf 121994367 123256800)) (.spT (.lf 111383278 111383278) (.lf 121638006 122781652))) (.lf 166210209 166210209))) (.spC (.spT (.spC (.spT (.lf 110964982 110964982) (.lf 121104739 122300232)) (.spT (.lf 110561794 110561794) (.lf 120750977 121828548))) (.lf 164964089 164964089)) (.spT (.spC (.spT (.lf 110173377 110173377) (.lf 120397214 121455740)) (.spT (.lf 109799408 109799408) (.lf 119928743 120987268))) (.lf 163806980 163806980))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩) (by decide +kernel) c4_B0b_sub_195_p0 c4_B0b_sub_195_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩) (by decide +kernel) c4_B0b_sub_195_p2 c4_B0b_sub_195_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩) (by decide +kernel) c4_B0b_sub_195_p4 c4_B0b_sub_195_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩) (by decide +kernel) c4_B0b_sub_195_p6 c4_B0b_sub_195_p7)))

private theorem c4_B0b_sub_196_p0 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 219662485 219662485) (.lf 239978501 244305974)) (.spT (.lf 217434366 217434366) (.lf 237415624 241743097))) (.spC (.lf 327702312 334797540) (.lf 325782181 333517453))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_196_p1 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 215351648 215351648) (.lf 235424751 239549978)) (.spT (.lf 213406348 213406348) (.lf 233134627 237030842))) (.spC (.lf 321363776 327889393) (.lf 320422280 326947897))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_196_p2 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 211591247 211591247) (.lf 231560247 235118968)) (.spT (.lf 209899816 209899816) (.lf 229530994 233089716))) (.spC (.lf 316396359 322092893) (.lf 315469416 321165951))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_196_p3 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 208326143 208326143) (.lf 228196512 231196682)) (.spT (.lf 206864880 206864880) (.lf 226639616 229417372))) (.spC (.lf 312104160 316990728) (.lf 312104160 316990728))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_196 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 219662485 219662485) (.lf 239978501 244305974)) (.spT (.lf 217434366 217434366) (.lf 237415624 241743097))) (.spC (.lf 327702312 334797540) (.lf 325782181 333517453))) (.spT (.spC (.spT (.lf 215351648 215351648) (.lf 235424751 239549978)) (.spT (.lf 213406348 213406348) (.lf 233134627 237030842))) (.spC (.lf 321363776 327889393) (.lf 320422280 326947897)))) (.spC (.spT (.spC (.spT (.lf 211591247 211591247) (.lf 231560247 235118968)) (.spT (.lf 209899816 209899816) (.lf 229530994 233089716))) (.spC (.lf 316396359 322092893) (.lf 315469416 321165951))) (.spT (.spC (.spT (.lf 208326143 208326143) (.lf 228196512 231196682)) (.spT (.lf 206864880 206864880) (.lf 226639616 229417372))) (.spC (.lf 312104160 316990728) (.lf 312104160 316990728))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) c4_B0b_sub_196_p0 c4_B0b_sub_196_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) c4_B0b_sub_196_p2 c4_B0b_sub_196_p3))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14496782 14496782) (.lf 15806058 15882073)) (.spT (.lf 14490433 14490433) (.lf 15806058 15882073))) (.lf 21241753 21241753)) (.spT (.spC (.spT (.lf 14484114 14484114) (.lf 15790615 15866645)) (.spT (.lf 14477825 14477825) (.lf 15790615 15866645))) (.lf 21223231 21223231))) (.spC (.spT (.lf 26640272 26640272) (.lf 29241569 29418741)) (.spT (.lf 26617044 26617044) (.lf 29227277 29390157)))) (.spT (.spC (.spT (.spC (.spT (.lf 14471566 14471566) (.lf 15773916 15854164)) (.spT (.lf 14465336 14465336) (.lf 15773916 15854164))) (.lf 21204884 21204884)) (.spT (.spC (.spT (.lf 14459136 14459136) (.lf 15766244 15838805)) (.spT (.lf 14452965 14452965) (.lf 15758542 15838805))) (.lf 21186710 21186710))) (.spC (.spT (.lf 26594033 26594033) (.lf 29195006 29358927)) (.spT (.lf 26571241 26571241) (.lf 29180764 29330444))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14446824 14446824) (.lf 15752113 15828295)) (.spT (.lf 14440712 14440712) (.lf 15736715 15812897))) (.lf 21168709 21168709)) (.spT (.spC (.spT (.lf 14434629 14434629) (.lf 15736722 15812919)) (.spT (.lf 14428575 14428575) (.lf 15736722 15812919))) (.lf 21150879 21150879))) (.spC (.spT (.lf 26548664 26548664) (.lf 29156012 29304520)) (.spT (.lf 26526303 26526303) (.lf 29127525 29290276)))) (.spT (.spC (.spT (.spC (.spT (.lf 14422551 14422551) (.lf 15721377 15797630)) (.spT (.lf 14416555 14416555) (.lf 15721377 15797630))) (.lf 21133219 21133219)) (.spT (.spC (.spT (.lf 14410589 14410589) (.lf 15713685 15789954)) (.spT (.lf 14404651 14404651) (.lf 15706009 15782278))) (.lf 21115730 21115730))) (.spC (.spT (.lf 26504155 26504155) (.lf 29099122 29261811)) (.spT (.lf 26482221 26482221) (.lf 29070677 29233366)))))) = true) ∧
    (evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 42660282 42660282) (.lf 54136218 54136218)) (.spT (.lf 42546998 42546998) (.lf 53992459 53992459))) (.spC (.spT (.lf 42435591 42435591) (.lf 53851084 53851084)) (.spT (.lf 42326035 42326035) (.lf 53712056 53712056)))) (.spC (.spC (.spT (.lf 42218301 42218301) (.lf 53575340 53575340)) (.spT (.lf 42112363 42112363) (.lf 53440904 53440904))) (.spC (.spT (.lf 42008194 42008194) (.lf 53308714 53308714)) (.spT (.lf 41905770 41905770) (.lf 53178737 53178737))))) (.spC (.spC (.spC (.spT (.lf 41805066 41805066) (.lf 53050943 53050943)) (.spT (.lf 41706058 41706058) (.lf 52925300 52925300))) (.spC (.spT (.lf 41608721 41608721) (.lf 52801780 52801780)) (.spT (.lf 41513034 41513034) (.lf 52680352 52680352)))) (.spC (.spC (.spT (.lf 41418974 41418974) (.lf 52560989 52560989)) (.spT (.lf 41326519 41326519) (.lf 52443663 52443663))) (.spC (.spT (.lf 41235648 41235648) (.lf 52328347 52328347)) (.spT (.lf 41146340 41146340) (.lf 52215015 52215015)))))) (.spC (.spC (.spC (.spC (.spT (.lf 41058575 41058575) (.lf 52103640 52103640)) (.spT (.lf 40972333 40972333) (.lf 51994199 51994199))) (.spC (.spT (.lf 40887596 40887596) (.lf 51886666 51886666)) (.spT (.lf 40804343 40804343) (.lf 51781018 51781018)))) (.spC (.spC (.spT (.lf 40722557 40722557) (.lf 51677231 51677231)) (.spT (.lf 40642221 40642221) (.lf 51575283 51575283))) (.spC (.spT (.lf 40563316 40563316) (.lf 51475153 51475153)) (.spT (.lf 40485826 40485826) (.lf 51376817 51376817))))) (.spC (.spC (.spC (.spT (.lf 40409734 40409734) (.lf 51280256 51280256)) (.spT (.lf 40335024 40335024) (.lf 51185449 51185449))) (.spC (.spT (.lf 40261681 40261681) (.lf 51092375 51092375)) (.spT (.lf 40189688 40189688) (.lf 51001016 51001016)))) (.spC (.spC (.spT (.lf 40119031 40119031) (.lf 50911352 50911352)) (.spT (.lf 40049696 40049696) (.lf 50823364 50823364))) (.spC (.spT (.lf 39981667 39981667) (.lf 50737036 50737036)) (.spT (.lf 39914932 39914932) (.lf 50652348 50652348))))))) = true) ∧
    (evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 65612154 65612154) (.lf 70969593 71705531)) (.spT (.lf 65437921 65437921) (.lf 70762079 71498017))) (.lf 94176262 94176262)) (.spT (.spC (.spT (.lf 65266576 65266576) (.lf 70589320 71285965)) (.spT (.lf 65098077 65098077) (.lf 70417235 71113880))) (.lf 93683711 93683711))) (.spC (.spT (.spC (.spT (.lf 64932380 64932380) (.lf 70211598 70909021)) (.spT (.lf 64769446 64769446) (.lf 70074600 70772023))) (.lf 93207397 93207397)) (.spT (.spC (.spT (.lf 64609233 64609233) (.lf 69869770 70567812)) (.spT (.lf 64451704 64451704) (.lf 69733439 70363315))) (.lf 92746848 92746848)))) (.spC (.spC (.spT (.spC (.spT (.lf 64296819 64296819) (.lf 69564822 70218174)) (.spT (.lf 64144543 64144543) (.lf 69395234 70048587))) (.lf 92301615 92301615)) (.spT (.spC (.spT (.lf 63994838 63994838) (.lf 69259829 69879724)) (.spT (.lf 63847670 63847670) (.lf 69124687 69744583))) (.lf 91871272 91871272))) (.spC (.spT (.spC (.spT (.lf 63703004 63703004) (.lf 68921643 69542228)) (.spT (.lf 63560807 63560807) (.lf 68787162 69374126))) (.lf 91455413 91455413)) (.spT (.spC (.spT (.lf 63421046 63421046) (.lf 68619650 69229798)) (.spT (.lf 63283689 63283689) (.lf 68519231 69095906))) (.lf 91053655 91053655))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 63148705 63148705) (.lf 68354715 68933734)) (.spT (.lf 63016064 63016064) (.lf 68221405 68767096))) (.lf 90665629 90665629)) (.spT (.spC (.spT (.lf 62885736 62885736) (.lf 68055028 68629099)) (.spT (.lf 62757692 62757692) (.lf 67955435 68496309))) (.lf 90290987 90290987))) (.spC (.spT (.spC (.spT (.lf 62631905 62631905) (.lf 67789704 68364118)) (.spT (.lf 62508346 62508346) (.lf 67690499 68198777))) (.lf 89929397 89929397)) (.spT (.spC (.spT (.lf 62386989 62386989) (.lf 67525417 68061854)) (.spT (.lf 62267808 62267808) (.lf 67426599 67930097))) (.lf 89580545 89580545)))) (.spC (.spC (.spT (.spC (.spT (.lf 62150778 62150778) (.lf 67295597 67805030)) (.spT (.lf 62035873 62035873) (.lf 67197116 67673722))) (.lf 89244128 89244128)) (.spT (.spC (.spT (.lf 61923069 61923069) (.lf 67066031 67543009)) (.spT (.lf 61812343 61812343) (.lf 66967886 67444864))) (.lf 88919863 88919863))) (.spC (.spT (.spC (.spT (.lf 61703672 61703672) (.lf 66837136 67309180)) (.spT (.lf 61597033 61597033) (.lf 66739325 67178766))) (.lf 88607476 88607476)) (.spT (.spC (.spT (.lf 61492404 61492404) (.lf 66609134 67048944)) (.spT (.lf 61389764 61389764) (.lf 66511657 66951467))) (.lf 88306710 88306710)))))) = true) ∧
    (evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 117097532 117097532) (.lf 127591990 129295085)) (.spT (.lf 116485101 116485101) (.lf 127033192 128612111))) (.lf 173940827 173940827)) (.spT (.spC (.spT (.lf 115892858 115892858) (.lf 126317390 127918880)) (.spT (.lf 115320217 115320217) (.lf 125638596 127301794))) (.lf 172176480 172176480))) (.spC (.spT (.spC (.spT (.lf 114766620 114766620) (.lf 125109021 126630335)) (.spT (.lf 114231538 114231538) (.lf 124620791 126020047))) (.lf 170527270 170527270)) (.spT (.spC (.spT (.lf 113714465 113714465) (.lf 124014773 125438846)) (.spT (.lf 113214923 113214923) (.lf 123530813 124833896))) (.lf 168986874 168986874)))) (.spC (.spC (.spT (.spC (.spT (.lf 112732457 112732457) (.lf 122976417 124363109)) (.spT (.lf 112266632 112266632) (.lf 122495570 123762051))) (.lf 167549578 167549578)) (.spT (.spC (.spT (.lf 111817036 111817036) (.lf 121994367 123256800)) (.spT (.lf 111383278 111383278) (.lf 121638006 122781652))) (.lf 166210209 166210209))) (.spC (.spT (.spC (.spT (.lf 110964982 110964982) (.lf 121104739 122300232)) (.spT (.lf 110561794 110561794) (.lf 120750977 121828548))) (.lf 164964089 164964089)) (.spT (.spC (.spT (.lf 110173377 110173377) (.lf 120397214 121455740)) (.spT (.lf 109799408 109799408) (.lf 119928743 120987268))) (.lf 163806980 163806980))))) = true) ∧
    (evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 219662485 219662485) (.lf 239978501 244305974)) (.spT (.lf 217434366 217434366) (.lf 237415624 241743097))) (.spC (.lf 327702312 334797540) (.lf 325782181 333517453))) (.spT (.spC (.spT (.lf 215351648 215351648) (.lf 235424751 239549978)) (.spT (.lf 213406348 213406348) (.lf 233134627 237030842))) (.spC (.lf 321363776 327889393) (.lf 320422280 326947897)))) (.spC (.spT (.spC (.spT (.lf 211591247 211591247) (.lf 231560247 235118968)) (.spT (.lf 209899816 209899816) (.lf 229530994 233089716))) (.spC (.lf 316396359 322092893) (.lf 315469416 321165951))) (.spT (.spC (.spT (.lf 208326143 208326143) (.lf 228196512 231196682)) (.spT (.lf 206864880 206864880) (.lf 226639616 229417372))) (.spC (.lf 312104160 316990728) (.lf 312104160 316990728))))) = true) :=
  ⟨c4_B0b_sub_192, c4_B0b_sub_193, c4_B0b_sub_194, c4_B0b_sub_195, c4_B0b_sub_196⟩

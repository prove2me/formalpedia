-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0c_P11_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:14:10.286577+00:00
-- url     : https://prove2.me/submissions/83999917-1716-4574-96be-f5d14ed72c8d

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

private theorem c4_B0c_sub_189_p0 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423237454348297659907328794689536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15403748 15403748) (.lf 16676706 16806739)) (.spT (.lf 15397457 15397457) (.lf 16668559 16798592))) (.lf 22134626 22134626)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_189_p1 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423237454348297659907328794689536, 0, true⟩ ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15391197 15391197) (.lf 16665953 16790464)) (.spT (.lf 15384967 15384967) (.lf 16657820 16782330))) (.lf 22116631 22116631)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_189_p2 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27521848 27521848) (.lf 30075809 30323844)) (.spT (.lf 27499473 27499473) (.lf 30046452 30294487))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_189_p3 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩ ⟨6277101735386680763835789423237609090802570579863157080064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15378768 15378768) (.lf 16652301 16779819)) (.spT (.lf 15372599 15372599) (.lf 16644166 16771684))) (.lf 22098811 22098811)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_189_p4 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423237609090802570579863157080064, 0, true⟩ ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15366460 15366460) (.lf 16633442 16763567)) (.spT (.lf 15360352 15360352) (.lf 16633442 16755446))) (.lf 22081166 22081166)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_189_p5 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩ ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27477316 27477316) (.lf 30017139 30267709)) (.spT (.lf 27455376 27455376) (.lf 30002482 30238395))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_189_p6 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩ ⟨6277101735386680763835789423237763833307481252397519470592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15354274 15354274) (.lf 16625316 16747421)) (.spT (.lf 15348226 15348226) (.lf 16617203 16739307))) (.lf 22063694 22063694)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_189_p7 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423237763833307481252397519470592, 0, true⟩ ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15342208 15342208) (.lf 16617187 16736707)) (.spT (.lf 15336220 15336220) (.lf 16600975 16728601))) (.lf 22046395 22046395)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_189_p8 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩ ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27433652 27433652) (.lf 29973190 30223685)) (.spT (.lf 27412142 27412142) (.lf 29958554 30194415))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_189_p9 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩ ⟨6277101735386680763835789423237918575812391924931881861120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15330261 15330261) (.lf 16600987 16723187)) (.spT (.lf 15324333 15324333) (.lf 16592885 16715085))) (.lf 22029267 22029267)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_189_p10 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423237918575812391924931881861120, 0, true⟩ ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15318434 15318434) (.lf 16584783 16705688)) (.spT (.lf 15312565 15312565) (.lf 16584783 16705688))) (.lf 22012311 22012311)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_189_p11 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩ ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27390847 27390847) (.lf 29929326 30165116)) (.spT (.lf 27369763 27369763) (.lf 29914712 30150502))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_189 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15403748 15403748) (.lf 16676706 16806739)) (.spT (.lf 15397457 15397457) (.lf 16668559 16798592))) (.lf 22134626 22134626)) (.spT (.spC (.spT (.lf 15391197 15391197) (.lf 16665953 16790464)) (.spT (.lf 15384967 15384967) (.lf 16657820 16782330))) (.lf 22116631 22116631))) (.spC (.spT (.lf 27521848 27521848) (.lf 30075809 30323844)) (.spT (.lf 27499473 27499473) (.lf 30046452 30294487)))) (.spT (.spC (.spT (.spC (.spT (.lf 15378768 15378768) (.lf 16652301 16779819)) (.spT (.lf 15372599 15372599) (.lf 16644166 16771684))) (.lf 22098811 22098811)) (.spT (.spC (.spT (.lf 15366460 15366460) (.lf 16633442 16763567)) (.spT (.lf 15360352 15360352) (.lf 16633442 16755446))) (.lf 22081166 22081166))) (.spC (.spT (.lf 27477316 27477316) (.lf 30017139 30267709)) (.spT (.lf 27455376 27455376) (.lf 30002482 30238395))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15354274 15354274) (.lf 16625316 16747421)) (.spT (.lf 15348226 15348226) (.lf 16617203 16739307))) (.lf 22063694 22063694)) (.spT (.spC (.spT (.lf 15342208 15342208) (.lf 16617187 16736707)) (.spT (.lf 15336220 15336220) (.lf 16600975 16728601))) (.lf 22046395 22046395))) (.spC (.spT (.lf 27433652 27433652) (.lf 29973190 30223685)) (.spT (.lf 27412142 27412142) (.lf 29958554 30194415)))) (.spT (.spC (.spT (.spC (.spT (.lf 15330261 15330261) (.lf 16600987 16723187)) (.spT (.lf 15324333 15324333) (.lf 16592885 16715085))) (.lf 22029267 22029267)) (.spT (.spC (.spT (.lf 15318434 15318434) (.lf 16584783 16705688)) (.spT (.lf 15312565 15312565) (.lf 16584783 16705688))) (.lf 22012311 22012311))) (.spC (.spT (.lf 27390847 27390847) (.lf 29929326 30165116)) (.spT (.lf 27369763 27369763) (.lf 29914712 30150502)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237454348297659907328794689536, 0, true⟩) (by decide +kernel) c4_B0c_sub_189_p0 c4_B0c_sub_189_p1) c4_B0c_sub_189_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237609090802570579863157080064, 0, true⟩) (by decide +kernel) c4_B0c_sub_189_p3 c4_B0c_sub_189_p4) c4_B0c_sub_189_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237763833307481252397519470592, 0, true⟩) (by decide +kernel) c4_B0c_sub_189_p6 c4_B0c_sub_189_p7) c4_B0c_sub_189_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237918575812391924931881861120, 0, true⟩) (by decide +kernel) c4_B0c_sub_189_p9 c4_B0c_sub_189_p10) c4_B0c_sub_189_p11)))

private theorem c4_B0c_sub_190_p0 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423238073318317302597466244251648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15306725 15306725) (.lf 16576688 16697705)) (.spT (.lf 15300915 15300915) (.lf 16568598 16689615))) (.lf 21995525 21995525)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_190_p1 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423238073318317302597466244251648, 0, true⟩ ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15295134 15295134) (.lf 16560512 16681538)) (.spT (.lf 15289383 15289383) (.lf 16552426 16673452))) (.lf 21978908 21978908)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_190_p2 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27348892 27348892) (.lf 29885520 30121216)) (.spT (.lf 27328230 27328230) (.lf 29870934 30092045))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_190_p3 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩ ⟨6277101735386680763835789423238228060822213270000606642176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15283660 15283660) (.lf 16552434 16670929)) (.spT (.lf 15277968 15277968) (.lf 16544356 16662851))) (.lf 21962459 21962459)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_190_p4 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423238228060822213270000606642176, 0, true⟩ ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15272304 15272304) (.lf 16536277 16654782)) (.spT (.lf 15266669 15266669) (.lf 16536277 16654782))) (.lf 21946179 21946179)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_190_p5 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩ ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27307779 27307779) (.lf 29841792 30065466)) (.spT (.lf 27287535 27287535) (.lf 29827221 30050895))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_190_p6 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩ ⟨6277101735386680763835789423238382803327123942534969032704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15261063 15261063) (.lf 16530791 16646791)) (.spT (.lf 15255486 15255486) (.lf 16522715 16638715))) (.lf 21930065 21930065)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_190_p7 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423238382803327123942534969032704, 0, true⟩ ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15249938 15249938) (.lf 16512070 16630658)) (.spT (.lf 15244419 15244419) (.lf 16512070 16622595))) (.lf 21914117 21914117)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_190_p8 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩ ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27267500 27267500) (.lf 29798107 30021711)) (.spT (.lf 27247671 27247671) (.lf 29783557 30007161))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_190_p9 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩ ⟨6277101735386680763835789423238537545832034615069331423232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15238929 15238929) (.lf 16504003 16622666)) (.spT (.lf 15233467 15233467) (.lf 16495949 16614611))) (.lf 21898335 21898335)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_190_p10 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423238537545832034615069331423232, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15228034 15228034) (.lf 16495945 16605265)) (.spT (.lf 15222629 15222629) (.lf 16487894 16597215))) (.lf 21882717 21882717)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_190_p11 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27228047 27228047) (.lf 29769007 29978013)) (.spT (.lf 27208628 27208628) (.lf 29739950 29963484))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_190 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15306725 15306725) (.lf 16576688 16697705)) (.spT (.lf 15300915 15300915) (.lf 16568598 16689615))) (.lf 21995525 21995525)) (.spT (.spC (.spT (.lf 15295134 15295134) (.lf 16560512 16681538)) (.spT (.lf 15289383 15289383) (.lf 16552426 16673452))) (.lf 21978908 21978908))) (.spC (.spT (.lf 27348892 27348892) (.lf 29885520 30121216)) (.spT (.lf 27328230 27328230) (.lf 29870934 30092045)))) (.spT (.spC (.spT (.spC (.spT (.lf 15283660 15283660) (.lf 16552434 16670929)) (.spT (.lf 15277968 15277968) (.lf 16544356 16662851))) (.lf 21962459 21962459)) (.spT (.spC (.spT (.lf 15272304 15272304) (.lf 16536277 16654782)) (.spT (.lf 15266669 15266669) (.lf 16536277 16654782))) (.lf 21946179 21946179))) (.spC (.spT (.lf 27307779 27307779) (.lf 29841792 30065466)) (.spT (.lf 27287535 27287535) (.lf 29827221 30050895))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15261063 15261063) (.lf 16530791 16646791)) (.spT (.lf 15255486 15255486) (.lf 16522715 16638715))) (.lf 21930065 21930065)) (.spT (.spC (.spT (.lf 15249938 15249938) (.lf 16512070 16630658)) (.spT (.lf 15244419 15244419) (.lf 16512070 16622595))) (.lf 21914117 21914117))) (.spC (.spT (.lf 27267500 27267500) (.lf 29798107 30021711)) (.spT (.lf 27247671 27247671) (.lf 29783557 30007161)))) (.spT (.spC (.spT (.spC (.spT (.lf 15238929 15238929) (.lf 16504003 16622666)) (.spT (.lf 15233467 15233467) (.lf 16495949 16614611))) (.lf 21898335 21898335)) (.spT (.spC (.spT (.lf 15228034 15228034) (.lf 16495945 16605265)) (.spT (.lf 15222629 15222629) (.lf 16487894 16597215))) (.lf 21882717 21882717))) (.spC (.spT (.lf 27228047 27228047) (.lf 29769007 29978013)) (.spT (.lf 27208628 27208628) (.lf 29739950 29963484)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238073318317302597466244251648, 0, true⟩) (by decide +kernel) c4_B0c_sub_190_p0 c4_B0c_sub_190_p1) c4_B0c_sub_190_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238228060822213270000606642176, 0, true⟩) (by decide +kernel) c4_B0c_sub_190_p3 c4_B0c_sub_190_p4) c4_B0c_sub_190_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238382803327123942534969032704, 0, true⟩) (by decide +kernel) c4_B0c_sub_190_p6 c4_B0c_sub_190_p7) c4_B0c_sub_190_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238537545832034615069331423232, 0, true⟩) (by decide +kernel) c4_B0c_sub_190_p9 c4_B0c_sub_190_p10) c4_B0c_sub_190_p11)))

private theorem c4_B0c_sub_191_p0 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423238692288336945287603693813760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15217253 15217253) (.lf 16479590 16597025)) (.spT (.lf 15211905 15211905) (.lf 16479590 16588979))) (.lf 21867263 21867263)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_191_p1 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423238692288336945287603693813760, 0, true⟩ ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15206585 15206585) (.lf 16471543 16580950)) (.spT (.lf 15201294 15201294) (.lf 16463505 16572911))) (.lf 21851972 21851972)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_191_p2 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27189412 27189412) (.lf 29724972 29933916)) (.spT (.lf 27170400 27170400) (.lf 29710465 29919409))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_191_p3 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩ ⟨6277101735386680763835789423238847030841855960138056204288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15196031 15196031) (.lf 16463505 16570379)) (.spT (.lf 15190796 15190796) (.lf 16455470 16562344))) (.lf 21836843 21836843)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_191_p4 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423238847030841855960138056204288, 0, true⟩ ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15185589 15185589) (.lf 16447435 16554318)) (.spT (.lf 15180410 15180410) (.lf 16447435 16554318))) (.lf 21821876 21821876)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_191_p5 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩ ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27151589 27151589) (.lf 29681465 29892953)) (.spT (.lf 27132979 27132979) (.lf 29666972 29878460))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_191_p6 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩ ⟨6277101735386680763835789423239001773346766632672418594816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15175260 15175260) (.lf 16439376 16546334)) (.spT (.lf 15170137 15170137) (.lf 16431353 16538311))) (.lf 21807069 21807069)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_191_p7 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423239001773346766632672418594816, 0, true⟩ ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15165041 15165041) (.lf 16431349 16538316)) (.spT (.lf 15159974 15159974) (.lf 16423330 16530297))) (.lf 21792423 21792423)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_191_p8 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩ ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27114569 27114569) (.lf 29637965 29849383)) (.spT (.lf 27096358 27096358) (.lf 29623493 29834912))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_191_p9 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩ ⟨6277101735386680763835789423239156515851677305206780985344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15154934 15154934) (.lf 16415319 16522360)) (.spT (.lf 15149922 15149922) (.lf 16415319 16522360))) (.lf 21777937 21777937)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_191_p10 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423239156515851677305206780985344, 0, true⟩ ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15144938 15144938) (.lf 16409873 16514363)) (.spT (.lf 15139981 15139981) (.lf 16401856 16506346))) (.lf 21763609 21763609)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_191_p11 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩ ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27078346 27078346) (.lf 29609043 29805941)) (.spT (.lf 27060531 27060531) (.lf 29594592 29791491))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_191 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15217253 15217253) (.lf 16479590 16597025)) (.spT (.lf 15211905 15211905) (.lf 16479590 16588979))) (.lf 21867263 21867263)) (.spT (.spC (.spT (.lf 15206585 15206585) (.lf 16471543 16580950)) (.spT (.lf 15201294 15201294) (.lf 16463505 16572911))) (.lf 21851972 21851972))) (.spC (.spT (.lf 27189412 27189412) (.lf 29724972 29933916)) (.spT (.lf 27170400 27170400) (.lf 29710465 29919409)))) (.spT (.spC (.spT (.spC (.spT (.lf 15196031 15196031) (.lf 16463505 16570379)) (.spT (.lf 15190796 15190796) (.lf 16455470 16562344))) (.lf 21836843 21836843)) (.spT (.spC (.spT (.lf 15185589 15185589) (.lf 16447435 16554318)) (.spT (.lf 15180410 15180410) (.lf 16447435 16554318))) (.lf 21821876 21821876))) (.spC (.spT (.lf 27151589 27151589) (.lf 29681465 29892953)) (.spT (.lf 27132979 27132979) (.lf 29666972 29878460))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15175260 15175260) (.lf 16439376 16546334)) (.spT (.lf 15170137 15170137) (.lf 16431353 16538311))) (.lf 21807069 21807069)) (.spT (.spC (.spT (.lf 15165041 15165041) (.lf 16431349 16538316)) (.spT (.lf 15159974 15159974) (.lf 16423330 16530297))) (.lf 21792423 21792423))) (.spC (.spT (.lf 27114569 27114569) (.lf 29637965 29849383)) (.spT (.lf 27096358 27096358) (.lf 29623493 29834912)))) (.spT (.spC (.spT (.spC (.spT (.lf 15154934 15154934) (.lf 16415319 16522360)) (.spT (.lf 15149922 15149922) (.lf 16415319 16522360))) (.lf 21777937 21777937)) (.spT (.spC (.spT (.lf 15144938 15144938) (.lf 16409873 16514363)) (.spT (.lf 15139981 15139981) (.lf 16401856 16506346))) (.lf 21763609 21763609))) (.spC (.spT (.lf 27078346 27078346) (.lf 29609043 29805941)) (.spT (.lf 27060531 27060531) (.lf 29594592 29791491)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238692288336945287603693813760, 0, true⟩) (by decide +kernel) c4_B0c_sub_191_p0 c4_B0c_sub_191_p1) c4_B0c_sub_191_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238847030841855960138056204288, 0, true⟩) (by decide +kernel) c4_B0c_sub_191_p3 c4_B0c_sub_191_p4) c4_B0c_sub_191_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239001773346766632672418594816, 0, true⟩) (by decide +kernel) c4_B0c_sub_191_p6 c4_B0c_sub_191_p7) c4_B0c_sub_191_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239156515851677305206780985344, 0, true⟩) (by decide +kernel) c4_B0c_sub_191_p9 c4_B0c_sub_191_p10) c4_B0c_sub_191_p11)))

private theorem c4_B0c_sub_192_p0 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423239311258356587977741143375872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15135052 15135052) (.lf 16399358 16503848)) (.spT (.lf 15130149 15130149) (.lf 16391355 16495844))) (.lf 21749439 21749439)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_192_p1 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423239311258356587977741143375872, 0, true⟩ ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15125275 15125275) (.lf 16383351 16487850)) (.spT (.lf 15120427 15120427) (.lf 16383351 16487850))) (.lf 21735426 21735426)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_192_p2 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27042912 27042912) (.lf 29565818 29765222)) (.spT (.lf 27025489 27025489) (.lf 29551381 29750785))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_192_p3 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩ ⟨6277101735386680763835789423239466000861498650275505766400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15115607 15115607) (.lf 16375359 16478626)) (.spT (.lf 15110814 15110814) (.lf 16367364 16470631))) (.lf 21721571 21721571)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_192_p4 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423239466000861498650275505766400, 0, true⟩ ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15106048 15106048) (.lf 16367364 16463943)) (.spT (.lf 15101310 15101310) (.lf 16359376 16463943))) (.lf 21707871 21707871)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_192_p5 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩ ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27008262 27008262) (.lf 29536966 29736300)) (.spT (.lf 26991228 26991228) (.lf 29522551 29707470))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_192_p6 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩ ⟨6277101735386680763835789423239620743366409322809868156928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15096598 15096598) (.lf 16359360 16454684)) (.spT (.lf 15091913 15091913) (.lf 16351376 16454684))) (.lf 21694327 21694327)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_192_p7 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423239620743366409322809868156928, 0, true⟩ ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15087255 15087255) (.lf 16351372 16446705)) (.spT (.lf 15082624 15082624) (.lf 16343392 16438725))) (.lf 21680938 21680938)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_192_p8 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩ ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26974387 26974387) (.lf 29508107 29692982)) (.spT (.lf 26957739 26957739) (.lf 29479305 29664180))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_192_p9 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩ ⟨6277101735386680763835789423239775485871319995344230547456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15078020 15078020) (.lf 16335408 16430806)) (.spT (.lf 15073442 15073442) (.lf 16335408 16430806))) (.lf 21667703 21667703)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_192_p10 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423239775485871319995344230547456, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15068892 15068892) (.lf 16327431 16422847)) (.spT (.lf 15064367 15064367) (.lf 16327431 16422847))) (.lf 21654622 21654622)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_192_p11 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26941283 26941283) (.lf 29464904 29649731)) (.spT (.lf 26925018 26925018) (.lf 29450524 29635350))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_192 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15135052 15135052) (.lf 16399358 16503848)) (.spT (.lf 15130149 15130149) (.lf 16391355 16495844))) (.lf 21749439 21749439)) (.spT (.spC (.spT (.lf 15125275 15125275) (.lf 16383351 16487850)) (.spT (.lf 15120427 15120427) (.lf 16383351 16487850))) (.lf 21735426 21735426))) (.spC (.spT (.lf 27042912 27042912) (.lf 29565818 29765222)) (.spT (.lf 27025489 27025489) (.lf 29551381 29750785)))) (.spT (.spC (.spT (.spC (.spT (.lf 15115607 15115607) (.lf 16375359 16478626)) (.spT (.lf 15110814 15110814) (.lf 16367364 16470631))) (.lf 21721571 21721571)) (.spT (.spC (.spT (.lf 15106048 15106048) (.lf 16367364 16463943)) (.spT (.lf 15101310 15101310) (.lf 16359376 16463943))) (.lf 21707871 21707871))) (.spC (.spT (.lf 27008262 27008262) (.lf 29536966 29736300)) (.spT (.lf 26991228 26991228) (.lf 29522551 29707470))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15096598 15096598) (.lf 16359360 16454684)) (.spT (.lf 15091913 15091913) (.lf 16351376 16454684))) (.lf 21694327 21694327)) (.spT (.spC (.spT (.lf 15087255 15087255) (.lf 16351372 16446705)) (.spT (.lf 15082624 15082624) (.lf 16343392 16438725))) (.lf 21680938 21680938))) (.spC (.spT (.lf 26974387 26974387) (.lf 29508107 29692982)) (.spT (.lf 26957739 26957739) (.lf 29479305 29664180)))) (.spT (.spC (.spT (.spC (.spT (.lf 15078020 15078020) (.lf 16335408 16430806)) (.spT (.lf 15073442 15073442) (.lf 16335408 16430806))) (.lf 21667703 21667703)) (.spT (.spC (.spT (.lf 15068892 15068892) (.lf 16327431 16422847)) (.spT (.lf 15064367 15064367) (.lf 16327431 16422847))) (.lf 21654622 21654622))) (.spC (.spT (.lf 26941283 26941283) (.lf 29464904 29649731)) (.spT (.lf 26925018 26925018) (.lf 29450524 29635350)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239311258356587977741143375872, 0, true⟩) (by decide +kernel) c4_B0c_sub_192_p0 c4_B0c_sub_192_p1) c4_B0c_sub_192_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239466000861498650275505766400, 0, true⟩) (by decide +kernel) c4_B0c_sub_192_p3 c4_B0c_sub_192_p4) c4_B0c_sub_192_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239620743366409322809868156928, 0, true⟩) (by decide +kernel) c4_B0c_sub_192_p6 c4_B0c_sub_192_p7) c4_B0c_sub_192_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239775485871319995344230547456, 0, true⟩) (by decide +kernel) c4_B0c_sub_192_p9 c4_B0c_sub_192_p10) c4_B0c_sub_192_p11)))

private theorem c4_B0c_sub_193_p0 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423239930228376230667878592937984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15059870 15059870) (.lf 16320146 16412974)) (.spT (.lf 15055399 15055399) (.lf 16312181 16405009))) (.lf 21641693 21641693)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_193_p1 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423239930228376230667878592937984, 0, true⟩ ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15050954 15050954) (.lf 16312177 16405014)) (.spT (.lf 15046536 15046536) (.lf 16304216 16397053))) (.lf 21628917 21628917)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_193_p2 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26908943 26908943) (.lf 29437375 29610292)) (.spT (.lf 26893057 26893057) (.lf 29423008 29595926))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_193_p3 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩ ⟨6277101735386680763835789423240084970881141340412955328512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15042144 15042144) (.lf 16304216 16397090)) (.spT (.lf 15037779 15037779) (.lf 16296259 16389133))) (.lf 21616293 21616293)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_193_p4 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423240084970881141340412955328512, 0, true⟩ ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15033439 15033439) (.lf 16296255 16387853)) (.spT (.lf 15029126 15029126) (.lf 16288302 16379900))) (.lf 21603819 21603819)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_193_p5 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩ ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26877360 26877360) (.lf 29408641 29581527)) (.spT (.lf 26861851 26861851) (.lf 29379936 29552821))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_193_p6 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩ ⟨6277101735386680763835789423240239713386052012947317719040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15024840 15024840) (.lf 16280352 16372011)) (.spT (.lf 15020579 15020579) (.lf 16280352 16372011))) (.lf 21591497 21591497)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_193_p7 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423240239713386052012947317719040, 0, true⟩ ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15016344 15016344) (.lf 16272407 16364071)) (.spT (.lf 15012136 15012136) (.lf 16272407 16364071))) (.lf 21579324 21579324)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_193_p8 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩ ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26846530 26846530) (.lf 29365597 29538435)) (.spT (.lf 26831395 26831395) (.lf 29351266 29524103))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_193_p9 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩ ⟨6277101735386680763835789423240394455890962685481680109568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15007953 15007953) (.lf 16264453 16356160)) (.spT (.lf 15003796 15003796) (.lf 16264453 16348218))) (.lf 21567301 21567301)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_193_p10 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423240394455890962685481680109568, 0, true⟩ ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14999666 14999666) (.lf 16256516 16348227)) (.spT (.lf 14995561 14995561) (.lf 16256516 16340289))) (.lf 21555427 21555427)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_193_p11 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩ ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26816445 26816445) (.lf 29336920 29509725)) (.spT (.lf 26801681 26801681) (.lf 29322602 29495408))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_193 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15059870 15059870) (.lf 16320146 16412974)) (.spT (.lf 15055399 15055399) (.lf 16312181 16405009))) (.lf 21641693 21641693)) (.spT (.spC (.spT (.lf 15050954 15050954) (.lf 16312177 16405014)) (.spT (.lf 15046536 15046536) (.lf 16304216 16397053))) (.lf 21628917 21628917))) (.spC (.spT (.lf 26908943 26908943) (.lf 29437375 29610292)) (.spT (.lf 26893057 26893057) (.lf 29423008 29595926)))) (.spT (.spC (.spT (.spC (.spT (.lf 15042144 15042144) (.lf 16304216 16397090)) (.spT (.lf 15037779 15037779) (.lf 16296259 16389133))) (.lf 21616293 21616293)) (.spT (.spC (.spT (.lf 15033439 15033439) (.lf 16296255 16387853)) (.spT (.lf 15029126 15029126) (.lf 16288302 16379900))) (.lf 21603819 21603819))) (.spC (.spT (.lf 26877360 26877360) (.lf 29408641 29581527)) (.spT (.lf 26861851 26861851) (.lf 29379936 29552821))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15024840 15024840) (.lf 16280352 16372011)) (.spT (.lf 15020579 15020579) (.lf 16280352 16372011))) (.lf 21591497 21591497)) (.spT (.spC (.spT (.lf 15016344 15016344) (.lf 16272407 16364071)) (.spT (.lf 15012136 15012136) (.lf 16272407 16364071))) (.lf 21579324 21579324))) (.spC (.spT (.lf 26846530 26846530) (.lf 29365597 29538435)) (.spT (.lf 26831395 26831395) (.lf 29351266 29524103)))) (.spT (.spC (.spT (.spC (.spT (.lf 15007953 15007953) (.lf 16264453 16356160)) (.spT (.lf 15003796 15003796) (.lf 16264453 16348218))) (.lf 21567301 21567301)) (.spT (.spC (.spT (.lf 14999666 14999666) (.lf 16256516 16348227)) (.spT (.lf 14995561 14995561) (.lf 16256516 16340289))) (.lf 21555427 21555427))) (.spC (.spT (.lf 26816445 26816445) (.lf 29336920 29509725)) (.spT (.lf 26801681 26801681) (.lf 29322602 29495408)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239930228376230667878592937984, 0, true⟩) (by decide +kernel) c4_B0c_sub_193_p0 c4_B0c_sub_193_p1) c4_B0c_sub_193_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240084970881141340412955328512, 0, true⟩) (by decide +kernel) c4_B0c_sub_193_p3 c4_B0c_sub_193_p4) c4_B0c_sub_193_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240239713386052012947317719040, 0, true⟩) (by decide +kernel) c4_B0c_sub_193_p6 c4_B0c_sub_193_p7) c4_B0c_sub_193_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240394455890962685481680109568, 0, true⟩) (by decide +kernel) c4_B0c_sub_193_p9 c4_B0c_sub_193_p10) c4_B0c_sub_193_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15403748 15403748) (.lf 16676706 16806739)) (.spT (.lf 15397457 15397457) (.lf 16668559 16798592))) (.lf 22134626 22134626)) (.spT (.spC (.spT (.lf 15391197 15391197) (.lf 16665953 16790464)) (.spT (.lf 15384967 15384967) (.lf 16657820 16782330))) (.lf 22116631 22116631))) (.spC (.spT (.lf 27521848 27521848) (.lf 30075809 30323844)) (.spT (.lf 27499473 27499473) (.lf 30046452 30294487)))) (.spT (.spC (.spT (.spC (.spT (.lf 15378768 15378768) (.lf 16652301 16779819)) (.spT (.lf 15372599 15372599) (.lf 16644166 16771684))) (.lf 22098811 22098811)) (.spT (.spC (.spT (.lf 15366460 15366460) (.lf 16633442 16763567)) (.spT (.lf 15360352 15360352) (.lf 16633442 16755446))) (.lf 22081166 22081166))) (.spC (.spT (.lf 27477316 27477316) (.lf 30017139 30267709)) (.spT (.lf 27455376 27455376) (.lf 30002482 30238395))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15354274 15354274) (.lf 16625316 16747421)) (.spT (.lf 15348226 15348226) (.lf 16617203 16739307))) (.lf 22063694 22063694)) (.spT (.spC (.spT (.lf 15342208 15342208) (.lf 16617187 16736707)) (.spT (.lf 15336220 15336220) (.lf 16600975 16728601))) (.lf 22046395 22046395))) (.spC (.spT (.lf 27433652 27433652) (.lf 29973190 30223685)) (.spT (.lf 27412142 27412142) (.lf 29958554 30194415)))) (.spT (.spC (.spT (.spC (.spT (.lf 15330261 15330261) (.lf 16600987 16723187)) (.spT (.lf 15324333 15324333) (.lf 16592885 16715085))) (.lf 22029267 22029267)) (.spT (.spC (.spT (.lf 15318434 15318434) (.lf 16584783 16705688)) (.spT (.lf 15312565 15312565) (.lf 16584783 16705688))) (.lf 22012311 22012311))) (.spC (.spT (.lf 27390847 27390847) (.lf 29929326 30165116)) (.spT (.lf 27369763 27369763) (.lf 29914712 30150502)))))) = true) ∧
    (evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15306725 15306725) (.lf 16576688 16697705)) (.spT (.lf 15300915 15300915) (.lf 16568598 16689615))) (.lf 21995525 21995525)) (.spT (.spC (.spT (.lf 15295134 15295134) (.lf 16560512 16681538)) (.spT (.lf 15289383 15289383) (.lf 16552426 16673452))) (.lf 21978908 21978908))) (.spC (.spT (.lf 27348892 27348892) (.lf 29885520 30121216)) (.spT (.lf 27328230 27328230) (.lf 29870934 30092045)))) (.spT (.spC (.spT (.spC (.spT (.lf 15283660 15283660) (.lf 16552434 16670929)) (.spT (.lf 15277968 15277968) (.lf 16544356 16662851))) (.lf 21962459 21962459)) (.spT (.spC (.spT (.lf 15272304 15272304) (.lf 16536277 16654782)) (.spT (.lf 15266669 15266669) (.lf 16536277 16654782))) (.lf 21946179 21946179))) (.spC (.spT (.lf 27307779 27307779) (.lf 29841792 30065466)) (.spT (.lf 27287535 27287535) (.lf 29827221 30050895))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15261063 15261063) (.lf 16530791 16646791)) (.spT (.lf 15255486 15255486) (.lf 16522715 16638715))) (.lf 21930065 21930065)) (.spT (.spC (.spT (.lf 15249938 15249938) (.lf 16512070 16630658)) (.spT (.lf 15244419 15244419) (.lf 16512070 16622595))) (.lf 21914117 21914117))) (.spC (.spT (.lf 27267500 27267500) (.lf 29798107 30021711)) (.spT (.lf 27247671 27247671) (.lf 29783557 30007161)))) (.spT (.spC (.spT (.spC (.spT (.lf 15238929 15238929) (.lf 16504003 16622666)) (.spT (.lf 15233467 15233467) (.lf 16495949 16614611))) (.lf 21898335 21898335)) (.spT (.spC (.spT (.lf 15228034 15228034) (.lf 16495945 16605265)) (.spT (.lf 15222629 15222629) (.lf 16487894 16597215))) (.lf 21882717 21882717))) (.spC (.spT (.lf 27228047 27228047) (.lf 29769007 29978013)) (.spT (.lf 27208628 27208628) (.lf 29739950 29963484)))))) = true) ∧
    (evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15217253 15217253) (.lf 16479590 16597025)) (.spT (.lf 15211905 15211905) (.lf 16479590 16588979))) (.lf 21867263 21867263)) (.spT (.spC (.spT (.lf 15206585 15206585) (.lf 16471543 16580950)) (.spT (.lf 15201294 15201294) (.lf 16463505 16572911))) (.lf 21851972 21851972))) (.spC (.spT (.lf 27189412 27189412) (.lf 29724972 29933916)) (.spT (.lf 27170400 27170400) (.lf 29710465 29919409)))) (.spT (.spC (.spT (.spC (.spT (.lf 15196031 15196031) (.lf 16463505 16570379)) (.spT (.lf 15190796 15190796) (.lf 16455470 16562344))) (.lf 21836843 21836843)) (.spT (.spC (.spT (.lf 15185589 15185589) (.lf 16447435 16554318)) (.spT (.lf 15180410 15180410) (.lf 16447435 16554318))) (.lf 21821876 21821876))) (.spC (.spT (.lf 27151589 27151589) (.lf 29681465 29892953)) (.spT (.lf 27132979 27132979) (.lf 29666972 29878460))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15175260 15175260) (.lf 16439376 16546334)) (.spT (.lf 15170137 15170137) (.lf 16431353 16538311))) (.lf 21807069 21807069)) (.spT (.spC (.spT (.lf 15165041 15165041) (.lf 16431349 16538316)) (.spT (.lf 15159974 15159974) (.lf 16423330 16530297))) (.lf 21792423 21792423))) (.spC (.spT (.lf 27114569 27114569) (.lf 29637965 29849383)) (.spT (.lf 27096358 27096358) (.lf 29623493 29834912)))) (.spT (.spC (.spT (.spC (.spT (.lf 15154934 15154934) (.lf 16415319 16522360)) (.spT (.lf 15149922 15149922) (.lf 16415319 16522360))) (.lf 21777937 21777937)) (.spT (.spC (.spT (.lf 15144938 15144938) (.lf 16409873 16514363)) (.spT (.lf 15139981 15139981) (.lf 16401856 16506346))) (.lf 21763609 21763609))) (.spC (.spT (.lf 27078346 27078346) (.lf 29609043 29805941)) (.spT (.lf 27060531 27060531) (.lf 29594592 29791491)))))) = true) ∧
    (evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15135052 15135052) (.lf 16399358 16503848)) (.spT (.lf 15130149 15130149) (.lf 16391355 16495844))) (.lf 21749439 21749439)) (.spT (.spC (.spT (.lf 15125275 15125275) (.lf 16383351 16487850)) (.spT (.lf 15120427 15120427) (.lf 16383351 16487850))) (.lf 21735426 21735426))) (.spC (.spT (.lf 27042912 27042912) (.lf 29565818 29765222)) (.spT (.lf 27025489 27025489) (.lf 29551381 29750785)))) (.spT (.spC (.spT (.spC (.spT (.lf 15115607 15115607) (.lf 16375359 16478626)) (.spT (.lf 15110814 15110814) (.lf 16367364 16470631))) (.lf 21721571 21721571)) (.spT (.spC (.spT (.lf 15106048 15106048) (.lf 16367364 16463943)) (.spT (.lf 15101310 15101310) (.lf 16359376 16463943))) (.lf 21707871 21707871))) (.spC (.spT (.lf 27008262 27008262) (.lf 29536966 29736300)) (.spT (.lf 26991228 26991228) (.lf 29522551 29707470))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15096598 15096598) (.lf 16359360 16454684)) (.spT (.lf 15091913 15091913) (.lf 16351376 16454684))) (.lf 21694327 21694327)) (.spT (.spC (.spT (.lf 15087255 15087255) (.lf 16351372 16446705)) (.spT (.lf 15082624 15082624) (.lf 16343392 16438725))) (.lf 21680938 21680938))) (.spC (.spT (.lf 26974387 26974387) (.lf 29508107 29692982)) (.spT (.lf 26957739 26957739) (.lf 29479305 29664180)))) (.spT (.spC (.spT (.spC (.spT (.lf 15078020 15078020) (.lf 16335408 16430806)) (.spT (.lf 15073442 15073442) (.lf 16335408 16430806))) (.lf 21667703 21667703)) (.spT (.spC (.spT (.lf 15068892 15068892) (.lf 16327431 16422847)) (.spT (.lf 15064367 15064367) (.lf 16327431 16422847))) (.lf 21654622 21654622))) (.spC (.spT (.lf 26941283 26941283) (.lf 29464904 29649731)) (.spT (.lf 26925018 26925018) (.lf 29450524 29635350)))))) = true) ∧
    (evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15059870 15059870) (.lf 16320146 16412974)) (.spT (.lf 15055399 15055399) (.lf 16312181 16405009))) (.lf 21641693 21641693)) (.spT (.spC (.spT (.lf 15050954 15050954) (.lf 16312177 16405014)) (.spT (.lf 15046536 15046536) (.lf 16304216 16397053))) (.lf 21628917 21628917))) (.spC (.spT (.lf 26908943 26908943) (.lf 29437375 29610292)) (.spT (.lf 26893057 26893057) (.lf 29423008 29595926)))) (.spT (.spC (.spT (.spC (.spT (.lf 15042144 15042144) (.lf 16304216 16397090)) (.spT (.lf 15037779 15037779) (.lf 16296259 16389133))) (.lf 21616293 21616293)) (.spT (.spC (.spT (.lf 15033439 15033439) (.lf 16296255 16387853)) (.spT (.lf 15029126 15029126) (.lf 16288302 16379900))) (.lf 21603819 21603819))) (.spC (.spT (.lf 26877360 26877360) (.lf 29408641 29581527)) (.spT (.lf 26861851 26861851) (.lf 29379936 29552821))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15024840 15024840) (.lf 16280352 16372011)) (.spT (.lf 15020579 15020579) (.lf 16280352 16372011))) (.lf 21591497 21591497)) (.spT (.spC (.spT (.lf 15016344 15016344) (.lf 16272407 16364071)) (.spT (.lf 15012136 15012136) (.lf 16272407 16364071))) (.lf 21579324 21579324))) (.spC (.spT (.lf 26846530 26846530) (.lf 29365597 29538435)) (.spT (.lf 26831395 26831395) (.lf 29351266 29524103)))) (.spT (.spC (.spT (.spC (.spT (.lf 15007953 15007953) (.lf 16264453 16356160)) (.spT (.lf 15003796 15003796) (.lf 16264453 16348218))) (.lf 21567301 21567301)) (.spT (.spC (.spT (.lf 14999666 14999666) (.lf 16256516 16348227)) (.spT (.lf 14995561 14995561) (.lf 16256516 16340289))) (.lf 21555427 21555427))) (.spC (.spT (.lf 26816445 26816445) (.lf 29336920 29509725)) (.spT (.lf 26801681 26801681) (.lf 29322602 29495408)))))) = true) :=
  ⟨c4_B0c_sub_189, c4_B0c_sub_190, c4_B0c_sub_191, c4_B0c_sub_192, c4_B0c_sub_193⟩

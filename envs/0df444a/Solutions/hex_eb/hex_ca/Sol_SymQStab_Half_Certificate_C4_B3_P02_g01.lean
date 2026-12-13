-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B3_P02_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:33:02.664991+00:00
-- url     : https://prove2.me/submissions/70494dd6-dfec-4b4d-8c86-6fe2cb214844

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

private theorem c4_B3_sub_46_p0 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212328034062789454561701527552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10400372 10400372) (.lf 10756609 12760318)) (.spT (.lf 10386299 10386299) (.lf 10746074 12749783))) (.lf 17712152 17712152)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_46_p1 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423212328034062789454561701527552, 0, true⟩ ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10372285 10372285) (.lf 10735559 12733693)) (.spT (.lf 10358328 10358328) (.lf 10719787 12717921))) (.lf 17690523 17690523)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_46_p2 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23567212 23567212) (.lf 23995244 28544336)) (.spT (.lf 23550703 23550703) (.lf 23983516 28520881))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_46_p3 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423212366719689017122695292125184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10344427 10344427) (.lf 10709342 12708503)) (.spT (.lf 10330584 10330584) (.lf 10698842 12687504))) (.lf 17669113 17669113)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_46_p4 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423212366719689017122695292125184, 0, true⟩ ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10316796 10316796) (.lf 10688343 12675368)) (.spT (.lf 10303065 10303065) (.lf 10667385 12649171))) (.lf 17647918 17647918)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_46_p5 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23534404 23534404) (.lf 23971823 28501159)) (.spT (.lf 23518313 23518313) (.lf 23960112 28477738))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_46_p6 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423212405405315244790828882722816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10289389 10289389) (.lf 10660409 12642441)) (.spT (.lf 10275768 10275768) (.lf 10660409 12632071))) (.lf 17626936 17626936)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_46_p7 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423212405405315244790828882722816, 0, true⟩ ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10262203 10262203) (.lf 10639710 12616243)) (.spT (.lf 10248691 10248691) (.lf 10629360 12595543))) (.lf 17606166 17606166)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_46_p8 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23502428 23502428) (.lf 23948470 28467220)) (.spT (.lf 23486746 23486746) (.lf 23948470 28455527))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_46_p9 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423212444090941472458962473320448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10235235 10235235) (.lf 10624132 12584637)) (.spT (.lf 10221832 10221832) (.lf 10613797 12574303))) (.lf 17585603 17585603)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_46_p10 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423212444090941472458962473320448, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10208483 10208483) (.lf 10603472 12561878)) (.spT (.lf 10195187 10195187) (.lf 10582823 12541229))) (.lf 17565246 17565246)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_46_p11 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23471264 23471264) (.lf 23936759 28438393)) (.spT (.lf 23455981 23455981) (.lf 23925082 28415040))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_46 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10400372 10400372) (.lf 10756609 12760318)) (.spT (.lf 10386299 10386299) (.lf 10746074 12749783))) (.lf 17712152 17712152)) (.spT (.spC (.spT (.lf 10372285 10372285) (.lf 10735559 12733693)) (.spT (.lf 10358328 10358328) (.lf 10719787 12717921))) (.lf 17690523 17690523))) (.spC (.spT (.lf 23567212 23567212) (.lf 23995244 28544336)) (.spT (.lf 23550703 23550703) (.lf 23983516 28520881)))) (.spT (.spC (.spT (.spC (.spT (.lf 10344427 10344427) (.lf 10709342 12708503)) (.spT (.lf 10330584 10330584) (.lf 10698842 12687504))) (.lf 17669113 17669113)) (.spT (.spC (.spT (.lf 10316796 10316796) (.lf 10688343 12675368)) (.spT (.lf 10303065 10303065) (.lf 10667385 12649171))) (.lf 17647918 17647918))) (.spC (.spT (.lf 23534404 23534404) (.lf 23971823 28501159)) (.spT (.lf 23518313 23518313) (.lf 23960112 28477738))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10289389 10289389) (.lf 10660409 12642441)) (.spT (.lf 10275768 10275768) (.lf 10660409 12632071))) (.lf 17626936 17626936)) (.spT (.spC (.spT (.lf 10262203 10262203) (.lf 10639710 12616243)) (.spT (.lf 10248691 10248691) (.lf 10629360 12595543))) (.lf 17606166 17606166))) (.spC (.spT (.lf 23502428 23502428) (.lf 23948470 28467220)) (.spT (.lf 23486746 23486746) (.lf 23948470 28455527)))) (.spT (.spC (.spT (.spC (.spT (.lf 10235235 10235235) (.lf 10624132 12584637)) (.spT (.lf 10221832 10221832) (.lf 10613797 12574303))) (.lf 17585603 17585603)) (.spT (.spC (.spT (.lf 10208483 10208483) (.lf 10603472 12561878)) (.spT (.lf 10195187 10195187) (.lf 10582823 12541229))) (.lf 17565246 17565246))) (.spC (.spT (.lf 23471264 23471264) (.lf 23936759 28438393)) (.spT (.lf 23455981 23455981) (.lf 23925082 28415040)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212328034062789454561701527552, 0, true⟩) (by decide +kernel) c4_B3_sub_46_p0 c4_B3_sub_46_p1) c4_B3_sub_46_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212366719689017122695292125184, 0, true⟩) (by decide +kernel) c4_B3_sub_46_p3 c4_B3_sub_46_p4) c4_B3_sub_46_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212405405315244790828882722816, 0, true⟩) (by decide +kernel) c4_B3_sub_46_p6 c4_B3_sub_46_p7) c4_B3_sub_46_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212444090941472458962473320448, 0, true⟩) (by decide +kernel) c4_B3_sub_46_p9 c4_B3_sub_46_p10) c4_B3_sub_46_p11)))

private theorem c4_B3_sub_47_p0 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212482776567700127096063918080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10181944 10181944) (.lf 10577635 12529226)) (.spT (.lf 10168754 10168754) (.lf 10567326 12518917))) (.lf 17545092 17545092)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_47_p1 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423212482776567700127096063918080, 0, true⟩ ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10155616 10155616) (.lf 10557036 12499305)) (.spT (.lf 10142530 10142530) (.lf 10546746 12489016))) (.lf 17525139 17525139)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_47_p2 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23440893 23440893) (.lf 23927577 28395353)) (.spT (.lf 23425998 23425998) (.lf 23915882 28383658))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_47_p3 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423212521462193927795229654515712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10129496 10129496) (.lf 10531312 12466727)) (.spT (.lf 10116514 10116514) (.lf 10521038 12456453))) (.lf 17505385 17505385)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_47_p4 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423212521462193927795229654515712, 0, true⟩ ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10103582 10103582) (.lf 10510773 12444065)) (.spT (.lf 10090702 10090702) (.lf 10500509 12428668))) (.lf 17485826 17485826)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_47_p5 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23411294 23411294) (.lf 23904238 28361464)) (.spT (.lf 23396779 23396779) (.lf 23892561 28349787))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_47_p6 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423212560147820155463363245113344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10077872 10077872) (.lf 10490270 12417200)) (.spT (.lf 10065093 10065093) (.lf 10480020 12401826))) (.lf 17466462 17466462)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_47_p7 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423212560147820155463363245113344, 0, true⟩ ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10052363 10052363) (.lf 10469793 12387213)) (.spT (.lf 10039683 10039683) (.lf 10459559 12376979))) (.lf 17447289 17447289)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_47_p8 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23382450 23382450) (.lf 23880923 28327106)) (.spT (.lf 23368306 23368306) (.lf 23880923 28315451))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_47_p9 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423212598833446383131496835710976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10027053 10027053) (.lf 10449347 12364432)) (.spT (.lf 10014472 10014472) (.lf 10444237 12349102))) (.lf 17428305 17428305)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_47_p10 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423212598833446383131496835710976, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10001939 10001939) (.lf 10428916 12334518)) (.spT (.lf 9989456 9989456) (.lf 10418711 12324314))) (.lf 17409508 17409508)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_47_p11 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23354343 23354343) (.lf 23869245 28310603)) (.spT (.lf 23340561 23340561) (.lf 23857602 28287316))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_47 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10181944 10181944) (.lf 10577635 12529226)) (.spT (.lf 10168754 10168754) (.lf 10567326 12518917))) (.lf 17545092 17545092)) (.spT (.spC (.spT (.lf 10155616 10155616) (.lf 10557036 12499305)) (.spT (.lf 10142530 10142530) (.lf 10546746 12489016))) (.lf 17525139 17525139))) (.spC (.spT (.lf 23440893 23440893) (.lf 23927577 28395353)) (.spT (.lf 23425998 23425998) (.lf 23915882 28383658)))) (.spT (.spC (.spT (.spC (.spT (.lf 10129496 10129496) (.lf 10531312 12466727)) (.spT (.lf 10116514 10116514) (.lf 10521038 12456453))) (.lf 17505385 17505385)) (.spT (.spC (.spT (.lf 10103582 10103582) (.lf 10510773 12444065)) (.spT (.lf 10090702 10090702) (.lf 10500509 12428668))) (.lf 17485826 17485826))) (.spC (.spT (.lf 23411294 23411294) (.lf 23904238 28361464)) (.spT (.lf 23396779 23396779) (.lf 23892561 28349787))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10077872 10077872) (.lf 10490270 12417200)) (.spT (.lf 10065093 10065093) (.lf 10480020 12401826))) (.lf 17466462 17466462)) (.spT (.spC (.spT (.lf 10052363 10052363) (.lf 10469793 12387213)) (.spT (.lf 10039683 10039683) (.lf 10459559 12376979))) (.lf 17447289 17447289))) (.spC (.spT (.lf 23382450 23382450) (.lf 23880923 28327106)) (.spT (.lf 23368306 23368306) (.lf 23880923 28315451)))) (.spT (.spC (.spT (.spC (.spT (.lf 10027053 10027053) (.lf 10449347 12364432)) (.spT (.lf 10014472 10014472) (.lf 10444237 12349102))) (.lf 17428305 17428305)) (.spT (.spC (.spT (.lf 10001939 10001939) (.lf 10428916 12334518)) (.spT (.lf 9989456 9989456) (.lf 10418711 12324314))) (.lf 17409508 17409508))) (.spC (.spT (.lf 23354343 23354343) (.lf 23869245 28310603)) (.spT (.lf 23340561 23340561) (.lf 23857602 28287316)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212482776567700127096063918080, 0, true⟩) (by decide +kernel) c4_B3_sub_47_p0 c4_B3_sub_47_p1) c4_B3_sub_47_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212521462193927795229654515712, 0, true⟩) (by decide +kernel) c4_B3_sub_47_p3 c4_B3_sub_47_p4) c4_B3_sub_47_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212560147820155463363245113344, 0, true⟩) (by decide +kernel) c4_B3_sub_47_p6 c4_B3_sub_47_p7) c4_B3_sub_47_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212598833446383131496835710976, 0, true⟩) (by decide +kernel) c4_B3_sub_47_p9 c4_B3_sub_47_p10) c4_B3_sub_47_p11)))

private theorem c4_B3_sub_48_p0 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40926401 40926401) (.lf 41034116 50607288)) (.spT (.lf 40802009 40802009) (.lf 40954049 50467171))) (.spC (.spT (.lf 40682668 40682668) (.lf 40874139 50327367)) (.spT (.lf 40568150 40568150) (.lf 40794384 50207735)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_48_p1 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40458240 40458240) (.lf 40714707 50088102)) (.spT (.lf 40352733 40352733) (.lf 40674985 49968937))) (.spC (.spT (.lf 40251440 40251440) (.lf 40595542 49849811)) (.spT (.lf 40154180 40154180) (.lf 40536134 49730995)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_48_p2 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40060783 40060783) (.lf 40477994 49633746)) (.spT (.lf 39971087 39971087) (.lf 40418758 49515273))) (.spC (.spT (.lf 39884940 39884940) (.lf 40379305 49436369)) (.spT (.lf 39802198 39802198) (.lf 40320185 49337835)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_48_p3 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39722724 39722724) (.lf 40280732 49258911)) (.spT (.lf 39646389 39646389) (.lf 40241434 49160665))) (.spC (.spT (.lf 39573071 39573071) (.lf 40202136 49082107)) (.spT (.lf 39502652 39502652) (.lf 40143304 48984053)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_48_p4 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39435021 39435021) (.lf 40124603 48907354)) (.spT (.lf 39370075 39370075) (.lf 40085457 48848635))) (.spC (.spT (.lf 39307712 39307712) (.lf 40046350 48770439)) (.spT (.lf 39247837 39247837) (.lf 40026796 48711777)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_48_p5 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39190360 39190360) (.lf 39987726 48633638)) (.spT (.lf 39135194 39135194) (.lf 39968210 48575091))) (.spC (.spT (.lf 39082257 39082257) (.lf 39948676 48516505)) (.spT (.lf 39031470 39031470) (.lf 39929179 48458015)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_48_p6 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38982759 38982759) (.lf 39890224 48399468)) (.spT (.lf 38936051 38936051) (.lf 39870746 48341035))) (.spC (.spT (.lf 38891280 38891280) (.lf 39870765 48302156)) (.spT (.lf 38848378 38848378) (.lf 39851306 48243780)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_48_p7 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38807284 38807284) (.lf 39831829 48204796)) (.spT (.lf 38767938 38767938) (.lf 39812379 48146449))) (.spC (.spT (.lf 38730283 38730283) (.lf 39792949 48107579)) (.spT (.lf 38694264 38694264) (.lf 39792949 48068718)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_48 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 40926401 40926401) (.lf 41034116 50607288)) (.spT (.lf 40802009 40802009) (.lf 40954049 50467171))) (.spC (.spT (.lf 40682668 40682668) (.lf 40874139 50327367)) (.spT (.lf 40568150 40568150) (.lf 40794384 50207735)))) (.spC (.spC (.spT (.lf 40458240 40458240) (.lf 40714707 50088102)) (.spT (.lf 40352733 40352733) (.lf 40674985 49968937))) (.spC (.spT (.lf 40251440 40251440) (.lf 40595542 49849811)) (.spT (.lf 40154180 40154180) (.lf 40536134 49730995))))) (.spC (.spC (.spC (.spT (.lf 40060783 40060783) (.lf 40477994 49633746)) (.spT (.lf 39971087 39971087) (.lf 40418758 49515273))) (.spC (.spT (.lf 39884940 39884940) (.lf 40379305 49436369)) (.spT (.lf 39802198 39802198) (.lf 40320185 49337835)))) (.spC (.spC (.spT (.lf 39722724 39722724) (.lf 40280732 49258911)) (.spT (.lf 39646389 39646389) (.lf 40241434 49160665))) (.spC (.spT (.lf 39573071 39573071) (.lf 40202136 49082107)) (.spT (.lf 39502652 39502652) (.lf 40143304 48984053)))))) (.spC (.spC (.spC (.spC (.spT (.lf 39435021 39435021) (.lf 40124603 48907354)) (.spT (.lf 39370075 39370075) (.lf 40085457 48848635))) (.spC (.spT (.lf 39307712 39307712) (.lf 40046350 48770439)) (.spT (.lf 39247837 39247837) (.lf 40026796 48711777)))) (.spC (.spC (.spT (.lf 39190360 39190360) (.lf 39987726 48633638)) (.spT (.lf 39135194 39135194) (.lf 39968210 48575091))) (.spC (.spT (.lf 39082257 39082257) (.lf 39948676 48516505)) (.spT (.lf 39031470 39031470) (.lf 39929179 48458015))))) (.spC (.spC (.spC (.spT (.lf 38982759 38982759) (.lf 39890224 48399468)) (.spT (.lf 38936051 38936051) (.lf 39870746 48341035))) (.spC (.spT (.lf 38891280 38891280) (.lf 39870765 48302156)) (.spT (.lf 38848378 38848378) (.lf 39851306 48243780)))) (.spC (.spC (.spT (.lf 38807284 38807284) (.lf 39831829 48204796)) (.spT (.lf 38767938 38767938) (.lf 39812379 48146449))) (.spC (.spT (.lf 38730283 38730283) (.lf 39792949 48107579)) (.spT (.lf 38694264 38694264) (.lf 39792949 48068718))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩) (by decide +kernel) c4_B3_sub_48_p0 c4_B3_sub_48_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩) (by decide +kernel) c4_B3_sub_48_p2 c4_B3_sub_48_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩) (by decide +kernel) c4_B3_sub_48_p4 c4_B3_sub_48_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩) (by decide +kernel) c4_B3_sub_48_p6 c4_B3_sub_48_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10400372 10400372) (.lf 10756609 12760318)) (.spT (.lf 10386299 10386299) (.lf 10746074 12749783))) (.lf 17712152 17712152)) (.spT (.spC (.spT (.lf 10372285 10372285) (.lf 10735559 12733693)) (.spT (.lf 10358328 10358328) (.lf 10719787 12717921))) (.lf 17690523 17690523))) (.spC (.spT (.lf 23567212 23567212) (.lf 23995244 28544336)) (.spT (.lf 23550703 23550703) (.lf 23983516 28520881)))) (.spT (.spC (.spT (.spC (.spT (.lf 10344427 10344427) (.lf 10709342 12708503)) (.spT (.lf 10330584 10330584) (.lf 10698842 12687504))) (.lf 17669113 17669113)) (.spT (.spC (.spT (.lf 10316796 10316796) (.lf 10688343 12675368)) (.spT (.lf 10303065 10303065) (.lf 10667385 12649171))) (.lf 17647918 17647918))) (.spC (.spT (.lf 23534404 23534404) (.lf 23971823 28501159)) (.spT (.lf 23518313 23518313) (.lf 23960112 28477738))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10289389 10289389) (.lf 10660409 12642441)) (.spT (.lf 10275768 10275768) (.lf 10660409 12632071))) (.lf 17626936 17626936)) (.spT (.spC (.spT (.lf 10262203 10262203) (.lf 10639710 12616243)) (.spT (.lf 10248691 10248691) (.lf 10629360 12595543))) (.lf 17606166 17606166))) (.spC (.spT (.lf 23502428 23502428) (.lf 23948470 28467220)) (.spT (.lf 23486746 23486746) (.lf 23948470 28455527)))) (.spT (.spC (.spT (.spC (.spT (.lf 10235235 10235235) (.lf 10624132 12584637)) (.spT (.lf 10221832 10221832) (.lf 10613797 12574303))) (.lf 17585603 17585603)) (.spT (.spC (.spT (.lf 10208483 10208483) (.lf 10603472 12561878)) (.spT (.lf 10195187 10195187) (.lf 10582823 12541229))) (.lf 17565246 17565246))) (.spC (.spT (.lf 23471264 23471264) (.lf 23936759 28438393)) (.spT (.lf 23455981 23455981) (.lf 23925082 28415040)))))) = true) ∧
    (evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10181944 10181944) (.lf 10577635 12529226)) (.spT (.lf 10168754 10168754) (.lf 10567326 12518917))) (.lf 17545092 17545092)) (.spT (.spC (.spT (.lf 10155616 10155616) (.lf 10557036 12499305)) (.spT (.lf 10142530 10142530) (.lf 10546746 12489016))) (.lf 17525139 17525139))) (.spC (.spT (.lf 23440893 23440893) (.lf 23927577 28395353)) (.spT (.lf 23425998 23425998) (.lf 23915882 28383658)))) (.spT (.spC (.spT (.spC (.spT (.lf 10129496 10129496) (.lf 10531312 12466727)) (.spT (.lf 10116514 10116514) (.lf 10521038 12456453))) (.lf 17505385 17505385)) (.spT (.spC (.spT (.lf 10103582 10103582) (.lf 10510773 12444065)) (.spT (.lf 10090702 10090702) (.lf 10500509 12428668))) (.lf 17485826 17485826))) (.spC (.spT (.lf 23411294 23411294) (.lf 23904238 28361464)) (.spT (.lf 23396779 23396779) (.lf 23892561 28349787))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10077872 10077872) (.lf 10490270 12417200)) (.spT (.lf 10065093 10065093) (.lf 10480020 12401826))) (.lf 17466462 17466462)) (.spT (.spC (.spT (.lf 10052363 10052363) (.lf 10469793 12387213)) (.spT (.lf 10039683 10039683) (.lf 10459559 12376979))) (.lf 17447289 17447289))) (.spC (.spT (.lf 23382450 23382450) (.lf 23880923 28327106)) (.spT (.lf 23368306 23368306) (.lf 23880923 28315451)))) (.spT (.spC (.spT (.spC (.spT (.lf 10027053 10027053) (.lf 10449347 12364432)) (.spT (.lf 10014472 10014472) (.lf 10444237 12349102))) (.lf 17428305 17428305)) (.spT (.spC (.spT (.lf 10001939 10001939) (.lf 10428916 12334518)) (.spT (.lf 9989456 9989456) (.lf 10418711 12324314))) (.lf 17409508 17409508))) (.spC (.spT (.lf 23354343 23354343) (.lf 23869245 28310603)) (.spT (.lf 23340561 23340561) (.lf 23857602 28287316)))))) = true) ∧
    (evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 40926401 40926401) (.lf 41034116 50607288)) (.spT (.lf 40802009 40802009) (.lf 40954049 50467171))) (.spC (.spT (.lf 40682668 40682668) (.lf 40874139 50327367)) (.spT (.lf 40568150 40568150) (.lf 40794384 50207735)))) (.spC (.spC (.spT (.lf 40458240 40458240) (.lf 40714707 50088102)) (.spT (.lf 40352733 40352733) (.lf 40674985 49968937))) (.spC (.spT (.lf 40251440 40251440) (.lf 40595542 49849811)) (.spT (.lf 40154180 40154180) (.lf 40536134 49730995))))) (.spC (.spC (.spC (.spT (.lf 40060783 40060783) (.lf 40477994 49633746)) (.spT (.lf 39971087 39971087) (.lf 40418758 49515273))) (.spC (.spT (.lf 39884940 39884940) (.lf 40379305 49436369)) (.spT (.lf 39802198 39802198) (.lf 40320185 49337835)))) (.spC (.spC (.spT (.lf 39722724 39722724) (.lf 40280732 49258911)) (.spT (.lf 39646389 39646389) (.lf 40241434 49160665))) (.spC (.spT (.lf 39573071 39573071) (.lf 40202136 49082107)) (.spT (.lf 39502652 39502652) (.lf 40143304 48984053)))))) (.spC (.spC (.spC (.spC (.spT (.lf 39435021 39435021) (.lf 40124603 48907354)) (.spT (.lf 39370075 39370075) (.lf 40085457 48848635))) (.spC (.spT (.lf 39307712 39307712) (.lf 40046350 48770439)) (.spT (.lf 39247837 39247837) (.lf 40026796 48711777)))) (.spC (.spC (.spT (.lf 39190360 39190360) (.lf 39987726 48633638)) (.spT (.lf 39135194 39135194) (.lf 39968210 48575091))) (.spC (.spT (.lf 39082257 39082257) (.lf 39948676 48516505)) (.spT (.lf 39031470 39031470) (.lf 39929179 48458015))))) (.spC (.spC (.spC (.spT (.lf 38982759 38982759) (.lf 39890224 48399468)) (.spT (.lf 38936051 38936051) (.lf 39870746 48341035))) (.spC (.spT (.lf 38891280 38891280) (.lf 39870765 48302156)) (.spT (.lf 38848378 38848378) (.lf 39851306 48243780)))) (.spC (.spC (.spT (.lf 38807284 38807284) (.lf 39831829 48204796)) (.spT (.lf 38767938 38767938) (.lf 39812379 48146449))) (.spC (.spT (.lf 38730283 38730283) (.lf 39792949 48107579)) (.spT (.lf 38694264 38694264) (.lf 39792949 48068718))))))) = true) :=
  ⟨c4_B3_sub_46, c4_B3_sub_47, c4_B3_sub_48⟩

-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0d_P03_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:24:20.972591+00:00
-- url     : https://prove2.me/submissions/5a4d0154-109c-4624-be9c-7abea1328d86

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
import Definitions.hex_eb.hex_5b.Def_YuHalf_Cert_Data_C4_B0d_Base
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

private theorem c4_B0d_sub_69_p0 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212328034062789454561701527552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9829752 9829752) (.lf 12596056 12596056)) (.spT (.lf 9816452 9816452) (.lf 12583967 12583967))) (.spC (.spT (.lf 15362360 15362360) (.lf 16420811 17059963)) (.spT (.lf 15351482 15351482) (.lf 16404759 17051937)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_69_p1 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212328034062789454561701527552, 0, true⟩ ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9803206 9803206) (.lf 12571931 12571931)) (.spT (.lf 9790015 9790015) (.lf 12559948 12559948))) (.spC (.spT (.lf 15340656 15340656) (.lf 16399508 17043983)) (.spT (.lf 15329882 15329882) (.lf 16383539 17028015)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_69_p2 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22274189 22274189) (.lf 24534093 25521957)) (.spT (.lf 22258585 22258585) (.lf 24510181 25521957))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_69_p3 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423212366719689017122695292125184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9776877 9776877) (.lf 12548018 12548018)) (.spT (.lf 9763793 9763793) (.lf 12536141 12536141))) (.spC (.spT (.lf 15319160 15319160) (.lf 16375408 17022930)) (.spT (.lf 15308490 15308490) (.lf 16367431 17006977)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_69_p4 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212366719689017122695292125184, 0, true⟩ ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9750762 9750762) (.lf 12524316 12524316)) (.spT (.lf 9737784 9737784) (.lf 12512543 12512543))) (.spC (.spT (.lf 15297871 15297871) (.lf 16357149 16996331)) (.spT (.lf 15287303 15287303) (.lf 16341175 16988344)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_69_p5 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22243181 22243181) (.lf 24510088 25497509)) (.spT (.lf 22227973 22227973) (.lf 24498155 25497509))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_69_p6 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423212405405315244790828882722816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9724858 9724858) (.lf 12500822 12500822)) (.spT (.lf 9711985 9711985) (.lf 12489152 12489152))) (.spC (.spT (.lf 15276786 15276786) (.lf 16341233 16977746)) (.spT (.lf 15266319 15266319) (.lf 16333262 16969774)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_69_p7 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212405405315244790828882722816, 0, true⟩ ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9699163 9699163) (.lf 12477533 12477533)) (.spT (.lf 9686394 9686394) (.lf 12465964 12465964))) (.spC (.spT (.lf 15255902 15255902) (.lf 16317423 16963089)) (.spT (.lf 15245535 15245535) (.lf 16309464 16947170)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_69_p8 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22212960 22212960) (.lf 24474231 25475847)) (.spT (.lf 22198138 22198138) (.lf 24474231 25475847))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_69_p9 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423212444090941472458962473320448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9673675 9673675) (.lf 12454446 12454446)) (.spT (.lf 9661008 9661008) (.lf 12442978 12442978))) (.spC (.spT (.lf 15235218 15235218) (.lf 16301454 16939437)) (.spT (.lf 15224949 15224949) (.lf 16293506 16931489)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_69_p10 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212444090941472458962473320448, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9648391 9648391) (.lf 12431560 12431560)) (.spT (.lf 9635824 9635824) (.lf 12420192 12420192))) (.spC (.spT (.lf 15214730 15214730) (.lf 16290889 16920770)) (.spT (.lf 15204559 15204559) (.lf 16274965 16904846)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_69_p11 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22183506 22183506) (.lf 24462153 25451389)) (.spT (.lf 22169060 22169060) (.lf 24450260 25427605))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_69 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9829752 9829752) (.lf 12596056 12596056)) (.spT (.lf 9816452 9816452) (.lf 12583967 12583967))) (.spC (.spT (.lf 15362360 15362360) (.lf 16420811 17059963)) (.spT (.lf 15351482 15351482) (.lf 16404759 17051937)))) (.spT (.spC (.spT (.lf 9803206 9803206) (.lf 12571931 12571931)) (.spT (.lf 9790015 9790015) (.lf 12559948 12559948))) (.spC (.spT (.lf 15340656 15340656) (.lf 16399508 17043983)) (.spT (.lf 15329882 15329882) (.lf 16383539 17028015))))) (.spC (.spT (.lf 22274189 22274189) (.lf 24534093 25521957)) (.spT (.lf 22258585 22258585) (.lf 24510181 25521957)))) (.spT (.spC (.spT (.spC (.spT (.lf 9776877 9776877) (.lf 12548018 12548018)) (.spT (.lf 9763793 9763793) (.lf 12536141 12536141))) (.spC (.spT (.lf 15319160 15319160) (.lf 16375408 17022930)) (.spT (.lf 15308490 15308490) (.lf 16367431 17006977)))) (.spT (.spC (.spT (.lf 9750762 9750762) (.lf 12524316 12524316)) (.spT (.lf 9737784 9737784) (.lf 12512543 12512543))) (.spC (.spT (.lf 15297871 15297871) (.lf 16357149 16996331)) (.spT (.lf 15287303 15287303) (.lf 16341175 16988344))))) (.spC (.spT (.lf 22243181 22243181) (.lf 24510088 25497509)) (.spT (.lf 22227973 22227973) (.lf 24498155 25497509))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9724858 9724858) (.lf 12500822 12500822)) (.spT (.lf 9711985 9711985) (.lf 12489152 12489152))) (.spC (.spT (.lf 15276786 15276786) (.lf 16341233 16977746)) (.spT (.lf 15266319 15266319) (.lf 16333262 16969774)))) (.spT (.spC (.spT (.lf 9699163 9699163) (.lf 12477533 12477533)) (.spT (.lf 9686394 9686394) (.lf 12465964 12465964))) (.spC (.spT (.lf 15255902 15255902) (.lf 16317423 16963089)) (.spT (.lf 15245535 15245535) (.lf 16309464 16947170))))) (.spC (.spT (.lf 22212960 22212960) (.lf 24474231 25475847)) (.spT (.lf 22198138 22198138) (.lf 24474231 25475847)))) (.spT (.spC (.spT (.spC (.spT (.lf 9673675 9673675) (.lf 12454446 12454446)) (.spT (.lf 9661008 9661008) (.lf 12442978 12442978))) (.spC (.spT (.lf 15235218 15235218) (.lf 16301454 16939437)) (.spT (.lf 15224949 15224949) (.lf 16293506 16931489)))) (.spT (.spC (.spT (.lf 9648391 9648391) (.lf 12431560 12431560)) (.spT (.lf 9635824 9635824) (.lf 12420192 12420192))) (.spC (.spT (.lf 15214730 15214730) (.lf 16290889 16920770)) (.spT (.lf 15204559 15204559) (.lf 16274965 16904846))))) (.spC (.spT (.lf 22183506 22183506) (.lf 24462153 25451389)) (.spT (.lf 22169060 22169060) (.lf 24450260 25427605)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212328034062789454561701527552, 0, true⟩) (by decide +kernel) c4_B0d_sub_69_p0 c4_B0d_sub_69_p1) c4_B0d_sub_69_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212366719689017122695292125184, 0, true⟩) (by decide +kernel) c4_B0d_sub_69_p3 c4_B0d_sub_69_p4) c4_B0d_sub_69_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212405405315244790828882722816, 0, true⟩) (by decide +kernel) c4_B0d_sub_69_p6 c4_B0d_sub_69_p7) c4_B0d_sub_69_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212444090941472458962473320448, 0, true⟩) (by decide +kernel) c4_B0d_sub_69_p9 c4_B0d_sub_69_p10) c4_B0d_sub_69_p11)))

private theorem c4_B0d_sub_70_p0 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212482776567700127096063918080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9623308 9623308) (.lf 12408872 12408872)) (.spT (.lf 9610841 9610841) (.lf 12397602 12397602))) (.spC (.spT (.lf 15194437 15194437) (.lf 16267064 16900921)) (.spT (.lf 15184362 15184362) (.lf 16251178 16885036)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_70_p1 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212482776567700127096063918080, 0, true⟩ ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9598424 9598424) (.lf 12386380 12386380)) (.spT (.lf 9586057 9586057) (.lf 12375207 12375207))) (.spC (.spT (.lf 15174336 15174336) (.lf 16243274 16878375)) (.spT (.lf 15164357 15164357) (.lf 16235339 16870439)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_70_p2 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22154800 22154800) (.lf 24443830 25435026)) (.spT (.lf 22140723 22140723) (.lf 24431883 25411132))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_70_p3 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423212521462193927795229654515712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9573738 9573738) (.lf 12364081 12364081)) (.spT (.lf 9561468 9561468) (.lf 12353004 12353004))) (.spC (.spT (.lf 15154425 15154425) (.lf 16229258 16855758)) (.spT (.lf 15144539 15144539) (.lf 16221338 16847837)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_70_p4 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212521462193927795229654515712, 0, true⟩ ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9549246 9549246) (.lf 12341973 12341973)) (.spT (.lf 9537072 9537072) (.lf 12330991 12330991))) (.spC (.spT (.lf 15134701 15134701) (.lf 16205833 16837238)) (.spT (.lf 15124909 15124909) (.lf 16197928 16829333)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_70_p5 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22126826 22126826) (.lf 24408058 25398891)) (.spT (.lf 22113107 22113107) (.lf 24408058 25398891))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_70_p6 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423212560147820155463363245113344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9524946 9524946) (.lf 12320055 12320055)) (.spT (.lf 9512868 9512868) (.lf 12309165 12309165))) (.spC (.spT (.lf 15115163 15115163) (.lf 16189972 16821594)) (.spT (.lf 15105463 15105463) (.lf 16182082 16813704)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_70_p7 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212560147820155463363245113344, 0, true⟩ ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9500837 9500837) (.lf 12298322 12298322)) (.spT (.lf 9488853 9488853) (.lf 12287526 12287526))) (.spC (.spT (.lf 15095808 15095808) (.lf 16174193 16800715)) (.spT (.lf 15086199 15086199) (.lf 16166303 16792825)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_70_p8 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22099564 22099564) (.lf 24396123 25374564)) (.spT (.lf 22086196 22086196) (.lf 24384216 25362657))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_70_p9 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423212598833446383131496835710976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9476915 9476915) (.lf 12276775 12276775)) (.spT (.lf 9465024 9465024) (.lf 12266069 12266069))) (.spC (.spT (.lf 15076634 15076634) (.lf 16158401 16785094)) (.spT (.lf 15067115 15067115) (.lf 16150523 16777215)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_70_p10 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212598833446383131496835710976, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9453180 9453180) (.lf 12255410 12255410)) (.spT (.lf 9441381 9441381) (.lf 12244795 12244795))) (.spC (.spT (.lf 15057639 15057639) (.lf 16142873 16769363)) (.spT (.lf 15048208 15048208) (.lf 16127147 16753637)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_70_p11 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22073000 22073000) (.lf 24384199 25350406)) (.spT (.lf 22059973 22059973) (.lf 24360421 25338517))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_70 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9623308 9623308) (.lf 12408872 12408872)) (.spT (.lf 9610841 9610841) (.lf 12397602 12397602))) (.spC (.spT (.lf 15194437 15194437) (.lf 16267064 16900921)) (.spT (.lf 15184362 15184362) (.lf 16251178 16885036)))) (.spT (.spC (.spT (.lf 9598424 9598424) (.lf 12386380 12386380)) (.spT (.lf 9586057 9586057) (.lf 12375207 12375207))) (.spC (.spT (.lf 15174336 15174336) (.lf 16243274 16878375)) (.spT (.lf 15164357 15164357) (.lf 16235339 16870439))))) (.spC (.spT (.lf 22154800 22154800) (.lf 24443830 25435026)) (.spT (.lf 22140723 22140723) (.lf 24431883 25411132)))) (.spT (.spC (.spT (.spC (.spT (.lf 9573738 9573738) (.lf 12364081 12364081)) (.spT (.lf 9561468 9561468) (.lf 12353004 12353004))) (.spC (.spT (.lf 15154425 15154425) (.lf 16229258 16855758)) (.spT (.lf 15144539 15144539) (.lf 16221338 16847837)))) (.spT (.spC (.spT (.lf 9549246 9549246) (.lf 12341973 12341973)) (.spT (.lf 9537072 9537072) (.lf 12330991 12330991))) (.spC (.spT (.lf 15134701 15134701) (.lf 16205833 16837238)) (.spT (.lf 15124909 15124909) (.lf 16197928 16829333))))) (.spC (.spT (.lf 22126826 22126826) (.lf 24408058 25398891)) (.spT (.lf 22113107 22113107) (.lf 24408058 25398891))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9524946 9524946) (.lf 12320055 12320055)) (.spT (.lf 9512868 9512868) (.lf 12309165 12309165))) (.spC (.spT (.lf 15115163 15115163) (.lf 16189972 16821594)) (.spT (.lf 15105463 15105463) (.lf 16182082 16813704)))) (.spT (.spC (.spT (.lf 9500837 9500837) (.lf 12298322 12298322)) (.spT (.lf 9488853 9488853) (.lf 12287526 12287526))) (.spC (.spT (.lf 15095808 15095808) (.lf 16174193 16800715)) (.spT (.lf 15086199 15086199) (.lf 16166303 16792825))))) (.spC (.spT (.lf 22099564 22099564) (.lf 24396123 25374564)) (.spT (.lf 22086196 22086196) (.lf 24384216 25362657)))) (.spT (.spC (.spT (.spC (.spT (.lf 9476915 9476915) (.lf 12276775 12276775)) (.spT (.lf 9465024 9465024) (.lf 12266069 12266069))) (.spC (.spT (.lf 15076634 15076634) (.lf 16158401 16785094)) (.spT (.lf 15067115 15067115) (.lf 16150523 16777215)))) (.spT (.spC (.spT (.lf 9453180 9453180) (.lf 12255410 12255410)) (.spT (.lf 9441381 9441381) (.lf 12244795 12244795))) (.spC (.spT (.lf 15057639 15057639) (.lf 16142873 16769363)) (.spT (.lf 15048208 15048208) (.lf 16127147 16753637))))) (.spC (.spT (.lf 22073000 22073000) (.lf 24384199 25350406)) (.spT (.lf 22059973 22059973) (.lf 24360421 25338517)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212482776567700127096063918080, 0, true⟩) (by decide +kernel) c4_B0d_sub_70_p0 c4_B0d_sub_70_p1) c4_B0d_sub_70_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212521462193927795229654515712, 0, true⟩) (by decide +kernel) c4_B0d_sub_70_p3 c4_B0d_sub_70_p4) c4_B0d_sub_70_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212560147820155463363245113344, 0, true⟩) (by decide +kernel) c4_B0d_sub_70_p6 c4_B0d_sub_70_p7) c4_B0d_sub_70_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212598833446383131496835710976, 0, true⟩) (by decide +kernel) c4_B0d_sub_70_p9 c4_B0d_sub_70_p10) c4_B0d_sub_70_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9829752 9829752) (.lf 12596056 12596056)) (.spT (.lf 9816452 9816452) (.lf 12583967 12583967))) (.spC (.spT (.lf 15362360 15362360) (.lf 16420811 17059963)) (.spT (.lf 15351482 15351482) (.lf 16404759 17051937)))) (.spT (.spC (.spT (.lf 9803206 9803206) (.lf 12571931 12571931)) (.spT (.lf 9790015 9790015) (.lf 12559948 12559948))) (.spC (.spT (.lf 15340656 15340656) (.lf 16399508 17043983)) (.spT (.lf 15329882 15329882) (.lf 16383539 17028015))))) (.spC (.spT (.lf 22274189 22274189) (.lf 24534093 25521957)) (.spT (.lf 22258585 22258585) (.lf 24510181 25521957)))) (.spT (.spC (.spT (.spC (.spT (.lf 9776877 9776877) (.lf 12548018 12548018)) (.spT (.lf 9763793 9763793) (.lf 12536141 12536141))) (.spC (.spT (.lf 15319160 15319160) (.lf 16375408 17022930)) (.spT (.lf 15308490 15308490) (.lf 16367431 17006977)))) (.spT (.spC (.spT (.lf 9750762 9750762) (.lf 12524316 12524316)) (.spT (.lf 9737784 9737784) (.lf 12512543 12512543))) (.spC (.spT (.lf 15297871 15297871) (.lf 16357149 16996331)) (.spT (.lf 15287303 15287303) (.lf 16341175 16988344))))) (.spC (.spT (.lf 22243181 22243181) (.lf 24510088 25497509)) (.spT (.lf 22227973 22227973) (.lf 24498155 25497509))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9724858 9724858) (.lf 12500822 12500822)) (.spT (.lf 9711985 9711985) (.lf 12489152 12489152))) (.spC (.spT (.lf 15276786 15276786) (.lf 16341233 16977746)) (.spT (.lf 15266319 15266319) (.lf 16333262 16969774)))) (.spT (.spC (.spT (.lf 9699163 9699163) (.lf 12477533 12477533)) (.spT (.lf 9686394 9686394) (.lf 12465964 12465964))) (.spC (.spT (.lf 15255902 15255902) (.lf 16317423 16963089)) (.spT (.lf 15245535 15245535) (.lf 16309464 16947170))))) (.spC (.spT (.lf 22212960 22212960) (.lf 24474231 25475847)) (.spT (.lf 22198138 22198138) (.lf 24474231 25475847)))) (.spT (.spC (.spT (.spC (.spT (.lf 9673675 9673675) (.lf 12454446 12454446)) (.spT (.lf 9661008 9661008) (.lf 12442978 12442978))) (.spC (.spT (.lf 15235218 15235218) (.lf 16301454 16939437)) (.spT (.lf 15224949 15224949) (.lf 16293506 16931489)))) (.spT (.spC (.spT (.lf 9648391 9648391) (.lf 12431560 12431560)) (.spT (.lf 9635824 9635824) (.lf 12420192 12420192))) (.spC (.spT (.lf 15214730 15214730) (.lf 16290889 16920770)) (.spT (.lf 15204559 15204559) (.lf 16274965 16904846))))) (.spC (.spT (.lf 22183506 22183506) (.lf 24462153 25451389)) (.spT (.lf 22169060 22169060) (.lf 24450260 25427605)))))) = true) ∧
    (evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9623308 9623308) (.lf 12408872 12408872)) (.spT (.lf 9610841 9610841) (.lf 12397602 12397602))) (.spC (.spT (.lf 15194437 15194437) (.lf 16267064 16900921)) (.spT (.lf 15184362 15184362) (.lf 16251178 16885036)))) (.spT (.spC (.spT (.lf 9598424 9598424) (.lf 12386380 12386380)) (.spT (.lf 9586057 9586057) (.lf 12375207 12375207))) (.spC (.spT (.lf 15174336 15174336) (.lf 16243274 16878375)) (.spT (.lf 15164357 15164357) (.lf 16235339 16870439))))) (.spC (.spT (.lf 22154800 22154800) (.lf 24443830 25435026)) (.spT (.lf 22140723 22140723) (.lf 24431883 25411132)))) (.spT (.spC (.spT (.spC (.spT (.lf 9573738 9573738) (.lf 12364081 12364081)) (.spT (.lf 9561468 9561468) (.lf 12353004 12353004))) (.spC (.spT (.lf 15154425 15154425) (.lf 16229258 16855758)) (.spT (.lf 15144539 15144539) (.lf 16221338 16847837)))) (.spT (.spC (.spT (.lf 9549246 9549246) (.lf 12341973 12341973)) (.spT (.lf 9537072 9537072) (.lf 12330991 12330991))) (.spC (.spT (.lf 15134701 15134701) (.lf 16205833 16837238)) (.spT (.lf 15124909 15124909) (.lf 16197928 16829333))))) (.spC (.spT (.lf 22126826 22126826) (.lf 24408058 25398891)) (.spT (.lf 22113107 22113107) (.lf 24408058 25398891))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9524946 9524946) (.lf 12320055 12320055)) (.spT (.lf 9512868 9512868) (.lf 12309165 12309165))) (.spC (.spT (.lf 15115163 15115163) (.lf 16189972 16821594)) (.spT (.lf 15105463 15105463) (.lf 16182082 16813704)))) (.spT (.spC (.spT (.lf 9500837 9500837) (.lf 12298322 12298322)) (.spT (.lf 9488853 9488853) (.lf 12287526 12287526))) (.spC (.spT (.lf 15095808 15095808) (.lf 16174193 16800715)) (.spT (.lf 15086199 15086199) (.lf 16166303 16792825))))) (.spC (.spT (.lf 22099564 22099564) (.lf 24396123 25374564)) (.spT (.lf 22086196 22086196) (.lf 24384216 25362657)))) (.spT (.spC (.spT (.spC (.spT (.lf 9476915 9476915) (.lf 12276775 12276775)) (.spT (.lf 9465024 9465024) (.lf 12266069 12266069))) (.spC (.spT (.lf 15076634 15076634) (.lf 16158401 16785094)) (.spT (.lf 15067115 15067115) (.lf 16150523 16777215)))) (.spT (.spC (.spT (.lf 9453180 9453180) (.lf 12255410 12255410)) (.spT (.lf 9441381 9441381) (.lf 12244795 12244795))) (.spC (.spT (.lf 15057639 15057639) (.lf 16142873 16769363)) (.spT (.lf 15048208 15048208) (.lf 16127147 16753637))))) (.spC (.spT (.lf 22073000 22073000) (.lf 24384199 25350406)) (.spT (.lf 22059973 22059973) (.lf 24360421 25338517)))))) = true) :=
  ⟨c4_B0d_sub_69, c4_B0d_sub_70⟩

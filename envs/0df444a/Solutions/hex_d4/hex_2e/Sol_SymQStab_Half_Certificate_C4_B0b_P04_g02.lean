-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0b_P04_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:16:56.195324+00:00
-- url     : https://prove2.me/submissions/d4146ad8-f271-4934-b737-d64e9b12e0a3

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

private theorem c4_B0b_sub_77_p0 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423212395733908687873795485073408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8939320 8939320) (.lf 9560335 9687243)) (.spT (.lf 8932789 8932789) (.lf 9555667 9682574))) (.lf 12369577 12369577)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_77_p1 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212395733908687873795485073408, 0, true⟩ ⟨6277101735386680763835789423212405405315244790828882722816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8926271 8926271) (.lf 9550333 9677261)) (.spT (.lf 8919766 8919766) (.lf 9541011 9667939))) (.lf 12358029 12358029)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_77_p2 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423212405405315244790828882722816, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15116396 15116396) (.lf 16377325 16605490)) (.spT (.lf 15106039 15106039) (.lf 16369340 16597505))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_77_p3 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212405405315244790828882722816, 0, true⟩ ⟨6277101735386680763835789423212415076721801707862280372224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8913274 8913274) (.lf 9535727 9662744)) (.spT (.lf 8906795 8906795) (.lf 9531073 9658090))) (.lf 12346532 12346532)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_77_p4 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212415076721801707862280372224, 0, true⟩ ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8900328 8900328) (.lf 9525733 9652771)) (.spT (.lf 8893875 8893875) (.lf 9516440 9643478))) (.lf 12335085 12335085)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_77_p5 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212405405315244790828882722816, 0, true⟩ ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15095732 15095732) (.lf 16353432 16581561)) (.spT (.lf 15085474 15085474) (.lf 16345455 16573583))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_77_p6 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21979748 21979748) (.lf 27474577 27474577)) (.spT (.lf 21965082 21965082) (.lf 27464670 27464670))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_77_p7 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423212434419534915541929075671040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8887434 8887434) (.lf 9512469 9639776)) (.spT (.lf 8881006 8881006) (.lf 9503184 9630491))) (.lf 12323688 12323688)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_77_p8 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212434419534915541929075671040, 0, true⟩ ⟨6277101735386680763835789423212444090941472458962473320448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8874590 8874590) (.lf 9497871 9625189)) (.spT (.lf 8868187 8868187) (.lf 9493234 9620551))) (.lf 12312341 12312341)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_77_p9 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423212444090941472458962473320448, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15075265 15075265) (.lf 16337447 16565657)) (.spT (.lf 15065104 15065104) (.lf 16329485 16557696))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_77_p10 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212444090941472458962473320448, 0, true⟩ ⟨6277101735386680763835789423212453762348029375995870969856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8861796 8861796) (.lf 9488662 9616093)) (.spT (.lf 8855418 8855418) (.lf 9479400 9606831))) (.lf 12301043 12301043)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_77_p11 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212453762348029375995870969856, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8849053 8849053) (.lf 9474742 9602204)) (.spT (.lf 8842700 8842700) (.lf 9465494 9592956))) (.lf 12289793 12289793)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_77_p12 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212444090941472458962473320448, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15054992 15054992) (.lf 16318914 16547001)) (.spT (.lf 15044928 15044928) (.lf 16310942 16539029))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_77_p13 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21950603 21950603) (.lf 27454943 27454943)) (.spT (.lf 21936310 21936310) (.lf 27445394 27445394))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_77 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8939320 8939320) (.lf 9560335 9687243)) (.spT (.lf 8932789 8932789) (.lf 9555667 9682574))) (.lf 12369577 12369577)) (.spT (.spC (.spT (.lf 8926271 8926271) (.lf 9550333 9677261)) (.spT (.lf 8919766 8919766) (.lf 9541011 9667939))) (.lf 12358029 12358029))) (.spC (.spT (.lf 15116396 15116396) (.lf 16377325 16605490)) (.spT (.lf 15106039 15106039) (.lf 16369340 16597505)))) (.spT (.spC (.spT (.spC (.spT (.lf 8913274 8913274) (.lf 9535727 9662744)) (.spT (.lf 8906795 8906795) (.lf 9531073 9658090))) (.lf 12346532 12346532)) (.spT (.spC (.spT (.lf 8900328 8900328) (.lf 9525733 9652771)) (.spT (.lf 8893875 8893875) (.lf 9516440 9643478))) (.lf 12335085 12335085))) (.spC (.spT (.lf 15095732 15095732) (.lf 16353432 16581561)) (.spT (.lf 15085474 15085474) (.lf 16345455 16573583))))) (.spC (.spT (.lf 21979748 21979748) (.lf 27474577 27474577)) (.spT (.lf 21965082 21965082) (.lf 27464670 27464670)))) (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8887434 8887434) (.lf 9512469 9639776)) (.spT (.lf 8881006 8881006) (.lf 9503184 9630491))) (.lf 12323688 12323688)) (.spT (.spC (.spT (.lf 8874590 8874590) (.lf 9497871 9625189)) (.spT (.lf 8868187 8868187) (.lf 9493234 9620551))) (.lf 12312341 12312341))) (.spC (.spT (.lf 15075265 15075265) (.lf 16337447 16565657)) (.spT (.lf 15065104 15065104) (.lf 16329485 16557696)))) (.spT (.spC (.spT (.spC (.spT (.lf 8861796 8861796) (.lf 9488662 9616093)) (.spT (.lf 8855418 8855418) (.lf 9479400 9606831))) (.lf 12301043 12301043)) (.spT (.spC (.spT (.lf 8849053 8849053) (.lf 9474742 9602204)) (.spT (.lf 8842700 8842700) (.lf 9465494 9592956))) (.lf 12289793 12289793))) (.spC (.spT (.lf 15054992 15054992) (.lf 16318914 16547001)) (.spT (.lf 15044928 15044928) (.lf 16310942 16539029))))) (.spC (.spT (.lf 21950603 21950603) (.lf 27454943 27454943)) (.spT (.lf 21936310 21936310) (.lf 27445394 27445394))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212405405315244790828882722816, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212395733908687873795485073408, 0, true⟩) (by decide +kernel) c4_B0b_sub_77_p0 c4_B0b_sub_77_p1) c4_B0b_sub_77_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212415076721801707862280372224, 0, true⟩) (by decide +kernel) c4_B0b_sub_77_p3 c4_B0b_sub_77_p4) c4_B0b_sub_77_p5)) c4_B0b_sub_77_p6) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212444090941472458962473320448, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212434419534915541929075671040, 0, true⟩) (by decide +kernel) c4_B0b_sub_77_p7 c4_B0b_sub_77_p8) c4_B0b_sub_77_p9) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212453762348029375995870969856, 0, true⟩) (by decide +kernel) c4_B0b_sub_77_p10 c4_B0b_sub_77_p11) c4_B0b_sub_77_p12)) c4_B0b_sub_77_p13))

private theorem c4_B0b_sub_78_p0 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212473105161143210062666268672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8836360 8836360) (.lf 9459475 9587074)) (.spT (.lf 8830032 8830032) (.lf 9454859 9582458))) (.lf 12278593 12278593)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_78_p1 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212473105161143210062666268672, 0, true⟩ ⟨6277101735386680763835789423212482776567700127096063918080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8823716 8823716) (.lf 9450269 9577899)) (.spT (.lf 8817412 8817412) (.lf 9441049 9568679))) (.lf 12267441 12267441)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_78_p2 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212482776567700127096063918080, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15034912 15034912) (.lf 16295040 16523189)) (.spT (.lf 15024943 15024943) (.lf 16287080 16515228))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_78_p3 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212482776567700127096063918080, 0, true⟩ ⟨6277101735386680763835789423212492447974257044129461567488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8811121 8811121) (.lf 9436453 9564145)) (.spT (.lf 8804842 8804842) (.lf 9431848 9559539))) (.lf 12256337 12256337)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_78_p4 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212492447974257044129461567488, 0, true⟩ ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8798576 8798576) (.lf 9422650 9550363)) (.spT (.lf 8792321 8792321) (.lf 9418049 9545762))) (.lf 12245281 12245281)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_78_p5 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212482776567700127096063918080, 0, true⟩ ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15015022 15015022) (.lf 16279158 16507271)) (.spT (.lf 15005148 15005148) (.lf 16271205 16499318))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_78_p6 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21922199 21922199) (.lf 27436021 27436021)) (.spT (.lf 21908269 21908269) (.lf 27426822 27426822))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_78_p7 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423212511790787370878196256866304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8786079 8786079) (.lf 9413448 9541429)) (.spT (.lf 8779849 8779849) (.lf 9404260 9532241))) (.lf 12234272 12234272)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_78_p8 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212511790787370878196256866304, 0, true⟩ ⟨6277101735386680763835789423212521462193927795229654515712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8773630 8773630) (.lf 9399675 9527676)) (.spT (.lf 8767424 8767424) (.lf 9395085 9523086))) (.lf 12223311 12223311)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_78_p9 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423212521462193927795229654515712, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 14995320 14995320) (.lf 16263268 16491463)) (.spT (.lf 14985539 14985539) (.lf 16255331 16483526))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_78_p10 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212521462193927795229654515712, 0, true⟩ ⟨6277101735386680763835789423212531133600484712263052165120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8761230 8761230) (.lf 9385919 9513982)) (.spT (.lf 8755048 8755048) (.lf 9381334 9509397))) (.lf 12212396 12212396)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_78_p11 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212531133600484712263052165120, 0, true⟩ ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8748878 8748878) (.lf 9376753 9504837)) (.spT (.lf 8742719 8742719) (.lf 9367592 9495675))) (.lf 12201529 12201529)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_78_p12 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212521462193927795229654515712, 0, true⟩ ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 14975803 14975803) (.lf 16239472 16467631)) (.spT (.lf 14966114 14966114) (.lf 16231543 16459702))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_78_p13 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21894518 21894518) (.lf 27417794 27417794)) (.spT (.lf 21880944 21880944) (.lf 27408936 27408936))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_78 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8836360 8836360) (.lf 9459475 9587074)) (.spT (.lf 8830032 8830032) (.lf 9454859 9582458))) (.lf 12278593 12278593)) (.spT (.spC (.spT (.lf 8823716 8823716) (.lf 9450269 9577899)) (.spT (.lf 8817412 8817412) (.lf 9441049 9568679))) (.lf 12267441 12267441))) (.spC (.spT (.lf 15034912 15034912) (.lf 16295040 16523189)) (.spT (.lf 15024943 15024943) (.lf 16287080 16515228)))) (.spT (.spC (.spT (.spC (.spT (.lf 8811121 8811121) (.lf 9436453 9564145)) (.spT (.lf 8804842 8804842) (.lf 9431848 9559539))) (.lf 12256337 12256337)) (.spT (.spC (.spT (.lf 8798576 8798576) (.lf 9422650 9550363)) (.spT (.lf 8792321 8792321) (.lf 9418049 9545762))) (.lf 12245281 12245281))) (.spC (.spT (.lf 15015022 15015022) (.lf 16279158 16507271)) (.spT (.lf 15005148 15005148) (.lf 16271205 16499318))))) (.spC (.spT (.lf 21922199 21922199) (.lf 27436021 27436021)) (.spT (.lf 21908269 21908269) (.lf 27426822 27426822)))) (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8786079 8786079) (.lf 9413448 9541429)) (.spT (.lf 8779849 8779849) (.lf 9404260 9532241))) (.lf 12234272 12234272)) (.spT (.spC (.spT (.lf 8773630 8773630) (.lf 9399675 9527676)) (.spT (.lf 8767424 8767424) (.lf 9395085 9523086))) (.lf 12223311 12223311))) (.spC (.spT (.lf 14995320 14995320) (.lf 16263268 16491463)) (.spT (.lf 14985539 14985539) (.lf 16255331 16483526)))) (.spT (.spC (.spT (.spC (.spT (.lf 8761230 8761230) (.lf 9385919 9513982)) (.spT (.lf 8755048 8755048) (.lf 9381334 9509397))) (.lf 12212396 12212396)) (.spT (.spC (.spT (.lf 8748878 8748878) (.lf 9376753 9504837)) (.spT (.lf 8742719 8742719) (.lf 9367592 9495675))) (.lf 12201529 12201529))) (.spC (.spT (.lf 14975803 14975803) (.lf 16239472 16467631)) (.spT (.lf 14966114 14966114) (.lf 16231543 16459702))))) (.spC (.spT (.lf 21894518 21894518) (.lf 27417794 27417794)) (.spT (.lf 21880944 21880944) (.lf 27408936 27408936))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212482776567700127096063918080, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212473105161143210062666268672, 0, true⟩) (by decide +kernel) c4_B0b_sub_78_p0 c4_B0b_sub_78_p1) c4_B0b_sub_78_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212492447974257044129461567488, 0, true⟩) (by decide +kernel) c4_B0b_sub_78_p3 c4_B0b_sub_78_p4) c4_B0b_sub_78_p5)) c4_B0b_sub_78_p6) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212521462193927795229654515712, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212511790787370878196256866304, 0, true⟩) (by decide +kernel) c4_B0b_sub_78_p7 c4_B0b_sub_78_p8) c4_B0b_sub_78_p9) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212531133600484712263052165120, 0, true⟩) (by decide +kernel) c4_B0b_sub_78_p10 c4_B0b_sub_78_p11) c4_B0b_sub_78_p12)) c4_B0b_sub_78_p13))

private theorem c4_B0b_sub_79_p0 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423212550476413598546329847463936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8736573 8736573) (.lf 9364904 9493185)) (.spT (.lf 8730438 8730438) (.lf 9355772 9484053))) (.lf 12190708 12190708)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_79_p1 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212550476413598546329847463936, 0, true⟩ ⟨6277101735386680763835789423212560147820155463363245113344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8724315 8724315) (.lf 9351192 9478812)) (.spT (.lf 8718204 8718204) (.lf 9346631 9474250))) (.lf 12179933 12179933)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_79_p2 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423212560147820155463363245113344, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 14956470 14956470) (.lf 16223606 16451826)) (.spT (.lf 14946872 14946872) (.lf 16215688 16443909))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_79_p3 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212560147820155463363245113344, 0, true⟩ ⟨6277101735386680763835789423212569819226712380396642762752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8712105 8712105) (.lf 9338840 9463359)) (.spT (.lf 8706017 8706017) (.lf 9334280 9458799))) (.lf 12169204 12169204)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_79_p4 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212569819226712380396642762752, 0, true⟩ ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8699941 8699941) (.lf 9328365 9456116)) (.spT (.lf 8693877 8693877) (.lf 9323814 9451566))) (.lf 12158520 12158520)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_79_p5 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212560147820155463363245113344, 0, true⟩ ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 14937319 14937319) (.lf 16207724 16435872)) (.spT (.lf 14927810 14927810) (.lf 16199821 16427970))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_79_p6 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21867543 21867543) (.lf 27400245 27400245)) (.spT (.lf 21854315 21854315) (.lf 27391720 27391720))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_79_p7 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423212589162039826214463438061568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8687824 8687824) (.lf 9314724 9440035)) (.spT (.lf 8681783 8681783) (.lf 9310178 9435489))) (.lf 12147882 12147882)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_79_p8 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212589162039826214463438061568, 0, true⟩ ⟨6277101735386680763835789423212598833446383131496835710976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8675753 8675753) (.lf 9305626 9430947)) (.spT (.lf 8669735 8669735) (.lf 9301082 9426403))) (.lf 12137289 12137289)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_79_p9 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423212598833446383131496835710976, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 14918346 14918346) (.lf 16191896 16416785)) (.spT (.lf 14908926 14908926) (.lf 16176114 16401003))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_79_p10 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212598833446383131496835710976, 0, true⟩ ⟨6277101735386680763835789423212608504852940048530233360384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8663728 8663728) (.lf 9296208 9421541)) (.spT (.lf 8657733 8657733) (.lf 9287130 9412462))) (.lf 12126741 12126741)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_79_p11 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212608504852940048530233360384, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8651749 8651749) (.lf 9282631 9407993)) (.spT (.lf 8645777 8645777) (.lf 9278098 9403461))) (.lf 12116238 12116238)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_79_p12 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212598833446383131496835710976, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 14899551 14899551) (.lf 16168169 16393022)) (.spT (.lf 14890219 14890219) (.lf 16160286 16385139))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_79_p13 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21841257 21841257) (.lf 27383359 27383359)) (.spT (.lf 21828368 21828368) (.lf 27375159 27375159))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_79 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8736573 8736573) (.lf 9364904 9493185)) (.spT (.lf 8730438 8730438) (.lf 9355772 9484053))) (.lf 12190708 12190708)) (.spT (.spC (.spT (.lf 8724315 8724315) (.lf 9351192 9478812)) (.spT (.lf 8718204 8718204) (.lf 9346631 9474250))) (.lf 12179933 12179933))) (.spC (.spT (.lf 14956470 14956470) (.lf 16223606 16451826)) (.spT (.lf 14946872 14946872) (.lf 16215688 16443909)))) (.spT (.spC (.spT (.spC (.spT (.lf 8712105 8712105) (.lf 9338840 9463359)) (.spT (.lf 8706017 8706017) (.lf 9334280 9458799))) (.lf 12169204 12169204)) (.spT (.spC (.spT (.lf 8699941 8699941) (.lf 9328365 9456116)) (.spT (.lf 8693877 8693877) (.lf 9323814 9451566))) (.lf 12158520 12158520))) (.spC (.spT (.lf 14937319 14937319) (.lf 16207724 16435872)) (.spT (.lf 14927810 14927810) (.lf 16199821 16427970))))) (.spC (.spT (.lf 21867543 21867543) (.lf 27400245 27400245)) (.spT (.lf 21854315 21854315) (.lf 27391720 27391720)))) (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8687824 8687824) (.lf 9314724 9440035)) (.spT (.lf 8681783 8681783) (.lf 9310178 9435489))) (.lf 12147882 12147882)) (.spT (.spC (.spT (.lf 8675753 8675753) (.lf 9305626 9430947)) (.spT (.lf 8669735 8669735) (.lf 9301082 9426403))) (.lf 12137289 12137289))) (.spC (.spT (.lf 14918346 14918346) (.lf 16191896 16416785)) (.spT (.lf 14908926 14908926) (.lf 16176114 16401003)))) (.spT (.spC (.spT (.spC (.spT (.lf 8663728 8663728) (.lf 9296208 9421541)) (.spT (.lf 8657733 8657733) (.lf 9287130 9412462))) (.lf 12126741 12126741)) (.spT (.spC (.spT (.lf 8651749 8651749) (.lf 9282631 9407993)) (.spT (.lf 8645777 8645777) (.lf 9278098 9403461))) (.lf 12116238 12116238))) (.spC (.spT (.lf 14899551 14899551) (.lf 16168169 16393022)) (.spT (.lf 14890219 14890219) (.lf 16160286 16385139))))) (.spC (.spT (.lf 21841257 21841257) (.lf 27383359 27383359)) (.spT (.lf 21828368 21828368) (.lf 27375159 27375159))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212560147820155463363245113344, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212550476413598546329847463936, 0, true⟩) (by decide +kernel) c4_B0b_sub_79_p0 c4_B0b_sub_79_p1) c4_B0b_sub_79_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212569819226712380396642762752, 0, true⟩) (by decide +kernel) c4_B0b_sub_79_p3 c4_B0b_sub_79_p4) c4_B0b_sub_79_p5)) c4_B0b_sub_79_p6) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212598833446383131496835710976, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212589162039826214463438061568, 0, true⟩) (by decide +kernel) c4_B0b_sub_79_p7 c4_B0b_sub_79_p8) c4_B0b_sub_79_p9) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212608504852940048530233360384, 0, true⟩) (by decide +kernel) c4_B0b_sub_79_p10 c4_B0b_sub_79_p11) c4_B0b_sub_79_p12)) c4_B0b_sub_79_p13))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8939320 8939320) (.lf 9560335 9687243)) (.spT (.lf 8932789 8932789) (.lf 9555667 9682574))) (.lf 12369577 12369577)) (.spT (.spC (.spT (.lf 8926271 8926271) (.lf 9550333 9677261)) (.spT (.lf 8919766 8919766) (.lf 9541011 9667939))) (.lf 12358029 12358029))) (.spC (.spT (.lf 15116396 15116396) (.lf 16377325 16605490)) (.spT (.lf 15106039 15106039) (.lf 16369340 16597505)))) (.spT (.spC (.spT (.spC (.spT (.lf 8913274 8913274) (.lf 9535727 9662744)) (.spT (.lf 8906795 8906795) (.lf 9531073 9658090))) (.lf 12346532 12346532)) (.spT (.spC (.spT (.lf 8900328 8900328) (.lf 9525733 9652771)) (.spT (.lf 8893875 8893875) (.lf 9516440 9643478))) (.lf 12335085 12335085))) (.spC (.spT (.lf 15095732 15095732) (.lf 16353432 16581561)) (.spT (.lf 15085474 15085474) (.lf 16345455 16573583))))) (.spC (.spT (.lf 21979748 21979748) (.lf 27474577 27474577)) (.spT (.lf 21965082 21965082) (.lf 27464670 27464670)))) (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8887434 8887434) (.lf 9512469 9639776)) (.spT (.lf 8881006 8881006) (.lf 9503184 9630491))) (.lf 12323688 12323688)) (.spT (.spC (.spT (.lf 8874590 8874590) (.lf 9497871 9625189)) (.spT (.lf 8868187 8868187) (.lf 9493234 9620551))) (.lf 12312341 12312341))) (.spC (.spT (.lf 15075265 15075265) (.lf 16337447 16565657)) (.spT (.lf 15065104 15065104) (.lf 16329485 16557696)))) (.spT (.spC (.spT (.spC (.spT (.lf 8861796 8861796) (.lf 9488662 9616093)) (.spT (.lf 8855418 8855418) (.lf 9479400 9606831))) (.lf 12301043 12301043)) (.spT (.spC (.spT (.lf 8849053 8849053) (.lf 9474742 9602204)) (.spT (.lf 8842700 8842700) (.lf 9465494 9592956))) (.lf 12289793 12289793))) (.spC (.spT (.lf 15054992 15054992) (.lf 16318914 16547001)) (.spT (.lf 15044928 15044928) (.lf 16310942 16539029))))) (.spC (.spT (.lf 21950603 21950603) (.lf 27454943 27454943)) (.spT (.lf 21936310 21936310) (.lf 27445394 27445394))))) = true) ∧
    (evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8836360 8836360) (.lf 9459475 9587074)) (.spT (.lf 8830032 8830032) (.lf 9454859 9582458))) (.lf 12278593 12278593)) (.spT (.spC (.spT (.lf 8823716 8823716) (.lf 9450269 9577899)) (.spT (.lf 8817412 8817412) (.lf 9441049 9568679))) (.lf 12267441 12267441))) (.spC (.spT (.lf 15034912 15034912) (.lf 16295040 16523189)) (.spT (.lf 15024943 15024943) (.lf 16287080 16515228)))) (.spT (.spC (.spT (.spC (.spT (.lf 8811121 8811121) (.lf 9436453 9564145)) (.spT (.lf 8804842 8804842) (.lf 9431848 9559539))) (.lf 12256337 12256337)) (.spT (.spC (.spT (.lf 8798576 8798576) (.lf 9422650 9550363)) (.spT (.lf 8792321 8792321) (.lf 9418049 9545762))) (.lf 12245281 12245281))) (.spC (.spT (.lf 15015022 15015022) (.lf 16279158 16507271)) (.spT (.lf 15005148 15005148) (.lf 16271205 16499318))))) (.spC (.spT (.lf 21922199 21922199) (.lf 27436021 27436021)) (.spT (.lf 21908269 21908269) (.lf 27426822 27426822)))) (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8786079 8786079) (.lf 9413448 9541429)) (.spT (.lf 8779849 8779849) (.lf 9404260 9532241))) (.lf 12234272 12234272)) (.spT (.spC (.spT (.lf 8773630 8773630) (.lf 9399675 9527676)) (.spT (.lf 8767424 8767424) (.lf 9395085 9523086))) (.lf 12223311 12223311))) (.spC (.spT (.lf 14995320 14995320) (.lf 16263268 16491463)) (.spT (.lf 14985539 14985539) (.lf 16255331 16483526)))) (.spT (.spC (.spT (.spC (.spT (.lf 8761230 8761230) (.lf 9385919 9513982)) (.spT (.lf 8755048 8755048) (.lf 9381334 9509397))) (.lf 12212396 12212396)) (.spT (.spC (.spT (.lf 8748878 8748878) (.lf 9376753 9504837)) (.spT (.lf 8742719 8742719) (.lf 9367592 9495675))) (.lf 12201529 12201529))) (.spC (.spT (.lf 14975803 14975803) (.lf 16239472 16467631)) (.spT (.lf 14966114 14966114) (.lf 16231543 16459702))))) (.spC (.spT (.lf 21894518 21894518) (.lf 27417794 27417794)) (.spT (.lf 21880944 21880944) (.lf 27408936 27408936))))) = true) ∧
    (evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8736573 8736573) (.lf 9364904 9493185)) (.spT (.lf 8730438 8730438) (.lf 9355772 9484053))) (.lf 12190708 12190708)) (.spT (.spC (.spT (.lf 8724315 8724315) (.lf 9351192 9478812)) (.spT (.lf 8718204 8718204) (.lf 9346631 9474250))) (.lf 12179933 12179933))) (.spC (.spT (.lf 14956470 14956470) (.lf 16223606 16451826)) (.spT (.lf 14946872 14946872) (.lf 16215688 16443909)))) (.spT (.spC (.spT (.spC (.spT (.lf 8712105 8712105) (.lf 9338840 9463359)) (.spT (.lf 8706017 8706017) (.lf 9334280 9458799))) (.lf 12169204 12169204)) (.spT (.spC (.spT (.lf 8699941 8699941) (.lf 9328365 9456116)) (.spT (.lf 8693877 8693877) (.lf 9323814 9451566))) (.lf 12158520 12158520))) (.spC (.spT (.lf 14937319 14937319) (.lf 16207724 16435872)) (.spT (.lf 14927810 14927810) (.lf 16199821 16427970))))) (.spC (.spT (.lf 21867543 21867543) (.lf 27400245 27400245)) (.spT (.lf 21854315 21854315) (.lf 27391720 27391720)))) (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8687824 8687824) (.lf 9314724 9440035)) (.spT (.lf 8681783 8681783) (.lf 9310178 9435489))) (.lf 12147882 12147882)) (.spT (.spC (.spT (.lf 8675753 8675753) (.lf 9305626 9430947)) (.spT (.lf 8669735 8669735) (.lf 9301082 9426403))) (.lf 12137289 12137289))) (.spC (.spT (.lf 14918346 14918346) (.lf 16191896 16416785)) (.spT (.lf 14908926 14908926) (.lf 16176114 16401003)))) (.spT (.spC (.spT (.spC (.spT (.lf 8663728 8663728) (.lf 9296208 9421541)) (.spT (.lf 8657733 8657733) (.lf 9287130 9412462))) (.lf 12126741 12126741)) (.spT (.spC (.spT (.lf 8651749 8651749) (.lf 9282631 9407993)) (.spT (.lf 8645777 8645777) (.lf 9278098 9403461))) (.lf 12116238 12116238))) (.spC (.spT (.lf 14899551 14899551) (.lf 16168169 16393022)) (.spT (.lf 14890219 14890219) (.lf 16160286 16385139))))) (.spC (.spT (.lf 21841257 21841257) (.lf 27383359 27383359)) (.spT (.lf 21828368 21828368) (.lf 27375159 27375159))))) = true) :=
  ⟨c4_B0b_sub_77, c4_B0b_sub_78, c4_B0b_sub_79⟩

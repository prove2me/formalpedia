-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1a_P02_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:41:40.11692+00:00
-- url     : https://prove2.me/submissions/feb243fb-7a6b-42dc-aaa9-7cfd972cdb0b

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

private theorem c4_B1a_sub_41_p0 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423209997225082572449512868020224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9470743 9470743) (.lf 10351857 11030579)) (.spT (.lf 9456672 9456672) (.lf 10341758 11015430))) (.lf 15602280 15602280)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_41_p1 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209997225082572449512868020224, 0, true⟩ ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9442660 9442660) (.lf 10326677 11000660)) (.spT (.lf 9428704 9428704) (.lf 10316598 10985540))) (.lf 15578283 15578283)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_41_p2 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20513143 20513143) (.lf 22200265 23705533)) (.spT (.lf 20492369 20492369) (.lf 22178564 23683832))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_41_p3 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩ ⟨6277101735386680763835789423210016567895686283579663319040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9414804 9414804) (.lf 10301508 10972974)) (.spT (.lf 9400962 9400962) (.lf 10291448 10957884))) (.lf 15554506 15554506)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_41_p4 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423210016567895686283579663319040, 0, true⟩ ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9387175 9387175) (.lf 10276402 10946015)) (.spT (.lf 9373443 9373443) (.lf 10266371 10930969))) (.lf 15530946 15530946)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_41_p5 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩ ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20471809 20471809) (.lf 22178628 23674729)) (.spT (.lf 20451461 20451461) (.lf 22156969 23653070))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_41_p6 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423210035910708800117646458617856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9359767 9359767) (.lf 10251332 10918665)) (.spT (.lf 9346146 9346146) (.lf 10241316 10903641))) (.lf 15507600 15507600)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_41_p7 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423210035910708800117646458617856, 0, true⟩ ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9332579 9332579) (.lf 10226317 10889051)) (.spT (.lf 9319067 9319067) (.lf 10216325 10874064))) (.lf 15484467 15484467)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_41_p8 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20431321 20431321) (.lf 22135310 23628044)) (.spT (.lf 20411387 20411387) (.lf 22113714 23606448))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_41_p9 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩ ⟨6277101735386680763835789423210055253521913951713253916672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9305609 9305609) (.lf 10201749 10862464)) (.spT (.lf 9292204 9292204) (.lf 10186812 10847527))) (.lf 15461542 15461542)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_41_p10 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423210055253521913951713253916672, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9278853 9278853) (.lf 10177142 10833073)) (.spT (.lf 9265554 9265554) (.lf 10167218 10823149))) (.lf 15438825 15438825)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_41_p11 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20391657 20391657) (.lf 22092119 23584185)) (.spT (.lf 20372127 20372127) (.lf 22070566 23562632))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_41 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9470743 9470743) (.lf 10351857 11030579)) (.spT (.lf 9456672 9456672) (.lf 10341758 11015430))) (.lf 15602280 15602280)) (.spT (.spC (.spT (.lf 9442660 9442660) (.lf 10326677 11000660)) (.spT (.lf 9428704 9428704) (.lf 10316598 10985540))) (.lf 15578283 15578283))) (.spC (.spT (.lf 20513143 20513143) (.lf 22200265 23705533)) (.spT (.lf 20492369 20492369) (.lf 22178564 23683832)))) (.spT (.spC (.spT (.spC (.spT (.lf 9414804 9414804) (.lf 10301508 10972974)) (.spT (.lf 9400962 9400962) (.lf 10291448 10957884))) (.lf 15554506 15554506)) (.spT (.spC (.spT (.lf 9387175 9387175) (.lf 10276402 10946015)) (.spT (.lf 9373443 9373443) (.lf 10266371 10930969))) (.lf 15530946 15530946))) (.spC (.spT (.lf 20471809 20471809) (.lf 22178628 23674729)) (.spT (.lf 20451461 20451461) (.lf 22156969 23653070))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9359767 9359767) (.lf 10251332 10918665)) (.spT (.lf 9346146 9346146) (.lf 10241316 10903641))) (.lf 15507600 15507600)) (.spT (.spC (.spT (.lf 9332579 9332579) (.lf 10226317 10889051)) (.spT (.lf 9319067 9319067) (.lf 10216325 10874064))) (.lf 15484467 15484467))) (.spC (.spT (.lf 20431321 20431321) (.lf 22135310 23628044)) (.spT (.lf 20411387 20411387) (.lf 22113714 23606448)))) (.spT (.spC (.spT (.spC (.spT (.lf 9305609 9305609) (.lf 10201749 10862464)) (.spT (.lf 9292204 9292204) (.lf 10186812 10847527))) (.lf 15461542 15461542)) (.spT (.spC (.spT (.lf 9278853 9278853) (.lf 10177142 10833073)) (.spT (.lf 9265554 9265554) (.lf 10167218 10823149))) (.lf 15438825 15438825))) (.spC (.spT (.lf 20391657 20391657) (.lf 22092119 23584185)) (.spT (.lf 20372127 20372127) (.lf 22070566 23562632)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209997225082572449512868020224, 0, true⟩) (by decide +kernel) c4_B1a_sub_41_p0 c4_B1a_sub_41_p1) c4_B1a_sub_41_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210016567895686283579663319040, 0, true⟩) (by decide +kernel) c4_B1a_sub_41_p3 c4_B1a_sub_41_p4) c4_B1a_sub_41_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210035910708800117646458617856, 0, true⟩) (by decide +kernel) c4_B1a_sub_41_p6 c4_B1a_sub_41_p7) c4_B1a_sub_41_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210055253521913951713253916672, 0, true⟩) (by decide +kernel) c4_B1a_sub_41_p9 c4_B1a_sub_41_p10) c4_B1a_sub_41_p11)))

private theorem c4_B1a_sub_42_p0 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210074596335027785780049215488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9252309 9252309) (.lf 10157417 10811030)) (.spT (.lf 9239115 9239115) (.lf 10142567 10796180))) (.lf 15416312 15416312)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_42_p1 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423210074596335027785780049215488, 0, true⟩ ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9225974 9225974) (.lf 10127659 10781579)) (.spT (.lf 9212884 9212884) (.lf 10117778 10766758))) (.lf 15394000 15394000)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_42_p2 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20352797 20352797) (.lf 22060056 23542827)) (.spT (.lf 20333662 20333662) (.lf 22060056 23542827))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_42_p3 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩ ⟨6277101735386680763835789423210093939148141619846844514304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9199846 9199846) (.lf 10098036 10752049)) (.spT (.lf 9186859 9186859) (.lf 10093105 10742188))) (.lf 15371888 15371888)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_42_p4 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423210093939148141619846844514304, 0, true⟩ ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9173923 9173923) (.lf 10078236 10727644)) (.spT (.lf 9161038 9161038) (.lf 10068394 10717802))) (.lf 15349973 15349973)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_42_p5 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩ ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20314721 20314721) (.lf 22038471 23512143)) (.spT (.lf 20295972 20295972) (.lf 22017012 23490684))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_42_p6 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423210113281961255453913639813120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9148203 9148203) (.lf 10057850 10701533)) (.spT (.lf 9135417 9135417) (.lf 10043109 10691706))) (.lf 15328252 15328252)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_42_p7 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423210113281961255453913639813120, 0, true⟩ ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9122682 9122682) (.lf 10033416 10673028)) (.spT (.lf 9109995 9109995) (.lf 10023608 10663221))) (.lf 15306724 15306724)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_42_p8 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20277411 20277411) (.lf 22011851 23479063)) (.spT (.lf 20259038 20259038) (.lf 21990313 23457524))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_42_p9 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩ ⟨6277101735386680763835789423210132624774369287980435111936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9097358 9097358) (.lf 10004438 10651966)) (.spT (.lf 9084770 9084770) (.lf 9994696 10642225))) (.lf 15285386 15285386)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_42_p10 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423210132624774369287980435111936, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9072230 9072230) (.lf 9984974 10626907)) (.spT (.lf 9059738 9059738) (.lf 9975242 10617175))) (.lf 15264236 15264236)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_42_p11 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20240849 20240849) (.lf 21968922 23437838)) (.spT (.lf 20222842 20222842) (.lf 21968922 23427090))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_42 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9252309 9252309) (.lf 10157417 10811030)) (.spT (.lf 9239115 9239115) (.lf 10142567 10796180))) (.lf 15416312 15416312)) (.spT (.spC (.spT (.lf 9225974 9225974) (.lf 10127659 10781579)) (.spT (.lf 9212884 9212884) (.lf 10117778 10766758))) (.lf 15394000 15394000))) (.spC (.spT (.lf 20352797 20352797) (.lf 22060056 23542827)) (.spT (.lf 20333662 20333662) (.lf 22060056 23542827)))) (.spT (.spC (.spT (.spC (.spT (.lf 9199846 9199846) (.lf 10098036 10752049)) (.spT (.lf 9186859 9186859) (.lf 10093105 10742188))) (.lf 15371888 15371888)) (.spT (.spC (.spT (.lf 9173923 9173923) (.lf 10078236 10727644)) (.spT (.lf 9161038 9161038) (.lf 10068394 10717802))) (.lf 15349973 15349973))) (.spC (.spT (.lf 20314721 20314721) (.lf 22038471 23512143)) (.spT (.lf 20295972 20295972) (.lf 22017012 23490684))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9148203 9148203) (.lf 10057850 10701533)) (.spT (.lf 9135417 9135417) (.lf 10043109 10691706))) (.lf 15328252 15328252)) (.spT (.spC (.spT (.lf 9122682 9122682) (.lf 10033416 10673028)) (.spT (.lf 9109995 9109995) (.lf 10023608 10663221))) (.lf 15306724 15306724))) (.spC (.spT (.lf 20277411 20277411) (.lf 22011851 23479063)) (.spT (.lf 20259038 20259038) (.lf 21990313 23457524)))) (.spT (.spC (.spT (.spC (.spT (.lf 9097358 9097358) (.lf 10004438 10651966)) (.spT (.lf 9084770 9084770) (.lf 9994696 10642225))) (.lf 15285386 15285386)) (.spT (.spC (.spT (.lf 9072230 9072230) (.lf 9984974 10626907)) (.spT (.lf 9059738 9059738) (.lf 9975242 10617175))) (.lf 15264236 15264236))) (.spC (.spT (.lf 20240849 20240849) (.lf 21968922 23437838)) (.spT (.lf 20222842 20222842) (.lf 21968922 23427090)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210074596335027785780049215488, 0, true⟩) (by decide +kernel) c4_B1a_sub_42_p0 c4_B1a_sub_42_p1) c4_B1a_sub_42_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210093939148141619846844514304, 0, true⟩) (by decide +kernel) c4_B1a_sub_42_p3 c4_B1a_sub_42_p4) c4_B1a_sub_42_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210113281961255453913639813120, 0, true⟩) (by decide +kernel) c4_B1a_sub_42_p6 c4_B1a_sub_42_p7) c4_B1a_sub_42_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210132624774369287980435111936, 0, true⟩) (by decide +kernel) c4_B1a_sub_42_p9 c4_B1a_sub_42_p10) c4_B1a_sub_42_p11)))

private theorem c4_B1a_sub_43_p0 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36629073 36629073) (.lf 39495654 42755062)) (.spT (.lf 36480648 36480648) (.lf 39380057 42600933))) (.spC (.spT (.lf 36337560 36337560) (.lf 39245588 42447179)) (.spT (.lf 36199565 36199565) (.lf 39130779 42313235)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_43_p1 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36066434 36066434) (.lf 38997165 42179695)) (.spT (.lf 35937950 35937950) (.lf 38902050 42046534))) (.spC (.spT (.lf 35813912 35813912) (.lf 38788245 41913707)) (.spT (.lf 35694126 35694126) (.lf 38693686 41800235)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_43_p2 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 35578413 35578413) (.lf 38582769 41688798)) (.spT (.lf 35466601 35466601) (.lf 38507486 41575873))) (.spC (.spT (.lf 35358529 35358529) (.lf 38394927 41463241)) (.spT (.lf 35254043 35254043) (.lf 38320010 41350866)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_43_p3 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 35152999 35152999) (.lf 38225723 41256395)) (.spT (.lf 35055260 35055260) (.lf 38151172 41163207))) (.spC (.spT (.lf 34960696 34960696) (.lf 38076749 41051618)) (.spT (.lf 34869182 34869182) (.lf 38002453 40977322)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_43_p4 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34780603 34780603) (.lf 37914794 40873499)) (.spT (.lf 34694847 34694847) (.lf 37840814 40799519))) (.spC (.spT (.lf 34611807 34611807) (.lf 37785392 40725593)) (.spT (.lf 34531384 34531384) (.lf 37711665 40633434)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_43_p5 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34453481 34453481) (.lf 37656395 40559750)) (.spT (.lf 34378007 34378007) (.lf 37582919 40486274))) (.spC (.spT (.lf 34304875 34304875) (.lf 37527973 40412995)) (.spT (.lf 34234002 34234002) (.lf 37473027 40358049)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_43_p6 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34165308 34165308) (.lf 37418505 40285228)) (.spT (.lf 34098720 34098720) (.lf 37363746 40212217))) (.spC (.spT (.lf 34034163 34034163) (.lf 37290868 40139330)) (.spT (.lf 33971570 33971570) (.lf 37254451 40084704)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_43_p7 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33910873 33910873) (.lf 37218176 40030274)) (.spT (.lf 33852012 33852012) (.lf 37163710 39975808))) (.spC (.spT (.lf 33794924 33794924) (.lf 37127435 39921396)) (.spT (.lf 33739552 33739552) (.lf 37073076 39867037)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_43 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 36629073 36629073) (.lf 39495654 42755062)) (.spT (.lf 36480648 36480648) (.lf 39380057 42600933))) (.spC (.spT (.lf 36337560 36337560) (.lf 39245588 42447179)) (.spT (.lf 36199565 36199565) (.lf 39130779 42313235)))) (.spC (.spC (.spT (.lf 36066434 36066434) (.lf 38997165 42179695)) (.spT (.lf 35937950 35937950) (.lf 38902050 42046534))) (.spC (.spT (.lf 35813912 35813912) (.lf 38788245 41913707)) (.spT (.lf 35694126 35694126) (.lf 38693686 41800235))))) (.spC (.spC (.spC (.spT (.lf 35578413 35578413) (.lf 38582769 41688798)) (.spT (.lf 35466601 35466601) (.lf 38507486 41575873))) (.spC (.spT (.lf 35358529 35358529) (.lf 38394927 41463241)) (.spT (.lf 35254043 35254043) (.lf 38320010 41350866)))) (.spC (.spC (.spT (.lf 35152999 35152999) (.lf 38225723 41256395)) (.spT (.lf 35055260 35055260) (.lf 38151172 41163207))) (.spC (.spT (.lf 34960696 34960696) (.lf 38076749 41051618)) (.spT (.lf 34869182 34869182) (.lf 38002453 40977322)))))) (.spC (.spC (.spC (.spC (.spT (.lf 34780603 34780603) (.lf 37914794 40873499)) (.spT (.lf 34694847 34694847) (.lf 37840814 40799519))) (.spC (.spT (.lf 34611807 34611807) (.lf 37785392 40725593)) (.spT (.lf 34531384 34531384) (.lf 37711665 40633434)))) (.spC (.spC (.spT (.lf 34453481 34453481) (.lf 37656395 40559750)) (.spT (.lf 34378007 34378007) (.lf 37582919 40486274))) (.spC (.spT (.lf 34304875 34304875) (.lf 37527973 40412995)) (.spT (.lf 34234002 34234002) (.lf 37473027 40358049))))) (.spC (.spC (.spC (.spT (.lf 34165308 34165308) (.lf 37418505 40285228)) (.spT (.lf 34098720 34098720) (.lf 37363746 40212217))) (.spC (.spT (.lf 34034163 34034163) (.lf 37290868 40139330)) (.spT (.lf 33971570 33971570) (.lf 37254451 40084704)))) (.spC (.spC (.spT (.lf 33910873 33910873) (.lf 37218176 40030274)) (.spT (.lf 33852012 33852012) (.lf 37163710 39975808))) (.spC (.spT (.lf 33794924 33794924) (.lf 37127435 39921396)) (.spT (.lf 33739552 33739552) (.lf 37073076 39867037))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩) (by decide +kernel) c4_B1a_sub_43_p0 c4_B1a_sub_43_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩) (by decide +kernel) c4_B1a_sub_43_p2 c4_B1a_sub_43_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩) (by decide +kernel) c4_B1a_sub_43_p4 c4_B1a_sub_43_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩) (by decide +kernel) c4_B1a_sub_43_p6 c4_B1a_sub_43_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9470743 9470743) (.lf 10351857 11030579)) (.spT (.lf 9456672 9456672) (.lf 10341758 11015430))) (.lf 15602280 15602280)) (.spT (.spC (.spT (.lf 9442660 9442660) (.lf 10326677 11000660)) (.spT (.lf 9428704 9428704) (.lf 10316598 10985540))) (.lf 15578283 15578283))) (.spC (.spT (.lf 20513143 20513143) (.lf 22200265 23705533)) (.spT (.lf 20492369 20492369) (.lf 22178564 23683832)))) (.spT (.spC (.spT (.spC (.spT (.lf 9414804 9414804) (.lf 10301508 10972974)) (.spT (.lf 9400962 9400962) (.lf 10291448 10957884))) (.lf 15554506 15554506)) (.spT (.spC (.spT (.lf 9387175 9387175) (.lf 10276402 10946015)) (.spT (.lf 9373443 9373443) (.lf 10266371 10930969))) (.lf 15530946 15530946))) (.spC (.spT (.lf 20471809 20471809) (.lf 22178628 23674729)) (.spT (.lf 20451461 20451461) (.lf 22156969 23653070))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9359767 9359767) (.lf 10251332 10918665)) (.spT (.lf 9346146 9346146) (.lf 10241316 10903641))) (.lf 15507600 15507600)) (.spT (.spC (.spT (.lf 9332579 9332579) (.lf 10226317 10889051)) (.spT (.lf 9319067 9319067) (.lf 10216325 10874064))) (.lf 15484467 15484467))) (.spC (.spT (.lf 20431321 20431321) (.lf 22135310 23628044)) (.spT (.lf 20411387 20411387) (.lf 22113714 23606448)))) (.spT (.spC (.spT (.spC (.spT (.lf 9305609 9305609) (.lf 10201749 10862464)) (.spT (.lf 9292204 9292204) (.lf 10186812 10847527))) (.lf 15461542 15461542)) (.spT (.spC (.spT (.lf 9278853 9278853) (.lf 10177142 10833073)) (.spT (.lf 9265554 9265554) (.lf 10167218 10823149))) (.lf 15438825 15438825))) (.spC (.spT (.lf 20391657 20391657) (.lf 22092119 23584185)) (.spT (.lf 20372127 20372127) (.lf 22070566 23562632)))))) = true) ∧
    (evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9252309 9252309) (.lf 10157417 10811030)) (.spT (.lf 9239115 9239115) (.lf 10142567 10796180))) (.lf 15416312 15416312)) (.spT (.spC (.spT (.lf 9225974 9225974) (.lf 10127659 10781579)) (.spT (.lf 9212884 9212884) (.lf 10117778 10766758))) (.lf 15394000 15394000))) (.spC (.spT (.lf 20352797 20352797) (.lf 22060056 23542827)) (.spT (.lf 20333662 20333662) (.lf 22060056 23542827)))) (.spT (.spC (.spT (.spC (.spT (.lf 9199846 9199846) (.lf 10098036 10752049)) (.spT (.lf 9186859 9186859) (.lf 10093105 10742188))) (.lf 15371888 15371888)) (.spT (.spC (.spT (.lf 9173923 9173923) (.lf 10078236 10727644)) (.spT (.lf 9161038 9161038) (.lf 10068394 10717802))) (.lf 15349973 15349973))) (.spC (.spT (.lf 20314721 20314721) (.lf 22038471 23512143)) (.spT (.lf 20295972 20295972) (.lf 22017012 23490684))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9148203 9148203) (.lf 10057850 10701533)) (.spT (.lf 9135417 9135417) (.lf 10043109 10691706))) (.lf 15328252 15328252)) (.spT (.spC (.spT (.lf 9122682 9122682) (.lf 10033416 10673028)) (.spT (.lf 9109995 9109995) (.lf 10023608 10663221))) (.lf 15306724 15306724))) (.spC (.spT (.lf 20277411 20277411) (.lf 22011851 23479063)) (.spT (.lf 20259038 20259038) (.lf 21990313 23457524)))) (.spT (.spC (.spT (.spC (.spT (.lf 9097358 9097358) (.lf 10004438 10651966)) (.spT (.lf 9084770 9084770) (.lf 9994696 10642225))) (.lf 15285386 15285386)) (.spT (.spC (.spT (.lf 9072230 9072230) (.lf 9984974 10626907)) (.spT (.lf 9059738 9059738) (.lf 9975242 10617175))) (.lf 15264236 15264236))) (.spC (.spT (.lf 20240849 20240849) (.lf 21968922 23437838)) (.spT (.lf 20222842 20222842) (.lf 21968922 23427090)))))) = true) ∧
    (evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 36629073 36629073) (.lf 39495654 42755062)) (.spT (.lf 36480648 36480648) (.lf 39380057 42600933))) (.spC (.spT (.lf 36337560 36337560) (.lf 39245588 42447179)) (.spT (.lf 36199565 36199565) (.lf 39130779 42313235)))) (.spC (.spC (.spT (.lf 36066434 36066434) (.lf 38997165 42179695)) (.spT (.lf 35937950 35937950) (.lf 38902050 42046534))) (.spC (.spT (.lf 35813912 35813912) (.lf 38788245 41913707)) (.spT (.lf 35694126 35694126) (.lf 38693686 41800235))))) (.spC (.spC (.spC (.spT (.lf 35578413 35578413) (.lf 38582769 41688798)) (.spT (.lf 35466601 35466601) (.lf 38507486 41575873))) (.spC (.spT (.lf 35358529 35358529) (.lf 38394927 41463241)) (.spT (.lf 35254043 35254043) (.lf 38320010 41350866)))) (.spC (.spC (.spT (.lf 35152999 35152999) (.lf 38225723 41256395)) (.spT (.lf 35055260 35055260) (.lf 38151172 41163207))) (.spC (.spT (.lf 34960696 34960696) (.lf 38076749 41051618)) (.spT (.lf 34869182 34869182) (.lf 38002453 40977322)))))) (.spC (.spC (.spC (.spC (.spT (.lf 34780603 34780603) (.lf 37914794 40873499)) (.spT (.lf 34694847 34694847) (.lf 37840814 40799519))) (.spC (.spT (.lf 34611807 34611807) (.lf 37785392 40725593)) (.spT (.lf 34531384 34531384) (.lf 37711665 40633434)))) (.spC (.spC (.spT (.lf 34453481 34453481) (.lf 37656395 40559750)) (.spT (.lf 34378007 34378007) (.lf 37582919 40486274))) (.spC (.spT (.lf 34304875 34304875) (.lf 37527973 40412995)) (.spT (.lf 34234002 34234002) (.lf 37473027 40358049))))) (.spC (.spC (.spC (.spT (.lf 34165308 34165308) (.lf 37418505 40285228)) (.spT (.lf 34098720 34098720) (.lf 37363746 40212217))) (.spC (.spT (.lf 34034163 34034163) (.lf 37290868 40139330)) (.spT (.lf 33971570 33971570) (.lf 37254451 40084704)))) (.spC (.spC (.spT (.lf 33910873 33910873) (.lf 37218176 40030274)) (.spT (.lf 33852012 33852012) (.lf 37163710 39975808))) (.spC (.spT (.lf 33794924 33794924) (.lf 37127435 39921396)) (.spT (.lf 33739552 33739552) (.lf 37073076 39867037))))))) = true) :=
  ⟨c4_B1a_sub_41, c4_B1a_sub_42, c4_B1a_sub_43⟩

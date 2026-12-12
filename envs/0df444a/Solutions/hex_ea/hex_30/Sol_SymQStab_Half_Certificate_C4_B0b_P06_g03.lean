-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0b_P06_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:18:54.948793+00:00
-- url     : https://prove2.me/submissions/c8336c19-602a-479b-ba29-8464f34473ae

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

private theorem c4_B0b_sub_106_p0 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217299137033044809728093323264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9660918 9825815) (.lf 12230548 12230548)) (.spT (.lf 9651483 9816401) (.lf 12218129 12218129))) (.spC (.spT (.lf 14710167 14710167) (.lf 15810760 16088163)) (.spT (.lf 14697527 14697527) (.lf 15795334 16072738)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_106_p1 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423217299137033044809728093323264, 0, true⟩ ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9641975 9805773) (.lf 12205763 12205763)) (.spT (.lf 9627851 9791680) (.lf 12193449 12193449))) (.spC (.spT (.lf 14684944 14684944) (.lf 15785074 16063546)) (.spT (.lf 14672419 14672419) (.lf 15769666 16048139)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_106_p2 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20902609 20902609) (.lf 25861624 25861624)) (.spT (.lf 20876363 20876363) (.lf 25834514 25834514))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_106_p3 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423217376508285500145995274518528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spC (.spT (.spC (.lf 9618499 9782732) (.lf 9618499 9782732)) (.lf 12181188 12181188)) (.spT (.spC (.lf 9609101 9773355) (.lf 9604409 9763971)) (.lf 12168980 12168980))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_106_p4 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423217376508285500145995274518528, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 14659951 14659951) (.lf 15759627 16038300)) (.spT (.lf 14647539 14647539) (.lf 15744237 16022910))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_106_p5 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423217376508285500145995274518528, 0, true⟩ ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spC (.spT (.lf 9600121 9737983) (.lf 12156824 12156824)) (.spT (.spC (.lf 9586072 9750391) (.lf 9581391 9741030)) (.lf 12144719 12144719))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_106_p6 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423217376508285500145995274518528, 0, true⟩ ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 14635183 14635183) (.lf 15731192 16009815)) (.spT (.lf 14622884 14622884) (.lf 15723511 15994452))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_106_p7 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20850388 20850388) (.lf 25807708 25807708)) (.spT (.lf 20824680 20824680) (.lf 25781204 25781204))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_106 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9660918 9825815) (.lf 12230548 12230548)) (.spT (.lf 9651483 9816401) (.lf 12218129 12218129))) (.spC (.spT (.lf 14710167 14710167) (.lf 15810760 16088163)) (.spT (.lf 14697527 14697527) (.lf 15795334 16072738)))) (.spT (.spC (.spT (.lf 9641975 9805773) (.lf 12205763 12205763)) (.spT (.lf 9627851 9791680) (.lf 12193449 12193449))) (.spC (.spT (.lf 14684944 14684944) (.lf 15785074 16063546)) (.spT (.lf 14672419 14672419) (.lf 15769666 16048139))))) (.spC (.spT (.lf 20902609 20902609) (.lf 25861624 25861624)) (.spT (.lf 20876363 20876363) (.lf 25834514 25834514)))) (.spT (.spC (.spT (.spC (.spT (.spC (.lf 9618499 9782732) (.lf 9618499 9782732)) (.lf 12181188 12181188)) (.spT (.spC (.lf 9609101 9773355) (.lf 9604409 9763971)) (.lf 12168980 12168980))) (.spC (.spT (.lf 14659951 14659951) (.lf 15759627 16038300)) (.spT (.lf 14647539 14647539) (.lf 15744237 16022910)))) (.spT (.spC (.spT (.lf 9600121 9737983) (.lf 12156824 12156824)) (.spT (.spC (.lf 9586072 9750391) (.lf 9581391 9741030)) (.lf 12144719 12144719))) (.spC (.spT (.lf 14635183 14635183) (.lf 15731192 16009815)) (.spT (.lf 14622884 14622884) (.lf 15723511 15994452))))) (.spC (.spT (.lf 20850388 20850388) (.lf 25807708 25807708)) (.spT (.lf 20824680 20824680) (.lf 25781204 25781204))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217299137033044809728093323264, 0, true⟩) (by decide +kernel) c4_B0b_sub_106_p0 c4_B0b_sub_106_p1) c4_B0b_sub_106_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217376508285500145995274518528, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) c4_B0b_sub_106_p3 c4_B0b_sub_106_p4) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) c4_B0b_sub_106_p5 c4_B0b_sub_106_p6)) c4_B0b_sub_106_p7))

private theorem c4_B0b_sub_107_p0 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423217434536724841648195660414976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9038148 9038148) (.lf 9576719 9735581)) (.spT (.lf 9032253 9032253) (.lf 9572043 9730905))) (.lf 12132666 12132666)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_107_p1 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423217434536724841648195660414976, 0, true⟩ ⟨6277101735386680763835789423217453879537955482262455713792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.lf 9567376 9704593) (.spT (.lf 9020496 9020496) (.lf 9558033 9718607))) (.lf 12120664 12120664)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_107_p2 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423217453879537955482262455713792, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 14610640 14610640) (.lf 15705783 15980976)) (.spT (.lf 14598451 14598451) (.lf 15698114 15973307))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_107_p3 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423217453879537955482262455713792, 0, true⟩ ⟨6277101735386680763835789423217473222351069316329251012608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9014634 9014634) (.lf 9553279 9711026)) (.spT (.lf 9008784 9008784) (.lf 9548614 9706361))) (.lf 12108713 12108713)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_107_p4 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423217473222351069316329251012608, 0, true⟩ ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9002946 9002946) (.lf 9543952 9698731)) (.spT (.lf 8997118 8997118) (.lf 9539289 9694068))) (.lf 12096812 12096812)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_107_p5 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423217453879537955482262455713792, 0, true⟩ ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 14586317 14586317) (.lf 15682641 15958919)) (.spT (.lf 14574238 14574238) (.lf 15674983 15943604))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_107_p6 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20799237 20799237) (.lf 25754997 25754997)) (.spT (.lf 20774056 20774056) (.lf 25729084 25729084))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_107_p7 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423217511907977296984462841610240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8991302 8991302) (.lf 9530156 9686576)) (.spT (.lf 8985498 8985498) (.lf 9525500 9681920))) (.lf 12084962 12084962)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_107_p8 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423217511907977296984462841610240, 0, true⟩ ⟨6277101735386680763835789423217531250790410818529636909056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8979704 8979704) (.lf 9516179 9677883)) (.spT (.lf 8973922 8973922) (.lf 9511528 9668581))) (.lf 12073162 12073162)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_107_p9 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423217531250790410818529636909056, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 14562213 14562213) (.lf 15660715 15935448)) (.spT (.lf 14550242 14550242) (.lf 15653076 15920170))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_107_p10 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423217531250790410818529636909056, 0, true⟩ ⟨6277101735386680763835789423217550593603524652596432207872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8968151 8968151) (.lf 9507424 9663460)) (.spT (.lf 8962390 8962390) (.lf 9502777 9658814))) (.lf 12061411 12061411)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_107_p11 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423217550593603524652596432207872, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8956642 8956642) (.lf 9498144 9654203)) (.spT (.lf 8950904 8950904) (.lf 9488859 9644919))) (.lf 12049710 12049710)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_107_p12 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423217531250790410818529636909056, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 14538325 14538325) (.lf 15640723 15912544)) (.spT (.lf 14526461 14526461) (.lf 15625448 15897270))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_107_p13 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20749133 20749133) (.lf 25703463 25703463)) (.spT (.lf 20724466 20724466) (.lf 25678129 25678129))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_107 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9038148 9038148) (.lf 9576719 9735581)) (.spT (.lf 9032253 9032253) (.lf 9572043 9730905))) (.lf 12132666 12132666)) (.spT (.spC (.lf 9567376 9704593) (.spT (.lf 9020496 9020496) (.lf 9558033 9718607))) (.lf 12120664 12120664))) (.spC (.spT (.lf 14610640 14610640) (.lf 15705783 15980976)) (.spT (.lf 14598451 14598451) (.lf 15698114 15973307)))) (.spT (.spC (.spT (.spC (.spT (.lf 9014634 9014634) (.lf 9553279 9711026)) (.spT (.lf 9008784 9008784) (.lf 9548614 9706361))) (.lf 12108713 12108713)) (.spT (.spC (.spT (.lf 9002946 9002946) (.lf 9543952 9698731)) (.spT (.lf 8997118 8997118) (.lf 9539289 9694068))) (.lf 12096812 12096812))) (.spC (.spT (.lf 14586317 14586317) (.lf 15682641 15958919)) (.spT (.lf 14574238 14574238) (.lf 15674983 15943604))))) (.spC (.spT (.lf 20799237 20799237) (.lf 25754997 25754997)) (.spT (.lf 20774056 20774056) (.lf 25729084 25729084)))) (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8991302 8991302) (.lf 9530156 9686576)) (.spT (.lf 8985498 8985498) (.lf 9525500 9681920))) (.lf 12084962 12084962)) (.spT (.spC (.spT (.lf 8979704 8979704) (.lf 9516179 9677883)) (.spT (.lf 8973922 8973922) (.lf 9511528 9668581))) (.lf 12073162 12073162))) (.spC (.spT (.lf 14562213 14562213) (.lf 15660715 15935448)) (.spT (.lf 14550242 14550242) (.lf 15653076 15920170)))) (.spT (.spC (.spT (.spC (.spT (.lf 8968151 8968151) (.lf 9507424 9663460)) (.spT (.lf 8962390 8962390) (.lf 9502777 9658814))) (.lf 12061411 12061411)) (.spT (.spC (.spT (.lf 8956642 8956642) (.lf 9498144 9654203)) (.spT (.lf 8950904 8950904) (.lf 9488859 9644919))) (.lf 12049710 12049710))) (.spC (.spT (.lf 14538325 14538325) (.lf 15640723 15912544)) (.spT (.lf 14526461 14526461) (.lf 15625448 15897270))))) (.spC (.spT (.lf 20749133 20749133) (.lf 25703463 25703463)) (.spT (.lf 20724466 20724466) (.lf 25678129 25678129))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217453879537955482262455713792, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217434536724841648195660414976, 0, true⟩) (by decide +kernel) c4_B0b_sub_107_p0 c4_B0b_sub_107_p1) c4_B0b_sub_107_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217473222351069316329251012608, 0, true⟩) (by decide +kernel) c4_B0b_sub_107_p3 c4_B0b_sub_107_p4) c4_B0b_sub_107_p5)) c4_B0b_sub_107_p6) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217531250790410818529636909056, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217511907977296984462841610240, 0, true⟩) (by decide +kernel) c4_B0b_sub_107_p7 c4_B0b_sub_107_p8) c4_B0b_sub_107_p9) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217550593603524652596432207872, 0, true⟩) (by decide +kernel) c4_B0b_sub_107_p10 c4_B0b_sub_107_p11) c4_B0b_sub_107_p12)) c4_B0b_sub_107_p13))

private theorem c4_B0b_sub_108_p0 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41602473 41602473) (.lf 52664906 52664906)) (.spT (.lf 41118154 41781268) (.lf 52495748 52495748))) (.spT (.spC (.lf 40917978 41581756) (.lf 40838060 41501838)) (.lf 52247351 52247351))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_108_p1 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.spC (.lf 40614273 41301475) (.spT (.lf 38164150 38164150) (.lf 40574610 41241982))) (.lf 51925791 51925791)) (.spT (.spC (.lf 40357346 41045117) (.spT (.lf 37909994 37909994) (.lf 40298228 40966294))) (.lf 51614804 51614804))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_108_p2 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.spC (.lf 40077100 40788063) (.spT (.lf 37663823 37663823) (.lf 40057531 40709788))) (.lf 51313935 51313935)) (.spT (.spC (.lf 39842959 40510140) (.spT (.lf 37425302 37425302) (.lf 39804050 40451777))) (.lf 51022758 51022758))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_108_p3 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 37308810 37308810) (.lf 39687546 40335902)) (.spT (.lf 37194113 37194113) (.lf 39571500 40219857))) (.lf 50740868 50740868)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_108_p4 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 37081174 37081174) (.lf 39455681 40104663)) (.spT (.lf 36969958 36969958) (.lf 39340313 39989296))) (.lf 50467884 50467884)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_108_p5 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 36860428 36860428) (.lf 39208026 39857574)) (.spT (.lf 36752552 36752552) (.lf 39112397 39761945))) (.lf 50203446 50203446)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_108_p6 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩ ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 36646296 36646296) (.lf 38997949 39648065)) (.spT (.lf 36541628 36541628) (.lf 38883809 39533925))) (.lf 49947211 49947211)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_108_p7 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 36438516 36438516) (.lf 38784079 39434729)) (.spT (.lf 36336931 36336931) (.lf 38670620 39321270))) (.lf 49698857 49698857)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_108_p8 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 36236843 36236843) (.lf 38562646 39213888)) (.spT (.lf 36138222 36138222) (.lf 38468545 39119786))) (.lf 49458077 49458077)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_108_p9 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 36041040 36041040) (.lf 38351776 39003544)) (.spT (.lf 35945271 35945271) (.lf 38258235 38910004))) (.lf 49224582 49224582)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_108_p10 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩ ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35850887 35850887) (.lf 38164877 38817151)) (.spT (.lf 35757862 35757862) (.lf 38071792 38724066))) (.lf 48998094 48998094)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_108_p11 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35666171 35666171) (.lf 37973918 38621563)) (.spT (.lf 35575789 35575789) (.lf 37881343 38528989))) (.lf 48778353 48778353)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_108_p12 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35486691 35486691) (.lf 37788950 38437120)) (.spT (.lf 35398855 35398855) (.lf 37696826 38344997))) (.lf 48565110 48565110)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_108 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 41602473 41602473) (.lf 52664906 52664906)) (.spT (.lf 41118154 41781268) (.lf 52495748 52495748))) (.spT (.spC (.lf 40917978 41581756) (.lf 40838060 41501838)) (.lf 52247351 52247351))) (.spC (.spT (.spC (.lf 40614273 41301475) (.spT (.lf 38164150 38164150) (.lf 40574610 41241982))) (.lf 51925791 51925791)) (.spT (.spC (.lf 40357346 41045117) (.spT (.lf 37909994 37909994) (.lf 40298228 40966294))) (.lf 51614804 51614804)))) (.spC (.spC (.spT (.spC (.lf 40077100 40788063) (.spT (.lf 37663823 37663823) (.lf 40057531 40709788))) (.lf 51313935 51313935)) (.spT (.spC (.lf 39842959 40510140) (.spT (.lf 37425302 37425302) (.lf 39804050 40451777))) (.lf 51022758 51022758))) (.spC (.spT (.spC (.spT (.lf 37308810 37308810) (.lf 39687546 40335902)) (.spT (.lf 37194113 37194113) (.lf 39571500 40219857))) (.lf 50740868 50740868)) (.spT (.spC (.spT (.lf 37081174 37081174) (.lf 39455681 40104663)) (.spT (.lf 36969958 36969958) (.lf 39340313 39989296))) (.lf 50467884 50467884))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 36860428 36860428) (.lf 39208026 39857574)) (.spT (.lf 36752552 36752552) (.lf 39112397 39761945))) (.lf 50203446 50203446)) (.spT (.spC (.spT (.lf 36646296 36646296) (.lf 38997949 39648065)) (.spT (.lf 36541628 36541628) (.lf 38883809 39533925))) (.lf 49947211 49947211))) (.spC (.spT (.spC (.spT (.lf 36438516 36438516) (.lf 38784079 39434729)) (.spT (.lf 36336931 36336931) (.lf 38670620 39321270))) (.lf 49698857 49698857)) (.spT (.spC (.spT (.lf 36236843 36236843) (.lf 38562646 39213888)) (.spT (.lf 36138222 36138222) (.lf 38468545 39119786))) (.lf 49458077 49458077)))) (.spC (.spC (.spT (.spC (.spT (.lf 36041040 36041040) (.lf 38351776 39003544)) (.spT (.lf 35945271 35945271) (.lf 38258235 38910004))) (.lf 49224582 49224582)) (.spT (.spC (.spT (.lf 35850887 35850887) (.lf 38164877 38817151)) (.spT (.lf 35757862 35757862) (.lf 38071792 38724066))) (.lf 48998094 48998094))) (.spC (.spT (.spC (.spT (.lf 35666171 35666171) (.lf 37973918 38621563)) (.spT (.lf 35575789 35575789) (.lf 37881343 38528989))) (.lf 48778353 48778353)) (.spT (.spC (.spT (.lf 35486691 35486691) (.lf 37788950 38437120)) (.spT (.lf 35398855 35398855) (.lf 37696826 38344997))) (.lf 48565110 48565110)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩) (by decide +kernel) c4_B0b_sub_108_p0 c4_B0b_sub_108_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩) (by decide +kernel) c4_B0b_sub_108_p2 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩) (by decide +kernel) c4_B0b_sub_108_p3 c4_B0b_sub_108_p4))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩) (by decide +kernel) c4_B0b_sub_108_p5 c4_B0b_sub_108_p6) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩) (by decide +kernel) c4_B0b_sub_108_p7 c4_B0b_sub_108_p8)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩) (by decide +kernel) c4_B0b_sub_108_p9 c4_B0b_sub_108_p10) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩) (by decide +kernel) c4_B0b_sub_108_p11 c4_B0b_sub_108_p12))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9660918 9825815) (.lf 12230548 12230548)) (.spT (.lf 9651483 9816401) (.lf 12218129 12218129))) (.spC (.spT (.lf 14710167 14710167) (.lf 15810760 16088163)) (.spT (.lf 14697527 14697527) (.lf 15795334 16072738)))) (.spT (.spC (.spT (.lf 9641975 9805773) (.lf 12205763 12205763)) (.spT (.lf 9627851 9791680) (.lf 12193449 12193449))) (.spC (.spT (.lf 14684944 14684944) (.lf 15785074 16063546)) (.spT (.lf 14672419 14672419) (.lf 15769666 16048139))))) (.spC (.spT (.lf 20902609 20902609) (.lf 25861624 25861624)) (.spT (.lf 20876363 20876363) (.lf 25834514 25834514)))) (.spT (.spC (.spT (.spC (.spT (.spC (.lf 9618499 9782732) (.lf 9618499 9782732)) (.lf 12181188 12181188)) (.spT (.spC (.lf 9609101 9773355) (.lf 9604409 9763971)) (.lf 12168980 12168980))) (.spC (.spT (.lf 14659951 14659951) (.lf 15759627 16038300)) (.spT (.lf 14647539 14647539) (.lf 15744237 16022910)))) (.spT (.spC (.spT (.lf 9600121 9737983) (.lf 12156824 12156824)) (.spT (.spC (.lf 9586072 9750391) (.lf 9581391 9741030)) (.lf 12144719 12144719))) (.spC (.spT (.lf 14635183 14635183) (.lf 15731192 16009815)) (.spT (.lf 14622884 14622884) (.lf 15723511 15994452))))) (.spC (.spT (.lf 20850388 20850388) (.lf 25807708 25807708)) (.spT (.lf 20824680 20824680) (.lf 25781204 25781204))))) = true) ∧
    (evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9038148 9038148) (.lf 9576719 9735581)) (.spT (.lf 9032253 9032253) (.lf 9572043 9730905))) (.lf 12132666 12132666)) (.spT (.spC (.lf 9567376 9704593) (.spT (.lf 9020496 9020496) (.lf 9558033 9718607))) (.lf 12120664 12120664))) (.spC (.spT (.lf 14610640 14610640) (.lf 15705783 15980976)) (.spT (.lf 14598451 14598451) (.lf 15698114 15973307)))) (.spT (.spC (.spT (.spC (.spT (.lf 9014634 9014634) (.lf 9553279 9711026)) (.spT (.lf 9008784 9008784) (.lf 9548614 9706361))) (.lf 12108713 12108713)) (.spT (.spC (.spT (.lf 9002946 9002946) (.lf 9543952 9698731)) (.spT (.lf 8997118 8997118) (.lf 9539289 9694068))) (.lf 12096812 12096812))) (.spC (.spT (.lf 14586317 14586317) (.lf 15682641 15958919)) (.spT (.lf 14574238 14574238) (.lf 15674983 15943604))))) (.spC (.spT (.lf 20799237 20799237) (.lf 25754997 25754997)) (.spT (.lf 20774056 20774056) (.lf 25729084 25729084)))) (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8991302 8991302) (.lf 9530156 9686576)) (.spT (.lf 8985498 8985498) (.lf 9525500 9681920))) (.lf 12084962 12084962)) (.spT (.spC (.spT (.lf 8979704 8979704) (.lf 9516179 9677883)) (.spT (.lf 8973922 8973922) (.lf 9511528 9668581))) (.lf 12073162 12073162))) (.spC (.spT (.lf 14562213 14562213) (.lf 15660715 15935448)) (.spT (.lf 14550242 14550242) (.lf 15653076 15920170)))) (.spT (.spC (.spT (.spC (.spT (.lf 8968151 8968151) (.lf 9507424 9663460)) (.spT (.lf 8962390 8962390) (.lf 9502777 9658814))) (.lf 12061411 12061411)) (.spT (.spC (.spT (.lf 8956642 8956642) (.lf 9498144 9654203)) (.spT (.lf 8950904 8950904) (.lf 9488859 9644919))) (.lf 12049710 12049710))) (.spC (.spT (.lf 14538325 14538325) (.lf 15640723 15912544)) (.spT (.lf 14526461 14526461) (.lf 15625448 15897270))))) (.spC (.spT (.lf 20749133 20749133) (.lf 25703463 25703463)) (.spT (.lf 20724466 20724466) (.lf 25678129 25678129))))) = true) ∧
    (evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 41602473 41602473) (.lf 52664906 52664906)) (.spT (.lf 41118154 41781268) (.lf 52495748 52495748))) (.spT (.spC (.lf 40917978 41581756) (.lf 40838060 41501838)) (.lf 52247351 52247351))) (.spC (.spT (.spC (.lf 40614273 41301475) (.spT (.lf 38164150 38164150) (.lf 40574610 41241982))) (.lf 51925791 51925791)) (.spT (.spC (.lf 40357346 41045117) (.spT (.lf 37909994 37909994) (.lf 40298228 40966294))) (.lf 51614804 51614804)))) (.spC (.spC (.spT (.spC (.lf 40077100 40788063) (.spT (.lf 37663823 37663823) (.lf 40057531 40709788))) (.lf 51313935 51313935)) (.spT (.spC (.lf 39842959 40510140) (.spT (.lf 37425302 37425302) (.lf 39804050 40451777))) (.lf 51022758 51022758))) (.spC (.spT (.spC (.spT (.lf 37308810 37308810) (.lf 39687546 40335902)) (.spT (.lf 37194113 37194113) (.lf 39571500 40219857))) (.lf 50740868 50740868)) (.spT (.spC (.spT (.lf 37081174 37081174) (.lf 39455681 40104663)) (.spT (.lf 36969958 36969958) (.lf 39340313 39989296))) (.lf 50467884 50467884))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 36860428 36860428) (.lf 39208026 39857574)) (.spT (.lf 36752552 36752552) (.lf 39112397 39761945))) (.lf 50203446 50203446)) (.spT (.spC (.spT (.lf 36646296 36646296) (.lf 38997949 39648065)) (.spT (.lf 36541628 36541628) (.lf 38883809 39533925))) (.lf 49947211 49947211))) (.spC (.spT (.spC (.spT (.lf 36438516 36438516) (.lf 38784079 39434729)) (.spT (.lf 36336931 36336931) (.lf 38670620 39321270))) (.lf 49698857 49698857)) (.spT (.spC (.spT (.lf 36236843 36236843) (.lf 38562646 39213888)) (.spT (.lf 36138222 36138222) (.lf 38468545 39119786))) (.lf 49458077 49458077)))) (.spC (.spC (.spT (.spC (.spT (.lf 36041040 36041040) (.lf 38351776 39003544)) (.spT (.lf 35945271 35945271) (.lf 38258235 38910004))) (.lf 49224582 49224582)) (.spT (.spC (.spT (.lf 35850887 35850887) (.lf 38164877 38817151)) (.spT (.lf 35757862 35757862) (.lf 38071792 38724066))) (.lf 48998094 48998094))) (.spC (.spT (.spC (.spT (.lf 35666171 35666171) (.lf 37973918 38621563)) (.spT (.lf 35575789 35575789) (.lf 37881343 38528989))) (.lf 48778353 48778353)) (.spT (.spC (.spT (.lf 35486691 35486691) (.lf 37788950 38437120)) (.spT (.lf 35398855 35398855) (.lf 37696826 38344997))) (.lf 48565110 48565110)))))) = true) :=
  ⟨c4_B0b_sub_106, c4_B0b_sub_107, c4_B0b_sub_108⟩

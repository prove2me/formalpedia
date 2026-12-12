-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0d_P05_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:36:37.964353+00:00
-- url     : https://prove2.me/submissions/1348c032-3ac0-461b-a564-892800bb92fa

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

private theorem c4_B0d_sub_94_p0 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216680167013402119590643761152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10276858 10276858) (.lf 12792359 12792359)) (.spT (.lf 10262781 10262781) (.lf 12777907 12777907))) (.spC (.spT (.lf 15307860 15307860) (.lf 16212190 16894715)) (.spT (.lf 15293032 15293032) (.lf 16196357 16870967)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_94_p1 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216680167013402119590643761152, 0, true⟩ ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10248765 10248765) (.lf 12763520 12763520)) (.spT (.lf 10234807 10234807) (.lf 12749197 12749197))) (.spC (.spT (.lf 15278275 15278275) (.lf 16180463 16856055)) (.spT (.lf 15263587 15263587) (.lf 16164662 16840254)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_94_p2 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21588719 21588719) (.lf 23582109 24600307)) (.spT (.lf 21557352 21557352) (.lf 23536005 24554203))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_94_p3 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423216757538265857455857824956416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10220909 10220909) (.lf 12734939 12734939)) (.spT (.lf 10207070 10207070) (.lf 12720745 12720745))) (.spC (.spT (.lf 15248969 15248969) (.lf 16157954 16831456)) (.spT (.lf 15234420 15234420) (.lf 16142190 16815692)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_94_p4 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216757538265857455857824956416, 0, true⟩ ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10193289 10193289) (.lf 12706614 12706614)) (.spT (.lf 10179566 10179566) (.lf 12692547 12692547))) (.spC (.spT (.lf 15219940 15219940) (.lf 16124061 16797354)) (.spT (.lf 15205527 15205527) (.lf 16108314 16781608)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_94_p5 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21526316 21526316) (.lf 23513155 24521569)) (.spT (.lf 21495606 21495606) (.lf 23490171 24487092))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_94_p6 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423216834909518312792125006151680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10165901 10165901) (.lf 12678542 12678542)) (.spT (.lf 10152293 10152293) (.lf 12664600 12664600))) (.spC (.spT (.lf 15191183 15191183) (.lf 16093864 16763502)) (.spT (.lf 15176906 15176906) (.lf 16086010 16755647)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_94_p7 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216834909518312792125006151680, 0, true⟩ ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10138743 10138743) (.lf 12650719 12650719)) (.spT (.lf 10125249 10125249) (.lf 12636901 12636901))) (.spC (.spT (.lf 15162696 15162696) (.lf 16070178 16739596)) (.spT (.lf 15148553 15148553) (.lf 16054499 16723918)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_94_p8 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21465219 21465219) (.lf 23455828 24449537)) (.spT (.lf 21435151 21435151) (.lf 23421486 24415195))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_94_p9 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423216912280770768128392187346944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10111811 10111811) (.lf 12623143 12623143)) (.spT (.lf 10098429 10098429) (.lf 12609447 12609447))) (.spC (.spT (.lf 15134476 15134476) (.lf 16043118 16707322)) (.spT (.lf 15120465 15120465) (.lf 16027451 16691655)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_94_p10 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216912280770768128392187346944, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10085104 10085104) (.lf 12595811 12595811)) (.spT (.lf 10071833 10071833) (.lf 12582235 12582235))) (.spC (.spT (.lf 15106519 15106519) (.lf 16019602 16676969)) (.spT (.lf 15092638 15092638) (.lf 16003966 16661333)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_94_p11 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21405398 21405398) (.lf 23398636 24388949)) (.spT (.lf 21375956 21375956) (.lf 23375785 24354673))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_94 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10276858 10276858) (.lf 12792359 12792359)) (.spT (.lf 10262781 10262781) (.lf 12777907 12777907))) (.spC (.spT (.lf 15307860 15307860) (.lf 16212190 16894715)) (.spT (.lf 15293032 15293032) (.lf 16196357 16870967)))) (.spT (.spC (.spT (.lf 10248765 10248765) (.lf 12763520 12763520)) (.spT (.lf 10234807 10234807) (.lf 12749197 12749197))) (.spC (.spT (.lf 15278275 15278275) (.lf 16180463 16856055)) (.spT (.lf 15263587 15263587) (.lf 16164662 16840254))))) (.spC (.spT (.lf 21588719 21588719) (.lf 23582109 24600307)) (.spT (.lf 21557352 21557352) (.lf 23536005 24554203)))) (.spT (.spC (.spT (.spC (.spT (.lf 10220909 10220909) (.lf 12734939 12734939)) (.spT (.lf 10207070 10207070) (.lf 12720745 12720745))) (.spC (.spT (.lf 15248969 15248969) (.lf 16157954 16831456)) (.spT (.lf 15234420 15234420) (.lf 16142190 16815692)))) (.spT (.spC (.spT (.lf 10193289 10193289) (.lf 12706614 12706614)) (.spT (.lf 10179566 10179566) (.lf 12692547 12692547))) (.spC (.spT (.lf 15219940 15219940) (.lf 16124061 16797354)) (.spT (.lf 15205527 15205527) (.lf 16108314 16781608))))) (.spC (.spT (.lf 21526316 21526316) (.lf 23513155 24521569)) (.spT (.lf 21495606 21495606) (.lf 23490171 24487092))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10165901 10165901) (.lf 12678542 12678542)) (.spT (.lf 10152293 10152293) (.lf 12664600 12664600))) (.spC (.spT (.lf 15191183 15191183) (.lf 16093864 16763502)) (.spT (.lf 15176906 15176906) (.lf 16086010 16755647)))) (.spT (.spC (.spT (.lf 10138743 10138743) (.lf 12650719 12650719)) (.spT (.lf 10125249 10125249) (.lf 12636901 12636901))) (.spC (.spT (.lf 15162696 15162696) (.lf 16070178 16739596)) (.spT (.lf 15148553 15148553) (.lf 16054499 16723918))))) (.spC (.spT (.lf 21465219 21465219) (.lf 23455828 24449537)) (.spT (.lf 21435151 21435151) (.lf 23421486 24415195)))) (.spT (.spC (.spT (.spC (.spT (.lf 10111811 10111811) (.lf 12623143 12623143)) (.spT (.lf 10098429 10098429) (.lf 12609447 12609447))) (.spC (.spT (.lf 15134476 15134476) (.lf 16043118 16707322)) (.spT (.lf 15120465 15120465) (.lf 16027451 16691655)))) (.spT (.spC (.spT (.lf 10085104 10085104) (.lf 12595811 12595811)) (.spT (.lf 10071833 10071833) (.lf 12582235 12582235))) (.spC (.spT (.lf 15106519 15106519) (.lf 16019602 16676969)) (.spT (.lf 15092638 15092638) (.lf 16003966 16661333))))) (.spC (.spT (.lf 21405398 21405398) (.lf 23398636 24388949)) (.spT (.lf 21375956 21375956) (.lf 23375785 24354673)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216680167013402119590643761152, 0, true⟩) (by decide +kernel) c4_B0d_sub_94_p0 c4_B0d_sub_94_p1) c4_B0d_sub_94_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216757538265857455857824956416, 0, true⟩) (by decide +kernel) c4_B0d_sub_94_p3 c4_B0d_sub_94_p4) c4_B0d_sub_94_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216834909518312792125006151680, 0, true⟩) (by decide +kernel) c4_B0d_sub_94_p6 c4_B0d_sub_94_p7) c4_B0d_sub_94_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216912280770768128392187346944, 0, true⟩) (by decide +kernel) c4_B0d_sub_94_p9 c4_B0d_sub_94_p10) c4_B0d_sub_94_p11)))

private theorem c4_B0d_sub_95_p0 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423216989652023223464659368542208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10058617 10058617) (.lf 12568720 12568720)) (.spT (.lf 10045457 10045457) (.lf 12555263 12555263))) (.spC (.spT (.lf 15078822 15078822) (.lf 15989520 16644075)) (.spT (.lf 15065070 15065070) (.lf 15973905 16636268)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_95_p1 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216989652023223464659368542208, 0, true⟩ ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10032350 10032350) (.lf 12541866 12541866)) (.spT (.lf 10019298 10019298) (.lf 12528527 12528527))) (.spC (.spT (.lf 15051381 15051381) (.lf 15966098 16620447)) (.spT (.lf 15037757 15037757) (.lf 15950513 16604862)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_95_p2 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21346822 21346822) (.lf 26366729 26366729)) (.spT (.lf 21317991 21317991) (.lf 26336736 26336736))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_95_p3 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423217067023275678800926549737472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10006299 10006299) (.lf 12515247 12515247)) (.spT (.lf 9993354 9993354) (.lf 12502025 12502025))) (.spC (.spT (.lf 15024195 15024195) (.lf 15938407 16587902)) (.spT (.lf 15010696 15010696) (.lf 15930621 16580116)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_95_p4 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423217067023275678800926549737472, 0, true⟩ ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9980461 9980461) (.lf 12488861 12488861)) (.spT (.lf 9967622 9967622) (.lf 12475754 12475754))) (.spC (.spT (.lf 14997260 14997260) (.lf 15915170 16564460)) (.spT (.lf 14983886 14983886) (.lf 15899628 16548918)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_95_p5 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21289461 21289461) (.lf 26307080 26307080)) (.spT (.lf 21261228 21261228) (.lf 26277758 26277758))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_95_p6 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423217144394528134137193730932736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9954835 9954835) (.lf 12462704 12462704)) (.spT (.lf 9942100 9942100) (.lf 12449710 12449710))) (.spC (.spT (.lf 14970573 14970573) (.lf 15881081 16531143)) (.spT (.lf 14957321 14957321) (.lf 15873334 16523396)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_95_p7 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423217144394528134137193730932736, 0, true⟩ ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9929417 9929417) (.lf 12436774 12436774)) (.spT (.lf 9916785 9916785) (.lf 12423893 12423893))) (.spC (.spT (.lf 14944131 14944131) (.lf 15860878 16504202)) (.spT (.lf 14931000 14931000) (.lf 15845389 16488713)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_95_p8 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21233288 21233288) (.lf 26248766 26248766)) (.spT (.lf 21205637 21205637) (.lf 26220101 26220101))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_95_p9 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423217221765780589473460912128000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9904205 9904205) (.lf 12411068 12411068)) (.spT (.lf 9891675 9891675) (.lf 12398298 12398298))) (.spC (.spT (.lf 14917931 14917931) (.lf 15837656 16477674)) (.spT (.lf 14904921 14904921) (.lf 15822197 16462215)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_95_p10 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423217221765780589473460912128000, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9879197 9879197) (.lf 12385583 12385583)) (.spT (.lf 9866768 9866768) (.lf 12372924 12372924))) (.spC (.spT (.lf 14891970 14891970) (.lf 15806783 16447809)) (.spT (.lf 14879079 14879079) (.lf 15799069 16440095)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_95_p11 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21178273 21178273) (.lf 26191758 26191758)) (.spT (.lf 21151193 21151193) (.lf 26163733 26163733))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_95 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10058617 10058617) (.lf 12568720 12568720)) (.spT (.lf 10045457 10045457) (.lf 12555263 12555263))) (.spC (.spT (.lf 15078822 15078822) (.lf 15989520 16644075)) (.spT (.lf 15065070 15065070) (.lf 15973905 16636268)))) (.spT (.spC (.spT (.lf 10032350 10032350) (.lf 12541866 12541866)) (.spT (.lf 10019298 10019298) (.lf 12528527 12528527))) (.spC (.spT (.lf 15051381 15051381) (.lf 15966098 16620447)) (.spT (.lf 15037757 15037757) (.lf 15950513 16604862))))) (.spC (.spT (.lf 21346822 21346822) (.lf 26366729 26366729)) (.spT (.lf 21317991 21317991) (.lf 26336736 26336736)))) (.spT (.spC (.spT (.spC (.spT (.lf 10006299 10006299) (.lf 12515247 12515247)) (.spT (.lf 9993354 9993354) (.lf 12502025 12502025))) (.spC (.spT (.lf 15024195 15024195) (.lf 15938407 16587902)) (.spT (.lf 15010696 15010696) (.lf 15930621 16580116)))) (.spT (.spC (.spT (.lf 9980461 9980461) (.lf 12488861 12488861)) (.spT (.lf 9967622 9967622) (.lf 12475754 12475754))) (.spC (.spT (.lf 14997260 14997260) (.lf 15915170 16564460)) (.spT (.lf 14983886 14983886) (.lf 15899628 16548918))))) (.spC (.spT (.lf 21289461 21289461) (.lf 26307080 26307080)) (.spT (.lf 21261228 21261228) (.lf 26277758 26277758))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9954835 9954835) (.lf 12462704 12462704)) (.spT (.lf 9942100 9942100) (.lf 12449710 12449710))) (.spC (.spT (.lf 14970573 14970573) (.lf 15881081 16531143)) (.spT (.lf 14957321 14957321) (.lf 15873334 16523396)))) (.spT (.spC (.spT (.lf 9929417 9929417) (.lf 12436774 12436774)) (.spT (.lf 9916785 9916785) (.lf 12423893 12423893))) (.spC (.spT (.lf 14944131 14944131) (.lf 15860878 16504202)) (.spT (.lf 14931000 14931000) (.lf 15845389 16488713))))) (.spC (.spT (.lf 21233288 21233288) (.lf 26248766 26248766)) (.spT (.lf 21205637 21205637) (.lf 26220101 26220101)))) (.spT (.spC (.spT (.spC (.spT (.lf 9904205 9904205) (.lf 12411068 12411068)) (.spT (.lf 9891675 9891675) (.lf 12398298 12398298))) (.spC (.spT (.lf 14917931 14917931) (.lf 15837656 16477674)) (.spT (.lf 14904921 14904921) (.lf 15822197 16462215)))) (.spT (.spC (.spT (.lf 9879197 9879197) (.lf 12385583 12385583)) (.spT (.lf 9866768 9866768) (.lf 12372924 12372924))) (.spC (.spT (.lf 14891970 14891970) (.lf 15806783 16447809)) (.spT (.lf 14879079 14879079) (.lf 15799069 16440095))))) (.spC (.spT (.lf 21178273 21178273) (.lf 26191758 26191758)) (.spT (.lf 21151193 21151193) (.lf 26163733 26163733)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216989652023223464659368542208, 0, true⟩) (by decide +kernel) c4_B0d_sub_95_p0 c4_B0d_sub_95_p1) c4_B0d_sub_95_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217067023275678800926549737472, 0, true⟩) (by decide +kernel) c4_B0d_sub_95_p3 c4_B0d_sub_95_p4) c4_B0d_sub_95_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217144394528134137193730932736, 0, true⟩) (by decide +kernel) c4_B0d_sub_95_p6 c4_B0d_sub_95_p7) c4_B0d_sub_95_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217221765780589473460912128000, 0, true⟩) (by decide +kernel) c4_B0d_sub_95_p9 c4_B0d_sub_95_p10) c4_B0d_sub_95_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10276858 10276858) (.lf 12792359 12792359)) (.spT (.lf 10262781 10262781) (.lf 12777907 12777907))) (.spC (.spT (.lf 15307860 15307860) (.lf 16212190 16894715)) (.spT (.lf 15293032 15293032) (.lf 16196357 16870967)))) (.spT (.spC (.spT (.lf 10248765 10248765) (.lf 12763520 12763520)) (.spT (.lf 10234807 10234807) (.lf 12749197 12749197))) (.spC (.spT (.lf 15278275 15278275) (.lf 16180463 16856055)) (.spT (.lf 15263587 15263587) (.lf 16164662 16840254))))) (.spC (.spT (.lf 21588719 21588719) (.lf 23582109 24600307)) (.spT (.lf 21557352 21557352) (.lf 23536005 24554203)))) (.spT (.spC (.spT (.spC (.spT (.lf 10220909 10220909) (.lf 12734939 12734939)) (.spT (.lf 10207070 10207070) (.lf 12720745 12720745))) (.spC (.spT (.lf 15248969 15248969) (.lf 16157954 16831456)) (.spT (.lf 15234420 15234420) (.lf 16142190 16815692)))) (.spT (.spC (.spT (.lf 10193289 10193289) (.lf 12706614 12706614)) (.spT (.lf 10179566 10179566) (.lf 12692547 12692547))) (.spC (.spT (.lf 15219940 15219940) (.lf 16124061 16797354)) (.spT (.lf 15205527 15205527) (.lf 16108314 16781608))))) (.spC (.spT (.lf 21526316 21526316) (.lf 23513155 24521569)) (.spT (.lf 21495606 21495606) (.lf 23490171 24487092))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10165901 10165901) (.lf 12678542 12678542)) (.spT (.lf 10152293 10152293) (.lf 12664600 12664600))) (.spC (.spT (.lf 15191183 15191183) (.lf 16093864 16763502)) (.spT (.lf 15176906 15176906) (.lf 16086010 16755647)))) (.spT (.spC (.spT (.lf 10138743 10138743) (.lf 12650719 12650719)) (.spT (.lf 10125249 10125249) (.lf 12636901 12636901))) (.spC (.spT (.lf 15162696 15162696) (.lf 16070178 16739596)) (.spT (.lf 15148553 15148553) (.lf 16054499 16723918))))) (.spC (.spT (.lf 21465219 21465219) (.lf 23455828 24449537)) (.spT (.lf 21435151 21435151) (.lf 23421486 24415195)))) (.spT (.spC (.spT (.spC (.spT (.lf 10111811 10111811) (.lf 12623143 12623143)) (.spT (.lf 10098429 10098429) (.lf 12609447 12609447))) (.spC (.spT (.lf 15134476 15134476) (.lf 16043118 16707322)) (.spT (.lf 15120465 15120465) (.lf 16027451 16691655)))) (.spT (.spC (.spT (.lf 10085104 10085104) (.lf 12595811 12595811)) (.spT (.lf 10071833 10071833) (.lf 12582235 12582235))) (.spC (.spT (.lf 15106519 15106519) (.lf 16019602 16676969)) (.spT (.lf 15092638 15092638) (.lf 16003966 16661333))))) (.spC (.spT (.lf 21405398 21405398) (.lf 23398636 24388949)) (.spT (.lf 21375956 21375956) (.lf 23375785 24354673)))))) = true) ∧
    (evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10058617 10058617) (.lf 12568720 12568720)) (.spT (.lf 10045457 10045457) (.lf 12555263 12555263))) (.spC (.spT (.lf 15078822 15078822) (.lf 15989520 16644075)) (.spT (.lf 15065070 15065070) (.lf 15973905 16636268)))) (.spT (.spC (.spT (.lf 10032350 10032350) (.lf 12541866 12541866)) (.spT (.lf 10019298 10019298) (.lf 12528527 12528527))) (.spC (.spT (.lf 15051381 15051381) (.lf 15966098 16620447)) (.spT (.lf 15037757 15037757) (.lf 15950513 16604862))))) (.spC (.spT (.lf 21346822 21346822) (.lf 26366729 26366729)) (.spT (.lf 21317991 21317991) (.lf 26336736 26336736)))) (.spT (.spC (.spT (.spC (.spT (.lf 10006299 10006299) (.lf 12515247 12515247)) (.spT (.lf 9993354 9993354) (.lf 12502025 12502025))) (.spC (.spT (.lf 15024195 15024195) (.lf 15938407 16587902)) (.spT (.lf 15010696 15010696) (.lf 15930621 16580116)))) (.spT (.spC (.spT (.lf 9980461 9980461) (.lf 12488861 12488861)) (.spT (.lf 9967622 9967622) (.lf 12475754 12475754))) (.spC (.spT (.lf 14997260 14997260) (.lf 15915170 16564460)) (.spT (.lf 14983886 14983886) (.lf 15899628 16548918))))) (.spC (.spT (.lf 21289461 21289461) (.lf 26307080 26307080)) (.spT (.lf 21261228 21261228) (.lf 26277758 26277758))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9954835 9954835) (.lf 12462704 12462704)) (.spT (.lf 9942100 9942100) (.lf 12449710 12449710))) (.spC (.spT (.lf 14970573 14970573) (.lf 15881081 16531143)) (.spT (.lf 14957321 14957321) (.lf 15873334 16523396)))) (.spT (.spC (.spT (.lf 9929417 9929417) (.lf 12436774 12436774)) (.spT (.lf 9916785 9916785) (.lf 12423893 12423893))) (.spC (.spT (.lf 14944131 14944131) (.lf 15860878 16504202)) (.spT (.lf 14931000 14931000) (.lf 15845389 16488713))))) (.spC (.spT (.lf 21233288 21233288) (.lf 26248766 26248766)) (.spT (.lf 21205637 21205637) (.lf 26220101 26220101)))) (.spT (.spC (.spT (.spC (.spT (.lf 9904205 9904205) (.lf 12411068 12411068)) (.spT (.lf 9891675 9891675) (.lf 12398298 12398298))) (.spC (.spT (.lf 14917931 14917931) (.lf 15837656 16477674)) (.spT (.lf 14904921 14904921) (.lf 15822197 16462215)))) (.spT (.spC (.spT (.lf 9879197 9879197) (.lf 12385583 12385583)) (.spT (.lf 9866768 9866768) (.lf 12372924 12372924))) (.spC (.spT (.lf 14891970 14891970) (.lf 15806783 16447809)) (.spT (.lf 14879079 14879079) (.lf 15799069 16440095))))) (.spC (.spT (.lf 21178273 21178273) (.lf 26191758 26191758)) (.spT (.lf 21151193 21151193) (.lf 26163733 26163733)))))) = true) :=
  ⟨c4_B0d_sub_94, c4_B0d_sub_95⟩

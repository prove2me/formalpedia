-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P06_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:45:06.878196+00:00
-- url     : https://prove2.me/submissions/bb6b5fc5-ce39-4de6-a857-5adcd036510d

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

private theorem c4_B0a_sub_102_p0 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423214513771944652704109570293760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12163632 12163632) (.lf 14725434 14725434)) (.spT (.lf 12139820 12139820) (.lf 14700381 14700381))) (.spC (.spT (.lf 17287235 17287235) (.lf 18507173 18620939)) (.spT (.lf 17260942 17260942) (.lf 18480076 18593842)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_102_p1 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214513771944652704109570293760, 0, true⟩ ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12116139 12116139) (.lf 14675470 14675470)) (.spT (.lf 12092587 12092587) (.lf 14650701 14650701))) (.spC (.spT (.lf 17234802 17234802) (.lf 18462011 18575725)) (.spT (.lf 17208814 17208814) (.lf 18434994 18548707)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_102_p2 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23677018 23677018) (.lf 28799378 28799378)) (.spT (.lf 23618591 23618591) (.lf 28736033 28736033))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_102_p3 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩ ⟨6277101735386680763835789423214591143197108040376751489024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12069164 12069164) (.lf 14626071 14626071)) (.spT (.lf 12045868 12045868) (.lf 14601580 14601580))) (.spC (.spT (.lf 17182978 17182978) (.lf 18405420 18520498)) (.spT (.lf 17157291 17157291) (.lf 18378485 18493564)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_102_p4 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214591143197108040376751489024, 0, true⟩ ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12022699 12022699) (.lf 14577226 14577226)) (.spT (.lf 11999656 11999656) (.lf 14553009 14553009))) (.spC (.spT (.lf 17131753 17131753) (.lf 18360590 18466629)) (.spT (.lf 17106363 17106363) (.lf 18324799 18439786)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_102_p5 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩ ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23560885 23560885) (.lf 28673500 28673500)) (.spT (.lf 23503887 23503887) (.lf 28611765 28611765))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_102_p6 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423214668514449563376643932684288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11976736 11976736) (.lf 14528928 14528928)) (.spT (.lf 11953941 11953941) (.lf 14504980 14504980))) (.spC (.spT (.lf 17081119 17081119) (.lf 18304068 18412593)) (.spT (.lf 17056020 17056020) (.lf 18277308 18385832)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_102_p7 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214668514449563376643932684288, 0, true⟩ ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11931267 11931267) (.lf 14481166 14481166)) (.spT (.lf 11908716 11908716) (.lf 14457484 14457484))) (.spC (.spT (.lf 17031065 17031065) (.lf 18250652 18366783)) (.spT (.lf 17006253 17006253) (.lf 18223969 18331206)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_102_p8 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23447587 23447587) (.lf 28550815 28550815)) (.spT (.lf 23391973 23391973) (.lf 28490638 28490638))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_102_p9 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩ ⟨6277101735386680763835789423214745885702018712911113879552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11886284 11886284) (.lf 14433934 14433934)) (.spT (.lf 11863973 11863973) (.lf 14410513 14410513))) (.spC (.spT (.lf 16981583 16981583) (.lf 18201147 18308533)) (.spT (.lf 16957053 16957053) (.lf 18174512 18281897)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_102_p10 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214745885702018712911113879552, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11841780 11841780) (.lf 14387221 14387221)) (.spT (.lf 11819704 11819704) (.lf 14364058 14364058))) (.spC (.spT (.lf 16932663 16932663) (.lf 18147979 18260487)) (.spT (.lf 16908411 16908411) (.lf 18121421 18233929)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_102_p11 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23337035 23337035) (.lf 28431222 28431222)) (.spT (.lf 23282761 23282761) (.lf 28372553 28372553))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_102 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12163632 12163632) (.lf 14725434 14725434)) (.spT (.lf 12139820 12139820) (.lf 14700381 14700381))) (.spC (.spT (.lf 17287235 17287235) (.lf 18507173 18620939)) (.spT (.lf 17260942 17260942) (.lf 18480076 18593842)))) (.spT (.spC (.spT (.lf 12116139 12116139) (.lf 14675470 14675470)) (.spT (.lf 12092587 12092587) (.lf 14650701 14650701))) (.spC (.spT (.lf 17234802 17234802) (.lf 18462011 18575725)) (.spT (.lf 17208814 17208814) (.lf 18434994 18548707))))) (.spC (.spT (.lf 23677018 23677018) (.lf 28799378 28799378)) (.spT (.lf 23618591 23618591) (.lf 28736033 28736033)))) (.spT (.spC (.spT (.spC (.spT (.lf 12069164 12069164) (.lf 14626071 14626071)) (.spT (.lf 12045868 12045868) (.lf 14601580 14601580))) (.spC (.spT (.lf 17182978 17182978) (.lf 18405420 18520498)) (.spT (.lf 17157291 17157291) (.lf 18378485 18493564)))) (.spT (.spC (.spT (.lf 12022699 12022699) (.lf 14577226 14577226)) (.spT (.lf 11999656 11999656) (.lf 14553009 14553009))) (.spC (.spT (.lf 17131753 17131753) (.lf 18360590 18466629)) (.spT (.lf 17106363 17106363) (.lf 18324799 18439786))))) (.spC (.spT (.lf 23560885 23560885) (.lf 28673500 28673500)) (.spT (.lf 23503887 23503887) (.lf 28611765 28611765))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11976736 11976736) (.lf 14528928 14528928)) (.spT (.lf 11953941 11953941) (.lf 14504980 14504980))) (.spC (.spT (.lf 17081119 17081119) (.lf 18304068 18412593)) (.spT (.lf 17056020 17056020) (.lf 18277308 18385832)))) (.spT (.spC (.spT (.lf 11931267 11931267) (.lf 14481166 14481166)) (.spT (.lf 11908716 11908716) (.lf 14457484 14457484))) (.spC (.spT (.lf 17031065 17031065) (.lf 18250652 18366783)) (.spT (.lf 17006253 17006253) (.lf 18223969 18331206))))) (.spC (.spT (.lf 23447587 23447587) (.lf 28550815 28550815)) (.spT (.lf 23391973 23391973) (.lf 28490638 28490638)))) (.spT (.spC (.spT (.spC (.spT (.lf 11886284 11886284) (.lf 14433934 14433934)) (.spT (.lf 11863973 11863973) (.lf 14410513 14410513))) (.spC (.spT (.lf 16981583 16981583) (.lf 18201147 18308533)) (.spT (.lf 16957053 16957053) (.lf 18174512 18281897)))) (.spT (.spC (.spT (.lf 11841780 11841780) (.lf 14387221 14387221)) (.spT (.lf 11819704 11819704) (.lf 14364058 14364058))) (.spC (.spT (.lf 16932663 16932663) (.lf 18147979 18260487)) (.spT (.lf 16908411 16908411) (.lf 18121421 18233929))))) (.spC (.spT (.lf 23337035 23337035) (.lf 28431222 28431222)) (.spT (.lf 23282761 23282761) (.lf 28372553 28372553)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214513771944652704109570293760, 0, true⟩) (by decide +kernel) c4_B0a_sub_102_p0 c4_B0a_sub_102_p1) c4_B0a_sub_102_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214591143197108040376751489024, 0, true⟩) (by decide +kernel) c4_B0a_sub_102_p3 c4_B0a_sub_102_p4) c4_B0a_sub_102_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214668514449563376643932684288, 0, true⟩) (by decide +kernel) c4_B0a_sub_102_p6 c4_B0a_sub_102_p7) c4_B0a_sub_102_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214745885702018712911113879552, 0, true⟩) (by decide +kernel) c4_B0a_sub_102_p9 c4_B0a_sub_102_p10) c4_B0a_sub_102_p11)))

private theorem c4_B0a_sub_103_p0 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423214823256954474049178295074816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11797746 11797746) (.lf 14341021 14341021)) (.spT (.lf 11775903 11775903) (.lf 14318111 14318111))) (.spC (.spT (.lf 16884297 16884297) (.lf 18099120 18205560)) (.spT (.lf 16860318 16860318) (.lf 18081436 18187877)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_103_p1 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214823256954474049178295074816, 0, true⟩ ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11754175 11754175) (.lf 14295325 14295325)) (.spT (.lf 11732562 11732562) (.lf 14272664 14272664))) (.spC (.spT (.lf 16836475 16836475) (.lf 18055015 18161403)) (.spT (.lf 16812766 16812766) (.lf 18028567 18134955)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_103_p2 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23229141 23229141) (.lf 28314622 28314622)) (.spT (.lf 23176165 23176165) (.lf 28257415 28257415))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_103_p3 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩ ⟨6277101735386680763835789423214900628206929385445476270080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11711061 11711061) (.lf 14250125 14250125)) (.spT (.lf 11689673 11689673) (.lf 14227709 14227709))) (.spC (.spT (.lf 16789190 16789190) (.lf 18002153 18108686)) (.spT (.lf 16765745 16765745) (.lf 17984573 18091106)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_103_p4 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214900628206929385445476270080, 0, true⟩ ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11668396 11668396) (.lf 14205414 14205414)) (.spT (.lf 11647230 11647230) (.lf 14183240 14183240))) (.spC (.spT (.lf 16742432 16742432) (.lf 17958228 18064710)) (.spT (.lf 16719249 16719249) (.lf 17931935 18038417)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_103_p5 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩ ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23123824 23123824) (.lf 28200922 28200922)) (.spT (.lf 23072106 23072106) (.lf 28145131 28145131))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_103_p6 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423214977999459384721712657465344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11626174 11626174) (.lf 14161184 14161184)) (.spT (.lf 11605226 11605226) (.lf 14139247 14139247))) (.spC (.spT (.lf 16696195 16696195) (.lf 17911721 18018343)) (.spT (.lf 16673269 16673269) (.lf 17885508 17992131)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_103_p7 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214977999459384721712657465344, 0, true⟩ ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11584386 11584386) (.lf 14117428 14117428)) (.spT (.lf 11563654 11563654) (.lf 14095725 14095725))) (.spC (.spT (.lf 16650469 16650469) (.lf 17859373 17965944)) (.spT (.lf 16627796 16627796) (.lf 17841949 17948520)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_103_p8 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23021003 23021003) (.lf 28090032 28090032)) (.spT (.lf 22970505 22970505) (.lf 28035615 28035615))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_103_p9 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩ ⟨6277101735386680763835789423215055370711840057979838660608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11543028 11543028) (.lf 14074138 14074138)) (.spT (.lf 11522508 11522508) (.lf 14052666 14052666))) (.spC (.spT (.lf 16605248 16605248) (.lf 17824440 17931154)) (.spT (.lf 16582824 16582824) (.lf 17789694 17896409)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_103_p10 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215055370711840057979838660608, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11502092 11502092) (.lf 14031308 14031308)) (.spT (.lf 11481781 11481781) (.lf 14010063 14010063))) (.spC (.spT (.lf 16560523 16560523) (.lf 17771105 17877826)) (.spT (.lf 16538344 16538344) (.lf 17745035 17851756)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_103_p11 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22920602 22920602) (.lf 27981868 27981868)) (.spT (.lf 22871287 22871287) (.lf 27928781 27928781))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_103 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11797746 11797746) (.lf 14341021 14341021)) (.spT (.lf 11775903 11775903) (.lf 14318111 14318111))) (.spC (.spT (.lf 16884297 16884297) (.lf 18099120 18205560)) (.spT (.lf 16860318 16860318) (.lf 18081436 18187877)))) (.spT (.spC (.spT (.lf 11754175 11754175) (.lf 14295325 14295325)) (.spT (.lf 11732562 11732562) (.lf 14272664 14272664))) (.spC (.spT (.lf 16836475 16836475) (.lf 18055015 18161403)) (.spT (.lf 16812766 16812766) (.lf 18028567 18134955))))) (.spC (.spT (.lf 23229141 23229141) (.lf 28314622 28314622)) (.spT (.lf 23176165 23176165) (.lf 28257415 28257415)))) (.spT (.spC (.spT (.spC (.spT (.lf 11711061 11711061) (.lf 14250125 14250125)) (.spT (.lf 11689673 11689673) (.lf 14227709 14227709))) (.spC (.spT (.lf 16789190 16789190) (.lf 18002153 18108686)) (.spT (.lf 16765745 16765745) (.lf 17984573 18091106)))) (.spT (.spC (.spT (.lf 11668396 11668396) (.lf 14205414 14205414)) (.spT (.lf 11647230 11647230) (.lf 14183240 14183240))) (.spC (.spT (.lf 16742432 16742432) (.lf 17958228 18064710)) (.spT (.lf 16719249 16719249) (.lf 17931935 18038417))))) (.spC (.spT (.lf 23123824 23123824) (.lf 28200922 28200922)) (.spT (.lf 23072106 23072106) (.lf 28145131 28145131))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11626174 11626174) (.lf 14161184 14161184)) (.spT (.lf 11605226 11605226) (.lf 14139247 14139247))) (.spC (.spT (.lf 16696195 16696195) (.lf 17911721 18018343)) (.spT (.lf 16673269 16673269) (.lf 17885508 17992131)))) (.spT (.spC (.spT (.lf 11584386 11584386) (.lf 14117428 14117428)) (.spT (.lf 11563654 11563654) (.lf 14095725 14095725))) (.spC (.spT (.lf 16650469 16650469) (.lf 17859373 17965944)) (.spT (.lf 16627796 16627796) (.lf 17841949 17948520))))) (.spC (.spT (.lf 23021003 23021003) (.lf 28090032 28090032)) (.spT (.lf 22970505 22970505) (.lf 28035615 28035615)))) (.spT (.spC (.spT (.spC (.spT (.lf 11543028 11543028) (.lf 14074138 14074138)) (.spT (.lf 11522508 11522508) (.lf 14052666 14052666))) (.spC (.spT (.lf 16605248 16605248) (.lf 17824440 17931154)) (.spT (.lf 16582824 16582824) (.lf 17789694 17896409)))) (.spT (.spC (.spT (.lf 11502092 11502092) (.lf 14031308 14031308)) (.spT (.lf 11481781 11481781) (.lf 14010063 14010063))) (.spC (.spT (.lf 16560523 16560523) (.lf 17771105 17877826)) (.spT (.lf 16538344 16538344) (.lf 17745035 17851756))))) (.spC (.spT (.lf 22920602 22920602) (.lf 27981868 27981868)) (.spT (.lf 22871287 22871287) (.lf 27928781 27928781)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214823256954474049178295074816, 0, true⟩) (by decide +kernel) c4_B0a_sub_103_p0 c4_B0a_sub_103_p1) c4_B0a_sub_103_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214900628206929385445476270080, 0, true⟩) (by decide +kernel) c4_B0a_sub_103_p3 c4_B0a_sub_103_p4) c4_B0a_sub_103_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214977999459384721712657465344, 0, true⟩) (by decide +kernel) c4_B0a_sub_103_p6 c4_B0a_sub_103_p7) c4_B0a_sub_103_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215055370711840057979838660608, 0, true⟩) (by decide +kernel) c4_B0a_sub_103_p9 c4_B0a_sub_103_p10) c4_B0a_sub_103_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12163632 12163632) (.lf 14725434 14725434)) (.spT (.lf 12139820 12139820) (.lf 14700381 14700381))) (.spC (.spT (.lf 17287235 17287235) (.lf 18507173 18620939)) (.spT (.lf 17260942 17260942) (.lf 18480076 18593842)))) (.spT (.spC (.spT (.lf 12116139 12116139) (.lf 14675470 14675470)) (.spT (.lf 12092587 12092587) (.lf 14650701 14650701))) (.spC (.spT (.lf 17234802 17234802) (.lf 18462011 18575725)) (.spT (.lf 17208814 17208814) (.lf 18434994 18548707))))) (.spC (.spT (.lf 23677018 23677018) (.lf 28799378 28799378)) (.spT (.lf 23618591 23618591) (.lf 28736033 28736033)))) (.spT (.spC (.spT (.spC (.spT (.lf 12069164 12069164) (.lf 14626071 14626071)) (.spT (.lf 12045868 12045868) (.lf 14601580 14601580))) (.spC (.spT (.lf 17182978 17182978) (.lf 18405420 18520498)) (.spT (.lf 17157291 17157291) (.lf 18378485 18493564)))) (.spT (.spC (.spT (.lf 12022699 12022699) (.lf 14577226 14577226)) (.spT (.lf 11999656 11999656) (.lf 14553009 14553009))) (.spC (.spT (.lf 17131753 17131753) (.lf 18360590 18466629)) (.spT (.lf 17106363 17106363) (.lf 18324799 18439786))))) (.spC (.spT (.lf 23560885 23560885) (.lf 28673500 28673500)) (.spT (.lf 23503887 23503887) (.lf 28611765 28611765))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11976736 11976736) (.lf 14528928 14528928)) (.spT (.lf 11953941 11953941) (.lf 14504980 14504980))) (.spC (.spT (.lf 17081119 17081119) (.lf 18304068 18412593)) (.spT (.lf 17056020 17056020) (.lf 18277308 18385832)))) (.spT (.spC (.spT (.lf 11931267 11931267) (.lf 14481166 14481166)) (.spT (.lf 11908716 11908716) (.lf 14457484 14457484))) (.spC (.spT (.lf 17031065 17031065) (.lf 18250652 18366783)) (.spT (.lf 17006253 17006253) (.lf 18223969 18331206))))) (.spC (.spT (.lf 23447587 23447587) (.lf 28550815 28550815)) (.spT (.lf 23391973 23391973) (.lf 28490638 28490638)))) (.spT (.spC (.spT (.spC (.spT (.lf 11886284 11886284) (.lf 14433934 14433934)) (.spT (.lf 11863973 11863973) (.lf 14410513 14410513))) (.spC (.spT (.lf 16981583 16981583) (.lf 18201147 18308533)) (.spT (.lf 16957053 16957053) (.lf 18174512 18281897)))) (.spT (.spC (.spT (.lf 11841780 11841780) (.lf 14387221 14387221)) (.spT (.lf 11819704 11819704) (.lf 14364058 14364058))) (.spC (.spT (.lf 16932663 16932663) (.lf 18147979 18260487)) (.spT (.lf 16908411 16908411) (.lf 18121421 18233929))))) (.spC (.spT (.lf 23337035 23337035) (.lf 28431222 28431222)) (.spT (.lf 23282761 23282761) (.lf 28372553 28372553)))))) = true) ∧
    (evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11797746 11797746) (.lf 14341021 14341021)) (.spT (.lf 11775903 11775903) (.lf 14318111 14318111))) (.spC (.spT (.lf 16884297 16884297) (.lf 18099120 18205560)) (.spT (.lf 16860318 16860318) (.lf 18081436 18187877)))) (.spT (.spC (.spT (.lf 11754175 11754175) (.lf 14295325 14295325)) (.spT (.lf 11732562 11732562) (.lf 14272664 14272664))) (.spC (.spT (.lf 16836475 16836475) (.lf 18055015 18161403)) (.spT (.lf 16812766 16812766) (.lf 18028567 18134955))))) (.spC (.spT (.lf 23229141 23229141) (.lf 28314622 28314622)) (.spT (.lf 23176165 23176165) (.lf 28257415 28257415)))) (.spT (.spC (.spT (.spC (.spT (.lf 11711061 11711061) (.lf 14250125 14250125)) (.spT (.lf 11689673 11689673) (.lf 14227709 14227709))) (.spC (.spT (.lf 16789190 16789190) (.lf 18002153 18108686)) (.spT (.lf 16765745 16765745) (.lf 17984573 18091106)))) (.spT (.spC (.spT (.lf 11668396 11668396) (.lf 14205414 14205414)) (.spT (.lf 11647230 11647230) (.lf 14183240 14183240))) (.spC (.spT (.lf 16742432 16742432) (.lf 17958228 18064710)) (.spT (.lf 16719249 16719249) (.lf 17931935 18038417))))) (.spC (.spT (.lf 23123824 23123824) (.lf 28200922 28200922)) (.spT (.lf 23072106 23072106) (.lf 28145131 28145131))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11626174 11626174) (.lf 14161184 14161184)) (.spT (.lf 11605226 11605226) (.lf 14139247 14139247))) (.spC (.spT (.lf 16696195 16696195) (.lf 17911721 18018343)) (.spT (.lf 16673269 16673269) (.lf 17885508 17992131)))) (.spT (.spC (.spT (.lf 11584386 11584386) (.lf 14117428 14117428)) (.spT (.lf 11563654 11563654) (.lf 14095725 14095725))) (.spC (.spT (.lf 16650469 16650469) (.lf 17859373 17965944)) (.spT (.lf 16627796 16627796) (.lf 17841949 17948520))))) (.spC (.spT (.lf 23021003 23021003) (.lf 28090032 28090032)) (.spT (.lf 22970505 22970505) (.lf 28035615 28035615)))) (.spT (.spC (.spT (.spC (.spT (.lf 11543028 11543028) (.lf 14074138 14074138)) (.spT (.lf 11522508 11522508) (.lf 14052666 14052666))) (.spC (.spT (.lf 16605248 16605248) (.lf 17824440 17931154)) (.spT (.lf 16582824 16582824) (.lf 17789694 17896409)))) (.spT (.spC (.spT (.lf 11502092 11502092) (.lf 14031308 14031308)) (.spT (.lf 11481781 11481781) (.lf 14010063 14010063))) (.spC (.spT (.lf 16560523 16560523) (.lf 17771105 17877826)) (.spT (.lf 16538344 16538344) (.lf 17745035 17851756))))) (.spC (.spT (.lf 22920602 22920602) (.lf 27981868 27981868)) (.spT (.lf 22871287 22871287) (.lf 27928781 27928781)))))) = true) :=
  ⟨c4_B0a_sub_102, c4_B0a_sub_103⟩

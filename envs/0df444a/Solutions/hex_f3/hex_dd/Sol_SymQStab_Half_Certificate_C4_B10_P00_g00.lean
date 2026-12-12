-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B10_P00_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:44:27.628312+00:00
-- url     : https://prove2.me/submissions/825123b8-05fc-4ef9-b01f-7e9bae203fd4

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
import Definitions.hex_9e.hex_51.Def_YuHalf_Cert_Data_C4_B10_Base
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

theorem c4_B10_bot_s0_0 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 512)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 512)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B10_sub_1_p0 :
    evalC4Tree fn4_B10_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207898529859721453265578098688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 11729715 28608814) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_1_p1 :
    evalC4Tree fn4_B10_s0_0 ⟨6277101735386680763835789423207898529859721453265578098688, 0, true⟩ ⟨6277101735386680763835789423207937215485949121399168696320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 11238366 27427135) (.spC (.lf 11040817 26922287) (.spC (.lf 10932996 26663518) (.spC (.spT (.lf 14392716 14392716) (.lf 10911487 26599197)) (.spT (.lf 14306871 14306871) (.lf 10858363 26482326)))))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_1_p2 :
    evalC4Tree fn4_B10_s0_0 ⟨6277101735386680763835789423207937215485949121399168696320, 0, true⟩ ⟨6277101735386680763835789423207946886892506038432566345728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 14222551 14222551) (.lf 10817614 26370228)) (.spT (.lf 14139718 14139718) (.lf 10764948 26243829))) (.spC (.spT (.lf 14058331 14058331) (.lf 10712466 26138897)) (.spT (.lf 13978354 13978354) (.lf 10670702 26024046)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_1_p3 :
    evalC4Tree fn4_B10_s0_0 ⟨6277101735386680763835789423207946886892506038432566345728, 0, true⟩ ⟨6277101735386680763835789423207956558299062955465963995136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13899750 13899750) (.lf 10629299 25920540)) (.spT (.lf 13822484 13822484) (.lf 10587900 25817041))) (.spC (.spT (.lf 13746521 13746521) (.lf 10546581 25713945)) (.spT (.lf 13671831 13671831) (.lf 10495235 25600983)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_1_p4 :
    evalC4Tree fn4_B10_s0_0 ⟨6277101735386680763835789423207956558299062955465963995136, 0, true⟩ ⟨6277101735386680763835789423207966229705619872499361644544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13598379 13598379) (.lf 10454295 25498393)) (.spT (.lf 13526137 13526137) (.lf 10413537 25396500))) (.spC (.spT (.lf 13455074 13455074) (.lf 10372938 25305192)) (.spT (.lf 13385163 13385163) (.lf 10332498 25214201)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_1_p5 :
    evalC4Tree fn4_B10_s0_0 ⟨6277101735386680763835789423207966229705619872499361644544, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13316374 13316374) (.lf 10297204 25113527)) (.spT (.lf 13248681 13248681) (.lf 10262060 25023157))) (.spC (.spT (.lf 13182059 13182059) (.lf 10222169 24923419)) (.spT (.lf 7325680 18144999) (.lf 10192250 24833663)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_1_p6 :
    evalC4Tree fn4_B10_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.lf 22621396 55298906) (.spC (.lf 21737747 53133968) (.spC (.lf 21398095 52284837) (.spC (.lf 21230922 51866906) (.lf 21230922 51866906))))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_1_p7 :
    evalC4Tree fn4_B10_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.lf 38940521 95508163) (.spC (.lf 38103908 93378603) (.spC (.lf 37657378 92485543) (.spC (.lf 37583829 92117795) (.lf 37583829 92117795))))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_1_p8 :
    evalC4Tree fn4_B10_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.lf 71432775 176455595) (.spC (.lf 70595672 174362838) (.spC (.lf 70250967 173466603) (.lf 70250967 173466603)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_1_p9 :
    evalC4Tree fn4_B10_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.lf 136028971 340308181) (.spC (.lf 135231927 338315569) (.lf 135231927 338315569))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_1_p10 :
    evalC4Tree fn4_B10_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.lf 263073352 674730166) (.lf 263073352 674730166)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_1_p11 :
    evalC4Tree fn4_B10_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.lf 506786461 1358715902) (.lf 506786461 1358715902)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_1_p12 :
    evalC4Tree fn4_B10_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.lf 949635922 2687768401) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_1 :
    evalC4Tree fn4_B10_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spT (.spT (.spT (.spT (.spT (.spC (.lf 11729715 28608814) (.spC (.spC (.lf 11238366 27427135) (.spC (.lf 11040817 26922287) (.spC (.lf 10932996 26663518) (.spC (.spT (.lf 14392716 14392716) (.lf 10911487 26599197)) (.spT (.lf 14306871 14306871) (.lf 10858363 26482326)))))) (.spC (.spC (.spC (.spC (.spT (.lf 14222551 14222551) (.lf 10817614 26370228)) (.spT (.lf 14139718 14139718) (.lf 10764948 26243829))) (.spC (.spT (.lf 14058331 14058331) (.lf 10712466 26138897)) (.spT (.lf 13978354 13978354) (.lf 10670702 26024046)))) (.spC (.spC (.spT (.lf 13899750 13899750) (.lf 10629299 25920540)) (.spT (.lf 13822484 13822484) (.lf 10587900 25817041))) (.spC (.spT (.lf 13746521 13746521) (.lf 10546581 25713945)) (.spT (.lf 13671831 13671831) (.lf 10495235 25600983))))) (.spC (.spC (.spC (.spT (.lf 13598379 13598379) (.lf 10454295 25498393)) (.spT (.lf 13526137 13526137) (.lf 10413537 25396500))) (.spC (.spT (.lf 13455074 13455074) (.lf 10372938 25305192)) (.spT (.lf 13385163 13385163) (.lf 10332498 25214201)))) (.spC (.spC (.spT (.lf 13316374 13316374) (.lf 10297204 25113527)) (.spT (.lf 13248681 13248681) (.lf 10262060 25023157))) (.spC (.spT (.lf 13182059 13182059) (.lf 10222169 24923419)) (.spT (.lf 7325680 18144999) (.lf 10192250 24833663)))))))) (.spC (.lf 22621396 55298906) (.spC (.lf 21737747 53133968) (.spC (.lf 21398095 52284837) (.spC (.lf 21230922 51866906) (.lf 21230922 51866906)))))) (.spC (.lf 38940521 95508163) (.spC (.lf 38103908 93378603) (.spC (.lf 37657378 92485543) (.spC (.lf 37583829 92117795) (.lf 37583829 92117795)))))) (.spC (.lf 71432775 176455595) (.spC (.lf 70595672 174362838) (.spC (.lf 70250967 173466603) (.lf 70250967 173466603))))) (.spC (.lf 136028971 340308181) (.spC (.lf 135231927 338315569) (.lf 135231927 338315569)))) (.spC (.lf 263073352 674730166) (.lf 263073352 674730166))) (.spC (.lf 506786461 1358715902) (.lf 506786461 1358715902))) (.lf 949635922 2687768401)) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207898529859721453265578098688, 0, true⟩) (by decide +kernel) c4_B10_sub_1_p0 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207937215485949121399168696320, 0, true⟩) (by decide +kernel) c4_B10_sub_1_p1 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207956558299062955465963995136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207946886892506038432566345728, 0, true⟩) (by decide +kernel) c4_B10_sub_1_p2 c4_B10_sub_1_p3) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207966229705619872499361644544, 0, true⟩) (by decide +kernel) c4_B10_sub_1_p4 c4_B10_sub_1_p5)))) c4_B10_sub_1_p6) c4_B10_sub_1_p7) c4_B10_sub_1_p8) c4_B10_sub_1_p9) c4_B10_sub_1_p10) c4_B10_sub_1_p11) c4_B10_sub_1_p12)

theorem c4_B10_bot_s0_1 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 256)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 256)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B10_sub_3_p0 :
    evalC4Tree fn4_B10_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.lf 14716904 35857423) (.lf 14716904 35857423)) (.spC (.lf 14460214 35144395) (.spT (.lf 11703029 28307478) (.lf 14403728 34946697)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_3_p1 :
    evalC4Tree fn4_B10_s0_1 ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩ ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11612502 28037657) (.lf 14292310 34625518)) (.spT (.lf 11411342 27658365) (.lf 14181086 34305748))) (.spC (.spT (.lf 11322535 27378903) (.lf 14070724 33974555)) (.spT (.lf 11234422 27006347) (.lf 13961224 33659743)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_3_p2 :
    evalC4Tree fn4_B10_s0_1 ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423208033929551518291733145190400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11042972 26648500) (.lf 13857847 33360894)) (.spT (.lf 10957035 26417648) (.lf 13750004 33077806))) (.spC (.spT (.lf 10892915 26175520) (.lf 13669540 32796703)) (.spT (.lf 10808309 25948247) (.lf 13563369 32518004)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_3_p3 :
    evalC4Tree fn4_B10_s0_1 ⟨6277101735386680763835789423208033929551518291733145190400, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 10734062 25727226) (.lf 13470195 32251852)) (.spT (.lf 10660899 25300339) (.lf 13378383 31989530))) (.spC (.spT (.lf 10598755 25092211) (.lf 13300398 31742410)) (.spT (.lf 10536894 24898139) (.lf 13222769 31509523)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_3_p4 :
    evalC4Tree fn4_B10_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 10460793 24692772) (.lf 13127270 31256407)) (.spT (.lf 10195705 24296939) (.lf 13050502 31026104))) (.spC (.spT (.lf 10136360 24108023) (.lf 12974540 30798020)) (.spT (.lf 10077140 23932339) (.lf 12898740 30583252)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_3_p5 :
    evalC4Tree fn4_B10_s0_1 ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩ ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 10018021 23744450) (.lf 12823067 30356344)) (.spT (.lf 9959436 23583146) (.lf 12748078 30156374))) (.spC (.spT (.lf 9910957 23403985) (.lf 12686025 29945216)) (.spT (.lf 9853054 23244560) (.lf 12611909 29747576)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_3_p6 :
    evalC4Tree fn4_B10_s0_1 ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 9806140 23082571) (.lf 12551859 29554623)) (.spT (.lf 9651361 22742077) (.lf 12478528 29371295))) (.spC (.spT (.lf 9604555 22580336) (.lf 12418011 29177405)) (.spT (.lf 9557750 22430936) (.lf 12357494 28995855)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_3_p7 :
    evalC4Tree fn4_B10_s0_1 ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 9414925 22293994) (.lf 12297045 28826799)) (.spT (.lf 9369088 22146193) (.lf 12237176 28647192))) (.spC (.spT (.lf 9328013 21823286) (.lf 12183527 28486152)) (.spT (.lf 9287081 21692136) (.lf 12130065 28325765)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_3 :
    evalC4Tree fn4_B10_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 14716904 35857423) (.lf 14716904 35857423)) (.spC (.lf 14460214 35144395) (.spT (.lf 11703029 28307478) (.lf 14403728 34946697)))) (.spC (.spC (.spT (.lf 11612502 28037657) (.lf 14292310 34625518)) (.spT (.lf 11411342 27658365) (.lf 14181086 34305748))) (.spC (.spT (.lf 11322535 27378903) (.lf 14070724 33974555)) (.spT (.lf 11234422 27006347) (.lf 13961224 33659743))))) (.spC (.spC (.spC (.spT (.lf 11042972 26648500) (.lf 13857847 33360894)) (.spT (.lf 10957035 26417648) (.lf 13750004 33077806))) (.spC (.spT (.lf 10892915 26175520) (.lf 13669540 32796703)) (.spT (.lf 10808309 25948247) (.lf 13563369 32518004)))) (.spC (.spC (.spT (.lf 10734062 25727226) (.lf 13470195 32251852)) (.spT (.lf 10660899 25300339) (.lf 13378383 31989530))) (.spC (.spT (.lf 10598755 25092211) (.lf 13300398 31742410)) (.spT (.lf 10536894 24898139) (.lf 13222769 31509523)))))) (.spC (.spC (.spC (.spC (.spT (.lf 10460793 24692772) (.lf 13127270 31256407)) (.spT (.lf 10195705 24296939) (.lf 13050502 31026104))) (.spC (.spT (.lf 10136360 24108023) (.lf 12974540 30798020)) (.spT (.lf 10077140 23932339) (.lf 12898740 30583252)))) (.spC (.spC (.spT (.lf 10018021 23744450) (.lf 12823067 30356344)) (.spT (.lf 9959436 23583146) (.lf 12748078 30156374))) (.spC (.spT (.lf 9910957 23403985) (.lf 12686025 29945216)) (.spT (.lf 9853054 23244560) (.lf 12611909 29747576))))) (.spC (.spC (.spC (.spT (.lf 9806140 23082571) (.lf 12551859 29554623)) (.spT (.lf 9651361 22742077) (.lf 12478528 29371295))) (.spC (.spT (.lf 9604555 22580336) (.lf 12418011 29177405)) (.spT (.lf 9557750 22430936) (.lf 12357494 28995855)))) (.spC (.spC (.spT (.lf 9414925 22293994) (.lf 12297045 28826799)) (.spT (.lf 9369088 22146193) (.lf 12237176 28647192))) (.spC (.spT (.lf 9328013 21823286) (.lf 12183527 28486152)) (.spT (.lf 9287081 21692136) (.lf 12130065 28325765))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩) (by decide +kernel) c4_B10_sub_3_p0 c4_B10_sub_3_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208033929551518291733145190400, 0, true⟩) (by decide +kernel) c4_B10_sub_3_p2 c4_B10_sub_3_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩) (by decide +kernel) c4_B10_sub_3_p4 c4_B10_sub_3_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩) (by decide +kernel) c4_B10_sub_3_p6 c4_B10_sub_3_p7)))

private theorem c4_B10_sub_4_p0 :
    evalC4Tree fn4_B10_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 9244019 21554162) (.lf 12073820 28157033)) (.spT (.lf 9207980 21426922) (.lf 12026749 28004050))) (.spC (.spT (.lf 9163018 21306490) (.lf 11968024 27851503)) (.spT (.lf 9118408 21093816) (.lf 11909757 27700009)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_4_p1 :
    evalC4Tree fn4_B10_s0_1 ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩ ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 9083098 20968887) (.lf 11863638 27549498)) (.spT (.lf 8955363 20763463) (.lf 11817386 27410742))) (.spC (.spT (.lf 8920449 20651162) (.lf 11771314 27272526)) (.spT (.lf 8885671 20539300) (.lf 11725422 27134850)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_4_p2 :
    evalC4Tree fn4_B10_s0_1 ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 8851010 20428260) (.lf 11679683 26998082)) (.spT (.lf 8816503 20317269) (.lf 11634148 26861478))) (.spC (.spT (.lf 8782130 20218049) (.lf 11588791 26736744)) (.spT (.lf 8657708 20017738) (.lf 11543610 26601203)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_4_p3 :
    evalC4Tree fn4_B10_s0_1 ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 8632506 19913593) (.lf 11510008 26477894)) (.spT (.lf 8590397 19822092) (.lf 11453862 26354372))) (.spC (.spT (.lf 8573684 19711846) (.lf 11431578 26231418)) (.spT (.lf 8540258 19536884) (.lf 11387011 26119999)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_4_p4 :
    evalC4Tree fn4_B10_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 8507503 19443434) (.lf 11343337 26001301)) (.spT (.lf 8474335 19358442) (.lf 11299114 25890742))) (.spC (.spT (.lf 8453630 19264016) (.lf 11271506 25780355)) (.spT (.lf 8424778 19176344) (.lf 11233037 25670443)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_4_p5 :
    evalC4Tree fn4_B10_s0_1 ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩ ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 8400383 19091672) (.lf 11200511 25566967)) (.spT (.lf 8201324 18832401) (.lf 11167761 25463259))) (.spC (.spT (.lf 8177227 18753517) (.lf 11134947 25364892)) (.spT (.lf 8145347 18659912) (.lf 11091536 25245511)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_4_p6 :
    evalC4Tree fn4_B10_s0_1 ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208256371902327383501291126784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 8126038 18591460) (.lf 11065244 25161448)) (.spT (.lf 8098277 18516699) (.lf 11027441 25064242))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_4_p7 :
    evalC4Tree fn4_B10_s0_1 ⟨6277101735386680763835789423208256371902327383501291126784, 0, true⟩ ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 8082522 18421935) (.lf 11005987 24956740)) (.spT (.spC (.lf 8230354 18355226) (.lf 8230354 18355226)) (.lf 10973806 24870924))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_4_p8 :
    evalC4Tree fn4_B10_s0_1 ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423208275714715441217568086425600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 8041958 18221974) (.lf 8041958 18189935)) (.lf 10936208 24779427)) (.spT (.spC (.lf 8022353 18147314) (.lf 8006372 18083391)) (.lf 10909547 24688781))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_4_p9 :
    evalC4Tree fn4_B10_s0_1 ⟨6277101735386680763835789423208275714715441217568086425600, 0, true⟩ ⟨6277101735386680763835789423208280550418719676084785250304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.lf 7988242 17964407) (.spT (.lf 6540056 14694439) (.lf 7972640 17995611))) (.lf 10877607 24592948)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_4_p10 :
    evalC4Tree fn4_B10_s0_1 ⟨6277101735386680763835789423208280550418719676084785250304, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 6461971 14664812) (.lf 7953195 17957931)) (.spT (.lf 6449325 14624564) (.lf 7937631 17911239))) (.lf 10851076 24508050)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_4 :
    evalC4Tree fn4_B10_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 9244019 21554162) (.lf 12073820 28157033)) (.spT (.lf 9207980 21426922) (.lf 12026749 28004050))) (.spC (.spT (.lf 9163018 21306490) (.lf 11968024 27851503)) (.spT (.lf 9118408 21093816) (.lf 11909757 27700009)))) (.spC (.spC (.spT (.lf 9083098 20968887) (.lf 11863638 27549498)) (.spT (.lf 8955363 20763463) (.lf 11817386 27410742))) (.spC (.spT (.lf 8920449 20651162) (.lf 11771314 27272526)) (.spT (.lf 8885671 20539300) (.lf 11725422 27134850))))) (.spC (.spC (.spC (.spT (.lf 8851010 20428260) (.lf 11679683 26998082)) (.spT (.lf 8816503 20317269) (.lf 11634148 26861478))) (.spC (.spT (.lf 8782130 20218049) (.lf 11588791 26736744)) (.spT (.lf 8657708 20017738) (.lf 11543610 26601203)))) (.spC (.spC (.spT (.lf 8632506 19913593) (.lf 11510008 26477894)) (.spT (.lf 8590397 19822092) (.lf 11453862 26354372))) (.spC (.spT (.lf 8573684 19711846) (.lf 11431578 26231418)) (.spT (.lf 8540258 19536884) (.lf 11387011 26119999)))))) (.spC (.spC (.spC (.spC (.spT (.lf 8507503 19443434) (.lf 11343337 26001301)) (.spT (.lf 8474335 19358442) (.lf 11299114 25890742))) (.spC (.spT (.lf 8453630 19264016) (.lf 11271506 25780355)) (.spT (.lf 8424778 19176344) (.lf 11233037 25670443)))) (.spC (.spC (.spT (.lf 8400383 19091672) (.lf 11200511 25566967)) (.spT (.lf 8201324 18832401) (.lf 11167761 25463259))) (.spC (.spT (.lf 8177227 18753517) (.lf 11134947 25364892)) (.spT (.lf 8145347 18659912) (.lf 11091536 25245511))))) (.spC (.spC (.spC (.spT (.lf 8126038 18591460) (.lf 11065244 25161448)) (.spT (.lf 8098277 18516699) (.lf 11027441 25064242))) (.spC (.spT (.lf 8082522 18421935) (.lf 11005987 24956740)) (.spT (.spC (.lf 8230354 18355226) (.lf 8230354 18355226)) (.lf 10973806 24870924)))) (.spC (.spC (.spT (.spC (.lf 8041958 18221974) (.lf 8041958 18189935)) (.lf 10936208 24779427)) (.spT (.spC (.lf 8022353 18147314) (.lf 8006372 18083391)) (.lf 10909547 24688781))) (.spC (.spT (.spC (.lf 7988242 17964407) (.spT (.lf 6540056 14694439) (.lf 7972640 17995611))) (.lf 10877607 24592948)) (.spT (.spC (.spT (.lf 6461971 14664812) (.lf 7953195 17957931)) (.spT (.lf 6449325 14624564) (.lf 7937631 17911239))) (.lf 10851076 24508050))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩) (by decide +kernel) c4_B10_sub_4_p0 c4_B10_sub_4_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩) (by decide +kernel) c4_B10_sub_4_p2 c4_B10_sub_4_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩) (by decide +kernel) c4_B10_sub_4_p4 c4_B10_sub_4_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208256371902327383501291126784, 0, true⟩) (by decide +kernel) c4_B10_sub_4_p6 c4_B10_sub_4_p7) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208275714715441217568086425600, 0, true⟩) (by decide +kernel) c4_B10_sub_4_p8 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208280550418719676084785250304, 0, true⟩) (by decide +kernel) c4_B10_sub_4_p9 c4_B10_sub_4_p10)))))

private theorem c4_B10_sub_5_p0 :
    evalC4Tree fn4_B10_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 25260324 61377262) (.lf 25260324 61377262)) (.spC (.lf 24531661 58899807) (.lf 24531661 58899807))) (.spC (.spC (.lf 23964923 56916733) (.lf 23964923 56916733)) (.spC (.lf 23525411 55274349) (.lf 23525411 55274349)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_5_p1 :
    evalC4Tree fn4_B10_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 23154079 53931744) (.lf 23154079 53931744)) (.spC (.lf 22928845 52895667) (.lf 22928845 52895667))) (.spC (.spC (.lf 22707089 51963249) (.lf 22707089 51963249)) (.spC (.lf 22530380 51168059) (.lf 22530380 51168059)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_5 :
    evalC4Tree fn4_B10_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 25260324 61377262) (.lf 25260324 61377262)) (.spC (.lf 24531661 58899807) (.lf 24531661 58899807))) (.spC (.spC (.lf 23964923 56916733) (.lf 23964923 56916733)) (.spC (.lf 23525411 55274349) (.lf 23525411 55274349)))) (.spC (.spC (.spC (.lf 23154079 53931744) (.lf 23154079 53931744)) (.spC (.lf 22928845 52895667) (.lf 22928845 52895667))) (.spC (.spC (.lf 22707089 51963249) (.lf 22707089 51963249)) (.spC (.lf 22530380 51168059) (.lf 22530380 51168059))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) c4_B10_sub_5_p0 c4_B10_sub_5_p1)

private theorem c4_B10_sub_6_p0 :
    evalC4Tree fn4_B10_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.lf 41613857 101412087) (.lf 41613857 101412087)) (.spC (.lf 40968681 98710412) (.lf 40968681 98710412))) (.spC (.spC (.lf 40494141 96606273) (.lf 40494141 96606273)) (.spC (.lf 40256870 94945380) (.lf 40256870 94945380)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_6_p1 :
    evalC4Tree fn4_B10_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.lf 40027667 93050331) (.lf 40027667 93050331)) (.spC (.lf 39871614 91216705) (.lf 39871614 91216705))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_6 :
    evalC4Tree fn4_B10_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 41613857 101412087) (.lf 41613857 101412087)) (.spC (.lf 40968681 98710412) (.lf 40968681 98710412))) (.spC (.spC (.lf 40494141 96606273) (.lf 40494141 96606273)) (.spC (.lf 40256870 94945380) (.lf 40256870 94945380)))) (.spC (.spC (.lf 40027667 93050331) (.lf 40027667 93050331)) (.spC (.lf 39871614 91216705) (.lf 39871614 91216705)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) c4_B10_sub_6_p0 c4_B10_sub_6_p1)

end YuHalf.Cert.Data

theorem solution :
    ((let xBot := (B.mul (SValPt (B.ofRat 1 512)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 512)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B10_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spT (.spT (.spT (.spT (.spT (.spC (.lf 11729715 28608814) (.spC (.spC (.lf 11238366 27427135) (.spC (.lf 11040817 26922287) (.spC (.lf 10932996 26663518) (.spC (.spT (.lf 14392716 14392716) (.lf 10911487 26599197)) (.spT (.lf 14306871 14306871) (.lf 10858363 26482326)))))) (.spC (.spC (.spC (.spC (.spT (.lf 14222551 14222551) (.lf 10817614 26370228)) (.spT (.lf 14139718 14139718) (.lf 10764948 26243829))) (.spC (.spT (.lf 14058331 14058331) (.lf 10712466 26138897)) (.spT (.lf 13978354 13978354) (.lf 10670702 26024046)))) (.spC (.spC (.spT (.lf 13899750 13899750) (.lf 10629299 25920540)) (.spT (.lf 13822484 13822484) (.lf 10587900 25817041))) (.spC (.spT (.lf 13746521 13746521) (.lf 10546581 25713945)) (.spT (.lf 13671831 13671831) (.lf 10495235 25600983))))) (.spC (.spC (.spC (.spT (.lf 13598379 13598379) (.lf 10454295 25498393)) (.spT (.lf 13526137 13526137) (.lf 10413537 25396500))) (.spC (.spT (.lf 13455074 13455074) (.lf 10372938 25305192)) (.spT (.lf 13385163 13385163) (.lf 10332498 25214201)))) (.spC (.spC (.spT (.lf 13316374 13316374) (.lf 10297204 25113527)) (.spT (.lf 13248681 13248681) (.lf 10262060 25023157))) (.spC (.spT (.lf 13182059 13182059) (.lf 10222169 24923419)) (.spT (.lf 7325680 18144999) (.lf 10192250 24833663)))))))) (.spC (.lf 22621396 55298906) (.spC (.lf 21737747 53133968) (.spC (.lf 21398095 52284837) (.spC (.lf 21230922 51866906) (.lf 21230922 51866906)))))) (.spC (.lf 38940521 95508163) (.spC (.lf 38103908 93378603) (.spC (.lf 37657378 92485543) (.spC (.lf 37583829 92117795) (.lf 37583829 92117795)))))) (.spC (.lf 71432775 176455595) (.spC (.lf 70595672 174362838) (.spC (.lf 70250967 173466603) (.lf 70250967 173466603))))) (.spC (.lf 136028971 340308181) (.spC (.lf 135231927 338315569) (.lf 135231927 338315569)))) (.spC (.lf 263073352 674730166) (.lf 263073352 674730166))) (.spC (.lf 506786461 1358715902) (.lf 506786461 1358715902))) (.lf 949635922 2687768401)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 256)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 256)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B10_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 14716904 35857423) (.lf 14716904 35857423)) (.spC (.lf 14460214 35144395) (.spT (.lf 11703029 28307478) (.lf 14403728 34946697)))) (.spC (.spC (.spT (.lf 11612502 28037657) (.lf 14292310 34625518)) (.spT (.lf 11411342 27658365) (.lf 14181086 34305748))) (.spC (.spT (.lf 11322535 27378903) (.lf 14070724 33974555)) (.spT (.lf 11234422 27006347) (.lf 13961224 33659743))))) (.spC (.spC (.spC (.spT (.lf 11042972 26648500) (.lf 13857847 33360894)) (.spT (.lf 10957035 26417648) (.lf 13750004 33077806))) (.spC (.spT (.lf 10892915 26175520) (.lf 13669540 32796703)) (.spT (.lf 10808309 25948247) (.lf 13563369 32518004)))) (.spC (.spC (.spT (.lf 10734062 25727226) (.lf 13470195 32251852)) (.spT (.lf 10660899 25300339) (.lf 13378383 31989530))) (.spC (.spT (.lf 10598755 25092211) (.lf 13300398 31742410)) (.spT (.lf 10536894 24898139) (.lf 13222769 31509523)))))) (.spC (.spC (.spC (.spC (.spT (.lf 10460793 24692772) (.lf 13127270 31256407)) (.spT (.lf 10195705 24296939) (.lf 13050502 31026104))) (.spC (.spT (.lf 10136360 24108023) (.lf 12974540 30798020)) (.spT (.lf 10077140 23932339) (.lf 12898740 30583252)))) (.spC (.spC (.spT (.lf 10018021 23744450) (.lf 12823067 30356344)) (.spT (.lf 9959436 23583146) (.lf 12748078 30156374))) (.spC (.spT (.lf 9910957 23403985) (.lf 12686025 29945216)) (.spT (.lf 9853054 23244560) (.lf 12611909 29747576))))) (.spC (.spC (.spC (.spT (.lf 9806140 23082571) (.lf 12551859 29554623)) (.spT (.lf 9651361 22742077) (.lf 12478528 29371295))) (.spC (.spT (.lf 9604555 22580336) (.lf 12418011 29177405)) (.spT (.lf 9557750 22430936) (.lf 12357494 28995855)))) (.spC (.spC (.spT (.lf 9414925 22293994) (.lf 12297045 28826799)) (.spT (.lf 9369088 22146193) (.lf 12237176 28647192))) (.spC (.spT (.lf 9328013 21823286) (.lf 12183527 28486152)) (.spT (.lf 9287081 21692136) (.lf 12130065 28325765))))))) = true) ∧
    (evalC4Tree fn4_B10_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 9244019 21554162) (.lf 12073820 28157033)) (.spT (.lf 9207980 21426922) (.lf 12026749 28004050))) (.spC (.spT (.lf 9163018 21306490) (.lf 11968024 27851503)) (.spT (.lf 9118408 21093816) (.lf 11909757 27700009)))) (.spC (.spC (.spT (.lf 9083098 20968887) (.lf 11863638 27549498)) (.spT (.lf 8955363 20763463) (.lf 11817386 27410742))) (.spC (.spT (.lf 8920449 20651162) (.lf 11771314 27272526)) (.spT (.lf 8885671 20539300) (.lf 11725422 27134850))))) (.spC (.spC (.spC (.spT (.lf 8851010 20428260) (.lf 11679683 26998082)) (.spT (.lf 8816503 20317269) (.lf 11634148 26861478))) (.spC (.spT (.lf 8782130 20218049) (.lf 11588791 26736744)) (.spT (.lf 8657708 20017738) (.lf 11543610 26601203)))) (.spC (.spC (.spT (.lf 8632506 19913593) (.lf 11510008 26477894)) (.spT (.lf 8590397 19822092) (.lf 11453862 26354372))) (.spC (.spT (.lf 8573684 19711846) (.lf 11431578 26231418)) (.spT (.lf 8540258 19536884) (.lf 11387011 26119999)))))) (.spC (.spC (.spC (.spC (.spT (.lf 8507503 19443434) (.lf 11343337 26001301)) (.spT (.lf 8474335 19358442) (.lf 11299114 25890742))) (.spC (.spT (.lf 8453630 19264016) (.lf 11271506 25780355)) (.spT (.lf 8424778 19176344) (.lf 11233037 25670443)))) (.spC (.spC (.spT (.lf 8400383 19091672) (.lf 11200511 25566967)) (.spT (.lf 8201324 18832401) (.lf 11167761 25463259))) (.spC (.spT (.lf 8177227 18753517) (.lf 11134947 25364892)) (.spT (.lf 8145347 18659912) (.lf 11091536 25245511))))) (.spC (.spC (.spC (.spT (.lf 8126038 18591460) (.lf 11065244 25161448)) (.spT (.lf 8098277 18516699) (.lf 11027441 25064242))) (.spC (.spT (.lf 8082522 18421935) (.lf 11005987 24956740)) (.spT (.spC (.lf 8230354 18355226) (.lf 8230354 18355226)) (.lf 10973806 24870924)))) (.spC (.spC (.spT (.spC (.lf 8041958 18221974) (.lf 8041958 18189935)) (.lf 10936208 24779427)) (.spT (.spC (.lf 8022353 18147314) (.lf 8006372 18083391)) (.lf 10909547 24688781))) (.spC (.spT (.spC (.lf 7988242 17964407) (.spT (.lf 6540056 14694439) (.lf 7972640 17995611))) (.lf 10877607 24592948)) (.spT (.spC (.spT (.lf 6461971 14664812) (.lf 7953195 17957931)) (.spT (.lf 6449325 14624564) (.lf 7937631 17911239))) (.lf 10851076 24508050))))))) = true) ∧
    (evalC4Tree fn4_B10_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 25260324 61377262) (.lf 25260324 61377262)) (.spC (.lf 24531661 58899807) (.lf 24531661 58899807))) (.spC (.spC (.lf 23964923 56916733) (.lf 23964923 56916733)) (.spC (.lf 23525411 55274349) (.lf 23525411 55274349)))) (.spC (.spC (.spC (.lf 23154079 53931744) (.lf 23154079 53931744)) (.spC (.lf 22928845 52895667) (.lf 22928845 52895667))) (.spC (.spC (.lf 22707089 51963249) (.lf 22707089 51963249)) (.spC (.lf 22530380 51168059) (.lf 22530380 51168059))))) = true) ∧
    (evalC4Tree fn4_B10_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 41613857 101412087) (.lf 41613857 101412087)) (.spC (.lf 40968681 98710412) (.lf 40968681 98710412))) (.spC (.spC (.lf 40494141 96606273) (.lf 40494141 96606273)) (.spC (.lf 40256870 94945380) (.lf 40256870 94945380)))) (.spC (.spC (.lf 40027667 93050331) (.lf 40027667 93050331)) (.spC (.lf 39871614 91216705) (.lf 39871614 91216705)))) = true) :=
  ⟨c4_B10_bot_s0_0, c4_B10_sub_1, c4_B10_bot_s0_1, c4_B10_sub_3, c4_B10_sub_4, c4_B10_sub_5, c4_B10_sub_6⟩

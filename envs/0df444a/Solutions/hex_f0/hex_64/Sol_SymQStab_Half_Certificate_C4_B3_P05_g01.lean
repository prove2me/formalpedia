-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B3_P05_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:26:49.411964+00:00
-- url     : https://prove2.me/submissions/101d23da-d10f-4c61-b6a0-fa62e24ac9ca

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

private theorem c4_B3_sub_112_p0 :
    evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 130060972 139246507) (.lf 152732150 163707515)) (.spT (.lf 128456857 137062032) (.lf 151543573 161924650))) (.spC (.spT (.lf 128044523 136073837) (.lf 150364210 160155605)) (.spT (.lf 127048067 134506019) (.lf 149194060 158400381)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_112_p1 :
    evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 125612328 133083101) (.lf 148187815 156816306)) (.spT (.lf 124756158 131657654) (.lf 147177772 155229094))) (.spC (.spT (.lf 124027998 130505011) (.lf 146318745 153938872)) (.spT (.lf 123586796 129500050) (.lf 145463079 152512764)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_112 :
    evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 130060972 139246507) (.lf 152732150 163707515)) (.spT (.lf 128456857 137062032) (.lf 151543573 161924650))) (.spC (.spT (.lf 128044523 136073837) (.lf 150364210 160155605)) (.spT (.lf 127048067 134506019) (.lf 149194060 158400381)))) (.spC (.spC (.spT (.lf 125612328 133083101) (.lf 148187815 156816306)) (.spT (.lf 124756158 131657654) (.lf 147177772 155229094))) (.spC (.spT (.lf 124027998 130505011) (.lf 146318745 153938872)) (.spT (.lf 123586796 129500050) (.lf 145463079 152512764))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) c4_B3_sub_112_p0 c4_B3_sub_112_p1)

private theorem c4_B3_sub_113_p0 :
    evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 243275223 261848382) (.lf 242087355 259710221)) (.lf 355261148 355261148)) (.spT (.spC (.lf 239503514 255893971) (.lf 239503514 255893971)) (.lf 348486207 348486207))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_113_p1 :
    evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 236266735 250505745) (.lf 236266735 250505745)) (.lf 342581979 342581979)) (.spT (.spC (.lf 233514113 246697526) (.lf 233514113 246697526)) (.lf 337463206 337463206))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_113 :
    evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 243275223 261848382) (.lf 242087355 259710221)) (.lf 355261148 355261148)) (.spT (.spC (.lf 239503514 255893971) (.lf 239503514 255893971)) (.lf 348486207 348486207))) (.spC (.spT (.spC (.lf 236266735 250505745) (.lf 236266735 250505745)) (.lf 342581979 342581979)) (.spT (.spC (.lf 233514113 246697526) (.lf 233514113 246697526)) (.lf 337463206 337463206)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) c4_B3_sub_113_p0 c4_B3_sub_113_p1)

private theorem c4_B3_sub_114_p0 :
    evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 422209492 457269870) (.lf 465886336 506406320)) (.spT (.lf 415650898 447168717) (.lf 458649267 494646082))) (.lf 634717781 693062399)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_114_p1 :
    evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.lf 449480208 479221539) (.spT (.lf 405272736 430193383) (.lf 448163371 475709975))) (.lf 618819262 663194833)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_114 :
    evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 422209492 457269870) (.lf 465886336 506406320)) (.spT (.lf 415650898 447168717) (.lf 458649267 494646082))) (.lf 634717781 693062399)) (.spT (.spC (.lf 449480208 479221539) (.spT (.lf 405272736 430193383) (.lf 448163371 475709975))) (.lf 618819262 663194833))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) c4_B3_sub_114_p0 c4_B3_sub_114_p1)

theorem c4_B3_sub_115 :
    evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 803241221 883814053) (.lf 884429044 977093678)) (.spT (.lf 783017348 845146858) (.lf 864019143 936273876))) (.spC (.lf 1185286103 1314423987) (.lf 1185286103 1314423987))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_116 :
    evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1478187608 1665306757) (.lf 1749820373 1993792893)) (.spT (.lf 1999493901 2307109534) (.spC (.lf 2248151062 2668139862) (.lf 2227179542 2601030998)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_bot_s2_1 :
    (let xBot := (B.mul (SValPt (B.ofRat 3 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 3 8)) (B.ofRat 3 8)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B3_sub_118_p0 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17818036 17818036) (.lf 19906452 20737932)) (.spT (.lf 17803550 17803550) (.lf 19887069 20718548))) (.lf 32133979 32133979)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_118_p1 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩ ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17789205 17789205) (.lf 19877321 20696754)) (.spT (.lf 17775001 17775001) (.lf 19867643 20687077))) (.lf 32082218 32082218)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_118_p2 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩ ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17760936 17760936) (.lf 19857919 20672157)) (.spT (.lf 17747011 17747011) (.lf 19838583 20643154))) (.lf 32031468 32031468)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_118_p3 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩ ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17733223 17733223) (.lf 19828844 20631032)) (.spT (.lf 17719574 17719574) (.lf 19809537 20611725))) (.lf 31981718 31981718)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_118_p4 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17706061 17706061) (.lf 19809442 20587105)) (.spT (.lf 17692685 17692685) (.lf 19790153 20567816))) (.lf 31932959 31932959)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_118_p5 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩ ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17679444 17679444) (.lf 19780453 20546100)) (.spT (.lf 17666338 17666338) (.lf 19761192 20526839))) (.lf 31885181 31885181)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_118_p6 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩ ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17653367 17653367) (.lf 19761145 20502362)) (.spT (.lf 17640529 17640529) (.lf 19741904 20492741))) (.lf 31838375 31838375)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_118_p7 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17627825 17627825) (.lf 19741857 20470976)) (.spT (.lf 17615252 17615252) (.lf 19722634 20451753))) (.lf 31792532 31792532)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_118_p8 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17602812 17602812) (.lf 19714446 20438443)) (.spT (.lf 17590503 17590503) (.lf 19704820 20419191))) (.lf 31747642 31747642)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_118_p9 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩ ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17578325 17578325) (.lf 19694033 20406039)) (.spT (.lf 17566276 17566276) (.lf 19674857 20386863))) (.lf 31703698 31703698)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_118_p10 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩ ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17554357 17554357) (.lf 19676917 20374220)) (.spT (.lf 17542568 17542568) (.lf 19657664 20345340))) (.lf 31660690 31660690)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_118_p11 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩ ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17530906 17530906) (.lf 19657711 20333324)) (.spT (.lf 17519372 17519372) (.lf 19638477 20314089))) (.lf 31618610 31618610)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_118_p12 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17507966 17507966) (.lf 19638448 20299387)) (.spT (.lf 17496686 17496686) (.lf 19619233 20289779))) (.lf 31577451 31577451)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_118_p13 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩ ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17485532 17485532) (.lf 19619280 20268169)) (.spT (.lf 17474505 17474505) (.lf 19600083 20258571))) (.lf 31537205 31537205)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_118_p14 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩ ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17463602 17463602) (.lf 19590526 20224692)) (.spT (.lf 17452824 17452824) (.lf 19590526 20224692))) (.lf 31497863 31497863)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_118_p15 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17442170 17442170) (.lf 19590582 20212713)) (.spT (.lf 17431639 17431639) (.lf 19571414 20193544))) (.lf 31459419 31459419)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_118 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17818036 17818036) (.lf 19906452 20737932)) (.spT (.lf 17803550 17803550) (.lf 19887069 20718548))) (.lf 32133979 32133979)) (.spT (.spC (.spT (.lf 17789205 17789205) (.lf 19877321 20696754)) (.spT (.lf 17775001 17775001) (.lf 19867643 20687077))) (.lf 32082218 32082218))) (.spC (.spT (.spC (.spT (.lf 17760936 17760936) (.lf 19857919 20672157)) (.spT (.lf 17747011 17747011) (.lf 19838583 20643154))) (.lf 32031468 32031468)) (.spT (.spC (.spT (.lf 17733223 17733223) (.lf 19828844 20631032)) (.spT (.lf 17719574 17719574) (.lf 19809537 20611725))) (.lf 31981718 31981718)))) (.spC (.spC (.spT (.spC (.spT (.lf 17706061 17706061) (.lf 19809442 20587105)) (.spT (.lf 17692685 17692685) (.lf 19790153 20567816))) (.lf 31932959 31932959)) (.spT (.spC (.spT (.lf 17679444 17679444) (.lf 19780453 20546100)) (.spT (.lf 17666338 17666338) (.lf 19761192 20526839))) (.lf 31885181 31885181))) (.spC (.spT (.spC (.spT (.lf 17653367 17653367) (.lf 19761145 20502362)) (.spT (.lf 17640529 17640529) (.lf 19741904 20492741))) (.lf 31838375 31838375)) (.spT (.spC (.spT (.lf 17627825 17627825) (.lf 19741857 20470976)) (.spT (.lf 17615252 17615252) (.lf 19722634 20451753))) (.lf 31792532 31792532))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17602812 17602812) (.lf 19714446 20438443)) (.spT (.lf 17590503 17590503) (.lf 19704820 20419191))) (.lf 31747642 31747642)) (.spT (.spC (.spT (.lf 17578325 17578325) (.lf 19694033 20406039)) (.spT (.lf 17566276 17566276) (.lf 19674857 20386863))) (.lf 31703698 31703698))) (.spC (.spT (.spC (.spT (.lf 17554357 17554357) (.lf 19676917 20374220)) (.spT (.lf 17542568 17542568) (.lf 19657664 20345340))) (.lf 31660690 31660690)) (.spT (.spC (.spT (.lf 17530906 17530906) (.lf 19657711 20333324)) (.spT (.lf 17519372 17519372) (.lf 19638477 20314089))) (.lf 31618610 31618610)))) (.spC (.spC (.spT (.spC (.spT (.lf 17507966 17507966) (.lf 19638448 20299387)) (.spT (.lf 17496686 17496686) (.lf 19619233 20289779))) (.lf 31577451 31577451)) (.spT (.spC (.spT (.lf 17485532 17485532) (.lf 19619280 20268169)) (.spT (.lf 17474505 17474505) (.lf 19600083 20258571))) (.lf 31537205 31537205))) (.spC (.spT (.spC (.spT (.lf 17463602 17463602) (.lf 19590526 20224692)) (.spT (.lf 17452824 17452824) (.lf 19590526 20224692))) (.lf 31497863 31497863)) (.spT (.spC (.spT (.lf 17442170 17442170) (.lf 19590582 20212713)) (.spT (.lf 17431639 17431639) (.lf 19571414 20193544))) (.lf 31459419 31459419)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩) (by decide +kernel) c4_B3_sub_118_p0 c4_B3_sub_118_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩) (by decide +kernel) c4_B3_sub_118_p2 c4_B3_sub_118_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩) (by decide +kernel) c4_B3_sub_118_p4 c4_B3_sub_118_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩) (by decide +kernel) c4_B3_sub_118_p6 c4_B3_sub_118_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩) (by decide +kernel) c4_B3_sub_118_p8 c4_B3_sub_118_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩) (by decide +kernel) c4_B3_sub_118_p10 c4_B3_sub_118_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩) (by decide +kernel) c4_B3_sub_118_p12 c4_B3_sub_118_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩) (by decide +kernel) c4_B3_sub_118_p14 c4_B3_sub_118_p15))))

private theorem c4_B3_sub_119_p0 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17421232 17421232) (.lf 19552420 20169175)) (.spT (.lf 17410948 17410948) (.lf 19552420 20150025))) (.lf 31421866 31421866)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_119_p1 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩ ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17400785 17400785) (.lf 19552467 20138054)) (.spT (.lf 17390744 17390744) (.lf 19533335 20118922))) (.lf 31385196 31385196)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_119_p2 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩ ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17380825 17380825) (.lf 19523835 20116535)) (.spT (.lf 17371026 17371026) (.lf 19533391 20106978))) (.lf 31349403 31349403)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_119_p3 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩ ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17361348 17361348) (.lf 19514301 20082735)) (.spT (.lf 17351790 17351790) (.lf 19504750 20073183))) (.lf 31314479 31314479)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_119_p4 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423240626569648328694283223695360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17342351 17342351) (.lf 19495221 20051601)) (.spT (.lf 17333031 17333031) (.lf 19485679 20042058))) (.lf 31280420 31280420)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_119_p5 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423240626569648328694283223695360, 0, true⟩ ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17323829 17323829) (.lf 19493152 20027389)) (.spT (.lf 17314746 17314746) (.lf 19474171 20008408))) (.lf 31247217 31247217)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_119_p6 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩ ⟨6277101735386680763835789423240936054658150039351948476416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17305781 17305781) (.lf 19466692 19996386)) (.spT (.lf 17296932 17296932) (.lf 19457163 19977329))) (.lf 31214867 31214867)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_119_p7 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423240936054658150039351948476416, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17288201 17288201) (.lf 19464625 19981633)) (.spT (.lf 17279587 17279587) (.lf 19455149 19962680))) (.lf 31183361 31183361)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_119_p8 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17271088 17271088) (.lf 19445561 19950321)) (.spT (.lf 17262706 17262706) (.lf 19436089 19931378))) (.lf 31152696 31152696)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_119_p9 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩ ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17254439 17254439) (.lf 19436043 19928817)) (.spT (.lf 17246286 17246286) (.lf 19436043 19909892))) (.lf 31122864 31122864)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_119_p10 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩ ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17238249 17238249) (.lf 19426567 19895194)) (.spT (.lf 17230326 17230326) (.lf 19407651 19885736))) (.lf 31093862 31093862)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_119_p11 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩ ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17222516 17222516) (.lf 19417081 19873668)) (.spT (.lf 17214821 17214821) (.lf 19407628 19864215))) (.lf 31065683 31065683)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_119_p12 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17207239 17207239) (.lf 19388703 19840088)) (.spT (.lf 17199769 17199769) (.lf 19398151 19840088))) (.lf 31038323 31038323)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_119_p13 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩ ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17192412 17192412) (.lf 19379240 19818593)) (.spT (.lf 17185168 17185168) (.lf 19379240 19809149))) (.lf 31011777 31011777)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_119_p14 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩ ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17178035 17178035) (.lf 19369777 19803907)) (.spT (.lf 17171014 17171014) (.lf 19369777 19785028))) (.lf 30986040 30986040)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_119_p15 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17164105 17164105) (.lf 19360324 19782424)) (.spT (.lf 17157306 17157306) (.lf 19360324 19763555))) (.lf 30961107 30961107)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_119 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17421232 17421232) (.lf 19552420 20169175)) (.spT (.lf 17410948 17410948) (.lf 19552420 20150025))) (.lf 31421866 31421866)) (.spT (.spC (.spT (.lf 17400785 17400785) (.lf 19552467 20138054)) (.spT (.lf 17390744 17390744) (.lf 19533335 20118922))) (.lf 31385196 31385196))) (.spC (.spT (.spC (.spT (.lf 17380825 17380825) (.lf 19523835 20116535)) (.spT (.lf 17371026 17371026) (.lf 19533391 20106978))) (.lf 31349403 31349403)) (.spT (.spC (.spT (.lf 17361348 17361348) (.lf 19514301 20082735)) (.spT (.lf 17351790 17351790) (.lf 19504750 20073183))) (.lf 31314479 31314479)))) (.spC (.spC (.spT (.spC (.spT (.lf 17342351 17342351) (.lf 19495221 20051601)) (.spT (.lf 17333031 17333031) (.lf 19485679 20042058))) (.lf 31280420 31280420)) (.spT (.spC (.spT (.lf 17323829 17323829) (.lf 19493152 20027389)) (.spT (.lf 17314746 17314746) (.lf 19474171 20008408))) (.lf 31247217 31247217))) (.spC (.spT (.spC (.spT (.lf 17305781 17305781) (.lf 19466692 19996386)) (.spT (.lf 17296932 17296932) (.lf 19457163 19977329))) (.lf 31214867 31214867)) (.spT (.spC (.spT (.lf 17288201 17288201) (.lf 19464625 19981633)) (.spT (.lf 17279587 17279587) (.lf 19455149 19962680))) (.lf 31183361 31183361))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17271088 17271088) (.lf 19445561 19950321)) (.spT (.lf 17262706 17262706) (.lf 19436089 19931378))) (.lf 31152696 31152696)) (.spT (.spC (.spT (.lf 17254439 17254439) (.lf 19436043 19928817)) (.spT (.lf 17246286 17246286) (.lf 19436043 19909892))) (.lf 31122864 31122864))) (.spC (.spT (.spC (.spT (.lf 17238249 17238249) (.lf 19426567 19895194)) (.spT (.lf 17230326 17230326) (.lf 19407651 19885736))) (.lf 31093862 31093862)) (.spT (.spC (.spT (.lf 17222516 17222516) (.lf 19417081 19873668)) (.spT (.lf 17214821 17214821) (.lf 19407628 19864215))) (.lf 31065683 31065683)))) (.spC (.spC (.spT (.spC (.spT (.lf 17207239 17207239) (.lf 19388703 19840088)) (.spT (.lf 17199769 17199769) (.lf 19398151 19840088))) (.lf 31038323 31038323)) (.spT (.spC (.spT (.lf 17192412 17192412) (.lf 19379240 19818593)) (.spT (.lf 17185168 17185168) (.lf 19379240 19809149))) (.lf 31011777 31011777))) (.spC (.spT (.spC (.spT (.lf 17178035 17178035) (.lf 19369777 19803907)) (.spT (.lf 17171014 17171014) (.lf 19369777 19785028))) (.lf 30986040 30986040)) (.spT (.spC (.spT (.lf 17164105 17164105) (.lf 19360324 19782424)) (.spT (.lf 17157306 17157306) (.lf 19360324 19763555))) (.lf 30961107 30961107)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩) (by decide +kernel) c4_B3_sub_119_p0 c4_B3_sub_119_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩) (by decide +kernel) c4_B3_sub_119_p2 c4_B3_sub_119_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240626569648328694283223695360, 0, true⟩) (by decide +kernel) c4_B3_sub_119_p4 c4_B3_sub_119_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240936054658150039351948476416, 0, true⟩) (by decide +kernel) c4_B3_sub_119_p6 c4_B3_sub_119_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩) (by decide +kernel) c4_B3_sub_119_p8 c4_B3_sub_119_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩) (by decide +kernel) c4_B3_sub_119_p10 c4_B3_sub_119_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩) (by decide +kernel) c4_B3_sub_119_p12 c4_B3_sub_119_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩) (by decide +kernel) c4_B3_sub_119_p14 c4_B3_sub_119_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 130060972 139246507) (.lf 152732150 163707515)) (.spT (.lf 128456857 137062032) (.lf 151543573 161924650))) (.spC (.spT (.lf 128044523 136073837) (.lf 150364210 160155605)) (.spT (.lf 127048067 134506019) (.lf 149194060 158400381)))) (.spC (.spC (.spT (.lf 125612328 133083101) (.lf 148187815 156816306)) (.spT (.lf 124756158 131657654) (.lf 147177772 155229094))) (.spC (.spT (.lf 124027998 130505011) (.lf 146318745 153938872)) (.spT (.lf 123586796 129500050) (.lf 145463079 152512764))))) = true) ∧
    (evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 243275223 261848382) (.lf 242087355 259710221)) (.lf 355261148 355261148)) (.spT (.spC (.lf 239503514 255893971) (.lf 239503514 255893971)) (.lf 348486207 348486207))) (.spC (.spT (.spC (.lf 236266735 250505745) (.lf 236266735 250505745)) (.lf 342581979 342581979)) (.spT (.spC (.lf 233514113 246697526) (.lf 233514113 246697526)) (.lf 337463206 337463206)))) = true) ∧
    (evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 422209492 457269870) (.lf 465886336 506406320)) (.spT (.lf 415650898 447168717) (.lf 458649267 494646082))) (.lf 634717781 693062399)) (.spT (.spC (.lf 449480208 479221539) (.spT (.lf 405272736 430193383) (.lf 448163371 475709975))) (.lf 618819262 663194833))) = true) ∧
    (evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 803241221 883814053) (.lf 884429044 977093678)) (.spT (.lf 783017348 845146858) (.lf 864019143 936273876))) (.spC (.lf 1185286103 1314423987) (.lf 1185286103 1314423987))) = true) ∧
    (evalC4Tree fn4_B3_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1478187608 1665306757) (.lf 1749820373 1993792893)) (.spT (.lf 1999493901 2307109534) (.spC (.lf 2248151062 2668139862) (.lf 2227179542 2601030998)))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 3 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 3 8)) (B.ofRat 3 8)))) = true) ∧
    (evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17818036 17818036) (.lf 19906452 20737932)) (.spT (.lf 17803550 17803550) (.lf 19887069 20718548))) (.lf 32133979 32133979)) (.spT (.spC (.spT (.lf 17789205 17789205) (.lf 19877321 20696754)) (.spT (.lf 17775001 17775001) (.lf 19867643 20687077))) (.lf 32082218 32082218))) (.spC (.spT (.spC (.spT (.lf 17760936 17760936) (.lf 19857919 20672157)) (.spT (.lf 17747011 17747011) (.lf 19838583 20643154))) (.lf 32031468 32031468)) (.spT (.spC (.spT (.lf 17733223 17733223) (.lf 19828844 20631032)) (.spT (.lf 17719574 17719574) (.lf 19809537 20611725))) (.lf 31981718 31981718)))) (.spC (.spC (.spT (.spC (.spT (.lf 17706061 17706061) (.lf 19809442 20587105)) (.spT (.lf 17692685 17692685) (.lf 19790153 20567816))) (.lf 31932959 31932959)) (.spT (.spC (.spT (.lf 17679444 17679444) (.lf 19780453 20546100)) (.spT (.lf 17666338 17666338) (.lf 19761192 20526839))) (.lf 31885181 31885181))) (.spC (.spT (.spC (.spT (.lf 17653367 17653367) (.lf 19761145 20502362)) (.spT (.lf 17640529 17640529) (.lf 19741904 20492741))) (.lf 31838375 31838375)) (.spT (.spC (.spT (.lf 17627825 17627825) (.lf 19741857 20470976)) (.spT (.lf 17615252 17615252) (.lf 19722634 20451753))) (.lf 31792532 31792532))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17602812 17602812) (.lf 19714446 20438443)) (.spT (.lf 17590503 17590503) (.lf 19704820 20419191))) (.lf 31747642 31747642)) (.spT (.spC (.spT (.lf 17578325 17578325) (.lf 19694033 20406039)) (.spT (.lf 17566276 17566276) (.lf 19674857 20386863))) (.lf 31703698 31703698))) (.spC (.spT (.spC (.spT (.lf 17554357 17554357) (.lf 19676917 20374220)) (.spT (.lf 17542568 17542568) (.lf 19657664 20345340))) (.lf 31660690 31660690)) (.spT (.spC (.spT (.lf 17530906 17530906) (.lf 19657711 20333324)) (.spT (.lf 17519372 17519372) (.lf 19638477 20314089))) (.lf 31618610 31618610)))) (.spC (.spC (.spT (.spC (.spT (.lf 17507966 17507966) (.lf 19638448 20299387)) (.spT (.lf 17496686 17496686) (.lf 19619233 20289779))) (.lf 31577451 31577451)) (.spT (.spC (.spT (.lf 17485532 17485532) (.lf 19619280 20268169)) (.spT (.lf 17474505 17474505) (.lf 19600083 20258571))) (.lf 31537205 31537205))) (.spC (.spT (.spC (.spT (.lf 17463602 17463602) (.lf 19590526 20224692)) (.spT (.lf 17452824 17452824) (.lf 19590526 20224692))) (.lf 31497863 31497863)) (.spT (.spC (.spT (.lf 17442170 17442170) (.lf 19590582 20212713)) (.spT (.lf 17431639 17431639) (.lf 19571414 20193544))) (.lf 31459419 31459419)))))) = true) ∧
    (evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17421232 17421232) (.lf 19552420 20169175)) (.spT (.lf 17410948 17410948) (.lf 19552420 20150025))) (.lf 31421866 31421866)) (.spT (.spC (.spT (.lf 17400785 17400785) (.lf 19552467 20138054)) (.spT (.lf 17390744 17390744) (.lf 19533335 20118922))) (.lf 31385196 31385196))) (.spC (.spT (.spC (.spT (.lf 17380825 17380825) (.lf 19523835 20116535)) (.spT (.lf 17371026 17371026) (.lf 19533391 20106978))) (.lf 31349403 31349403)) (.spT (.spC (.spT (.lf 17361348 17361348) (.lf 19514301 20082735)) (.spT (.lf 17351790 17351790) (.lf 19504750 20073183))) (.lf 31314479 31314479)))) (.spC (.spC (.spT (.spC (.spT (.lf 17342351 17342351) (.lf 19495221 20051601)) (.spT (.lf 17333031 17333031) (.lf 19485679 20042058))) (.lf 31280420 31280420)) (.spT (.spC (.spT (.lf 17323829 17323829) (.lf 19493152 20027389)) (.spT (.lf 17314746 17314746) (.lf 19474171 20008408))) (.lf 31247217 31247217))) (.spC (.spT (.spC (.spT (.lf 17305781 17305781) (.lf 19466692 19996386)) (.spT (.lf 17296932 17296932) (.lf 19457163 19977329))) (.lf 31214867 31214867)) (.spT (.spC (.spT (.lf 17288201 17288201) (.lf 19464625 19981633)) (.spT (.lf 17279587 17279587) (.lf 19455149 19962680))) (.lf 31183361 31183361))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17271088 17271088) (.lf 19445561 19950321)) (.spT (.lf 17262706 17262706) (.lf 19436089 19931378))) (.lf 31152696 31152696)) (.spT (.spC (.spT (.lf 17254439 17254439) (.lf 19436043 19928817)) (.spT (.lf 17246286 17246286) (.lf 19436043 19909892))) (.lf 31122864 31122864))) (.spC (.spT (.spC (.spT (.lf 17238249 17238249) (.lf 19426567 19895194)) (.spT (.lf 17230326 17230326) (.lf 19407651 19885736))) (.lf 31093862 31093862)) (.spT (.spC (.spT (.lf 17222516 17222516) (.lf 19417081 19873668)) (.spT (.lf 17214821 17214821) (.lf 19407628 19864215))) (.lf 31065683 31065683)))) (.spC (.spC (.spT (.spC (.spT (.lf 17207239 17207239) (.lf 19388703 19840088)) (.spT (.lf 17199769 17199769) (.lf 19398151 19840088))) (.lf 31038323 31038323)) (.spT (.spC (.spT (.lf 17192412 17192412) (.lf 19379240 19818593)) (.spT (.lf 17185168 17185168) (.lf 19379240 19809149))) (.lf 31011777 31011777))) (.spC (.spT (.spC (.spT (.lf 17178035 17178035) (.lf 19369777 19803907)) (.spT (.lf 17171014 17171014) (.lf 19369777 19785028))) (.lf 30986040 30986040)) (.spT (.spC (.spT (.lf 17164105 17164105) (.lf 19360324 19782424)) (.spT (.lf 17157306 17157306) (.lf 19360324 19763555))) (.lf 30961107 30961107)))))) = true) :=
  ⟨c4_B3_sub_112, c4_B3_sub_113, c4_B3_sub_114, c4_B3_sub_115, c4_B3_sub_116, c4_B3_bot_s2_1, c4_B3_sub_118, c4_B3_sub_119⟩

-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B7_P02_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:24:09.696623+00:00
-- url     : https://prove2.me/submissions/966fe635-47a3-43aa-b475-c387b7dc342f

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
import Definitions.hex_ce.hex_48.Def_YuHalf_Cert_Data_C4_B7_Base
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

private theorem c4_B7_sub_67_p0 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 188253642 265279003) (.lf 223115427 314957048)) (.spT (.lf 188805705 262953180) (.lf 223769724 312339858))) (.spC (.spT (.lf 189541790 261016695) (.lf 224642121 310157159)) (.spT (.lf 190469098 259678538) (.lf 225741153 308618514)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_67_p1 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 191581314 258713690) (.lf 227059335 307495969)) (.spT (.lf 192894800 257489681) (.lf 228616059 306606413))) (.spC (.spT (.lf 194314573 257355130) (.lf 230298753 305933773)) (.spT (.lf 195933067 256724834) (.lf 232216969 305708101)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_67 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 188253642 265279003) (.lf 223115427 314957048)) (.spT (.lf 188805705 262953180) (.lf 223769724 312339858))) (.spC (.spT (.lf 189541790 261016695) (.lf 224642121 310157159)) (.spT (.lf 190469098 259678538) (.lf 225741153 308618514)))) (.spC (.spC (.spT (.lf 191581314 258713690) (.lf 227059335 307495969)) (.spT (.lf 192894800 257489681) (.lf 228616059 306606413))) (.spC (.spT (.lf 194314573 257355130) (.lf 230298753 305933773)) (.spT (.lf 195933067 256724834) (.lf 232216969 305708101))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) c4_B7_sub_67_p0 c4_B7_sub_67_p1)

theorem c4_B7_sub_68 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 361245382 512647904) (.lf 428142674 611321411)) (.spT (.lf 363454502 506130506) (.lf 432764431 604178697))) (.spC (.spT (.lf 368079450 501900846) (.lf 438271345 599484701)) (.spT (.lf 374745456 500377573) (.lf 445173256 597759223)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_69 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 692108494 999390180) (.lf 692108494 999390180)) (.lf 820276734 1194846746)) (.spT (.spC (.lf 712666172 985615267) (.lf 712666172 985615267)) (.lf 844641389 1176979332))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_70 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1311619142 1935135362) (.lf 1311619142 1935135362)) (.lf 1736847265 2641852525)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_bot_s1_2 :
    (let xBot := (B.mul (SValPt (B.ofRat 3 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 3 16)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B7_sub_72_p0 :
    evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 15405855 19911182) (.lf 17765311 22964595)) (.spT (.lf 15398348 19878040) (.lf 17756653 22929964))) (.lf 27210450 35183925)) (.spT (.spT (.lf 15360824 19860266) (.lf 17713382 22835561)) (.lf 27183903 35112163))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_72_p1 :
    evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩ ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15360765 19790745) (.lf 17713315 22835221)) (.spT (.lf 15330822 19727622) (.lf 17678786 22766163))) (.lf 27130810 35001523)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_72_p2 :
    evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15300894 19670478) (.lf 17644274 22703088)) (.spT (.lf 15285951 19621747) (.lf 17627043 22651395))) (.lf 27077846 34880100)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_72_p3 :
    evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15263582 19560462) (.lf 17601247 22585676)) (.spT (.lf 15233741 19514759) (.lf 17566836 22534059))) (.lf 27038220 34762074)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_72_p4 :
    evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15219183 19455753) (.lf 17550048 22472168)) (.spT (.lf 15189399 19410140) (.lf 17515704 22420651))) (.lf 26985949 34642199)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_72_p5 :
    evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩ ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15174624 19356862) (.lf 17498666 22364445)) (.spT (.lf 15144899 19311337) (.lf 17464388 22313029))) (.lf 26933294 34510730)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_72_p6 :
    evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15122718 19261219) (.lf 17438810 22258514)) (.spT (.lf 15039823 19127652) (.lf 17421696 22190060))) (.lf 26893847 34404123)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_72_p7 :
    evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14948915 19019349) (.lf 17395101 22145031)) (.spT (.lf 14927006 19040793) (.lf 17369608 22094044))) (.lf 26927957 34283936)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_72_p8 :
    evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14912029 18994687) (.lf 17352179 22044874)) (.spT (.lf 14890142 18948227) (.lf 17326711 21993938))) (.lf 26900937 34190183)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_72_p9 :
    evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩ ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14866848 18907542) (.lf 17299605 21948488)) (.spT (.lf 14845113 18852973) (.lf 17274313 21889474))) (.lf 26934777 34156681)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_72_p10 :
    evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14830619 18809254) (.lf 17257448 21842789)) (.spT (.lf 14808905 18754738) (.lf 17232181 21783833))) (.lf 26908480 34064330)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_72_p11 :
    evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14787223 18654455) (.lf 17206951 21746329)) (.spT (.lf 14772768 18607017) (.lf 17190131 21695869))) (.lf 26869082 33958386)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_72_p12 :
    evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14758454 18564490) (.lf 17173474 21650349)) (.spT (.lf 14736804 18527028) (.lf 17148281 21608360))) (.lf 26829921 33853005)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_72_p13 :
    evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩ ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14720552 18475717) (.lf 17129369 21553650)) (.spT (.lf 14639358 18436978) (.lf 17112674 21511912))) (.lf 26889655 33847048)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_72_p14 :
    evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14617927 18395569) (.lf 17087623 21466001)) (.spT (.lf 14603666 18348552) (.lf 17070952 21415989))) (.lf 26850292 33752168)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_72_p15 :
    evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14589412 18313453) (.lf 17054289 21377896)) (.spT (.lf 14575164 18266482) (.lf 17037635 21327932))) (.lf 26824083 33660397)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_72 :
    evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15405855 19911182) (.lf 17765311 22964595)) (.spT (.lf 15398348 19878040) (.lf 17756653 22929964))) (.lf 27210450 35183925)) (.spT (.spT (.lf 15360824 19860266) (.lf 17713382 22835561)) (.lf 27183903 35112163))) (.spT (.spC (.spT (.lf 15360765 19790745) (.lf 17713315 22835221)) (.spT (.lf 15330822 19727622) (.lf 17678786 22766163))) (.lf 27130810 35001523))) (.spC (.spT (.spC (.spT (.lf 15300894 19670478) (.lf 17644274 22703088)) (.spT (.lf 15285951 19621747) (.lf 17627043 22651395))) (.lf 27077846 34880100)) (.spT (.spC (.spT (.lf 15263582 19560462) (.lf 17601247 22585676)) (.spT (.lf 15233741 19514759) (.lf 17566836 22534059))) (.lf 27038220 34762074)))) (.spC (.spC (.spT (.spC (.spT (.lf 15219183 19455753) (.lf 17550048 22472168)) (.spT (.lf 15189399 19410140) (.lf 17515704 22420651))) (.lf 26985949 34642199)) (.spT (.spC (.spT (.lf 15174624 19356862) (.lf 17498666 22364445)) (.spT (.lf 15144899 19311337) (.lf 17464388 22313029))) (.lf 26933294 34510730))) (.spC (.spT (.spC (.spT (.lf 15122718 19261219) (.lf 17438810 22258514)) (.spT (.lf 15039823 19127652) (.lf 17421696 22190060))) (.lf 26893847 34404123)) (.spT (.spC (.spT (.lf 14948915 19019349) (.lf 17395101 22145031)) (.spT (.lf 14927006 19040793) (.lf 17369608 22094044))) (.lf 26927957 34283936))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14912029 18994687) (.lf 17352179 22044874)) (.spT (.lf 14890142 18948227) (.lf 17326711 21993938))) (.lf 26900937 34190183)) (.spT (.spC (.spT (.lf 14866848 18907542) (.lf 17299605 21948488)) (.spT (.lf 14845113 18852973) (.lf 17274313 21889474))) (.lf 26934777 34156681))) (.spC (.spT (.spC (.spT (.lf 14830619 18809254) (.lf 17257448 21842789)) (.spT (.lf 14808905 18754738) (.lf 17232181 21783833))) (.lf 26908480 34064330)) (.spT (.spC (.spT (.lf 14787223 18654455) (.lf 17206951 21746329)) (.spT (.lf 14772768 18607017) (.lf 17190131 21695869))) (.lf 26869082 33958386)))) (.spC (.spC (.spT (.spC (.spT (.lf 14758454 18564490) (.lf 17173474 21650349)) (.spT (.lf 14736804 18527028) (.lf 17148281 21608360))) (.lf 26829921 33853005)) (.spT (.spC (.spT (.lf 14720552 18475717) (.lf 17129369 21553650)) (.spT (.lf 14639358 18436978) (.lf 17112674 21511912))) (.lf 26889655 33847048))) (.spC (.spT (.spC (.spT (.lf 14617927 18395569) (.lf 17087623 21466001)) (.spT (.lf 14603666 18348552) (.lf 17070952 21415989))) (.lf 26850292 33752168)) (.spT (.spC (.spT (.lf 14589412 18313453) (.lf 17054289 21377896)) (.spT (.lf 14575164 18266482) (.lf 17037635 21327932))) (.lf 26824083 33660397)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩) (by decide +kernel) c4_B7_sub_72_p0 c4_B7_sub_72_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩) (by decide +kernel) c4_B7_sub_72_p2 c4_B7_sub_72_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩) (by decide +kernel) c4_B7_sub_72_p4 c4_B7_sub_72_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩) (by decide +kernel) c4_B7_sub_72_p6 c4_B7_sub_72_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩) (by decide +kernel) c4_B7_sub_72_p8 c4_B7_sub_72_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩) (by decide +kernel) c4_B7_sub_72_p10 c4_B7_sub_72_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩) (by decide +kernel) c4_B7_sub_72_p12 c4_B7_sub_72_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩) (by decide +kernel) c4_B7_sub_72_p14 c4_B7_sub_72_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 188253642 265279003) (.lf 223115427 314957048)) (.spT (.lf 188805705 262953180) (.lf 223769724 312339858))) (.spC (.spT (.lf 189541790 261016695) (.lf 224642121 310157159)) (.spT (.lf 190469098 259678538) (.lf 225741153 308618514)))) (.spC (.spC (.spT (.lf 191581314 258713690) (.lf 227059335 307495969)) (.spT (.lf 192894800 257489681) (.lf 228616059 306606413))) (.spC (.spT (.lf 194314573 257355130) (.lf 230298753 305933773)) (.spT (.lf 195933067 256724834) (.lf 232216969 305708101))))) = true) ∧
    (evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 361245382 512647904) (.lf 428142674 611321411)) (.spT (.lf 363454502 506130506) (.lf 432764431 604178697))) (.spC (.spT (.lf 368079450 501900846) (.lf 438271345 599484701)) (.spT (.lf 374745456 500377573) (.lf 445173256 597759223)))) = true) ∧
    (evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 692108494 999390180) (.lf 692108494 999390180)) (.lf 820276734 1194846746)) (.spT (.spC (.lf 712666172 985615267) (.lf 712666172 985615267)) (.lf 844641389 1176979332))) = true) ∧
    (evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1311619142 1935135362) (.lf 1311619142 1935135362)) (.lf 1736847265 2641852525)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 3 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 3 16)) (B.ofRat 1 16)))) = true) ∧
    (evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15405855 19911182) (.lf 17765311 22964595)) (.spT (.lf 15398348 19878040) (.lf 17756653 22929964))) (.lf 27210450 35183925)) (.spT (.spT (.lf 15360824 19860266) (.lf 17713382 22835561)) (.lf 27183903 35112163))) (.spT (.spC (.spT (.lf 15360765 19790745) (.lf 17713315 22835221)) (.spT (.lf 15330822 19727622) (.lf 17678786 22766163))) (.lf 27130810 35001523))) (.spC (.spT (.spC (.spT (.lf 15300894 19670478) (.lf 17644274 22703088)) (.spT (.lf 15285951 19621747) (.lf 17627043 22651395))) (.lf 27077846 34880100)) (.spT (.spC (.spT (.lf 15263582 19560462) (.lf 17601247 22585676)) (.spT (.lf 15233741 19514759) (.lf 17566836 22534059))) (.lf 27038220 34762074)))) (.spC (.spC (.spT (.spC (.spT (.lf 15219183 19455753) (.lf 17550048 22472168)) (.spT (.lf 15189399 19410140) (.lf 17515704 22420651))) (.lf 26985949 34642199)) (.spT (.spC (.spT (.lf 15174624 19356862) (.lf 17498666 22364445)) (.spT (.lf 15144899 19311337) (.lf 17464388 22313029))) (.lf 26933294 34510730))) (.spC (.spT (.spC (.spT (.lf 15122718 19261219) (.lf 17438810 22258514)) (.spT (.lf 15039823 19127652) (.lf 17421696 22190060))) (.lf 26893847 34404123)) (.spT (.spC (.spT (.lf 14948915 19019349) (.lf 17395101 22145031)) (.spT (.lf 14927006 19040793) (.lf 17369608 22094044))) (.lf 26927957 34283936))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14912029 18994687) (.lf 17352179 22044874)) (.spT (.lf 14890142 18948227) (.lf 17326711 21993938))) (.lf 26900937 34190183)) (.spT (.spC (.spT (.lf 14866848 18907542) (.lf 17299605 21948488)) (.spT (.lf 14845113 18852973) (.lf 17274313 21889474))) (.lf 26934777 34156681))) (.spC (.spT (.spC (.spT (.lf 14830619 18809254) (.lf 17257448 21842789)) (.spT (.lf 14808905 18754738) (.lf 17232181 21783833))) (.lf 26908480 34064330)) (.spT (.spC (.spT (.lf 14787223 18654455) (.lf 17206951 21746329)) (.spT (.lf 14772768 18607017) (.lf 17190131 21695869))) (.lf 26869082 33958386)))) (.spC (.spC (.spT (.spC (.spT (.lf 14758454 18564490) (.lf 17173474 21650349)) (.spT (.lf 14736804 18527028) (.lf 17148281 21608360))) (.lf 26829921 33853005)) (.spT (.spC (.spT (.lf 14720552 18475717) (.lf 17129369 21553650)) (.spT (.lf 14639358 18436978) (.lf 17112674 21511912))) (.lf 26889655 33847048))) (.spC (.spT (.spC (.spT (.lf 14617927 18395569) (.lf 17087623 21466001)) (.spT (.lf 14603666 18348552) (.lf 17070952 21415989))) (.lf 26850292 33752168)) (.spT (.spC (.spT (.lf 14589412 18313453) (.lf 17054289 21377896)) (.spT (.lf 14575164 18266482) (.lf 17037635 21327932))) (.lf 26824083 33660397)))))) = true) :=
  ⟨c4_B7_sub_67, c4_B7_sub_68, c4_B7_sub_69, c4_B7_sub_70, c4_B7_bot_s1_2, c4_B7_sub_72⟩

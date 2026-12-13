-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0c_P01_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:32:18.466394+00:00
-- url     : https://prove2.me/submissions/118627c7-d286-4669-a2f7-e2efdbb3bd1e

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
import Definitions.hex_a5.hex_b7.Def_YuHalf_Cert_Data_C4_B0c_Base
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

theorem c4_B0c_sub_33 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 1061458163 1513068244) (.lf 1061458163 1513068244)) (.lf 1166237295 1722626508)) (.spT (.lf 1095088520 1544614747) (.lf 1203187387 1756112529))) (.spC (.lf 1583769103 2692238038) (.lf 1583769103 2692238038))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_bot_s0_3 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 64)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 64)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B0c_sub_35_p0 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208923698954754658805728935936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spC (.spT (.lf 16260286 16260286) (.lf 18173781 18784535)) (.spT (.lf 16213099 16213099) (.lf 18138320 18749074))) (.spT (.lf 16142999 16142999) (.lf 18076535 18678454))) (.lf 27322498 27322498)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_35_p1 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423208923698954754658805728935936, 0, true⟩ ⟨6277101735386680763835789423208943041767868492872524234752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16050778 16050778) (.lf 17979693 18574401)) (.spT (.lf 15959952 15959952) (.lf 17900797 18486738))) (.lf 26668635 27611952)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_35_p2 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423208943041767868492872524234752, 0, true⟩ ⟨6277101735386680763835789423208962384580982326939319533568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15870490 15870490) (.lf 17805172 18398875)) (.spT (.lf 15782361 15782361) (.lf 17727231 18312274))) (.lf 26474063 27491688)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_35_p3 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423208962384580982326939319533568, 0, true⟩ ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15695535 15695535) (.lf 17640866 18224912)) (.spT (.lf 15609984 15609984) (.lf 17563456 18138901))) (.spC (.lf 26379631 27298784) (.lf 26379631 27298784))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_35_p4 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423209001070207209995072910131200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15525680 15525680) (.lf 17477966 18061036)) (.spT (.lf 15442595 15442595) (.lf 17401457 17967526))) (.spC (.lf 26285623 27193063) (.lf 26285623 27193063))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_35_p5 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209001070207209995072910131200, 0, true⟩ ⟨6277101735386680763835789423209020413020323829139705430016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15360703 15360703) (.lf 17325180 17898671)) (.spT (.lf 15279979 15279979) (.lf 17240749 17814240))) (.spC (.lf 26106635 27002287) (.lf 26106635 27002287))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_35_p6 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209020413020323829139705430016, 0, true⟩ ⟨6277101735386680763835789423209039755833437663206500728832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15200397 15200397) (.lf 17173712 17729374)) (.spT (.lf 15121934 15121934) (.lf 17089856 17653903))) (.spC (.lf 25928937 26812953) (.lf 25928937 26812953))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_35_p7 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209039755833437663206500728832, 0, true⟩ ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15044566 15044566) (.lf 17031687 17580029)) (.spT (.lf 14968270 14968270) (.lf 16948362 17496704))) (.spC (.lf 25764830 26647780) (.lf 25764830 26647780))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_35 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 16260286 16260286) (.lf 18173781 18784535)) (.spT (.lf 16213099 16213099) (.lf 18138320 18749074))) (.spT (.lf 16142999 16142999) (.lf 18076535 18678454))) (.lf 27322498 27322498)) (.spT (.spC (.spT (.lf 16050778 16050778) (.lf 17979693 18574401)) (.spT (.lf 15959952 15959952) (.lf 17900797 18486738))) (.lf 26668635 27611952))) (.spC (.spT (.spC (.spT (.lf 15870490 15870490) (.lf 17805172 18398875)) (.spT (.lf 15782361 15782361) (.lf 17727231 18312274))) (.lf 26474063 27491688)) (.spT (.spC (.spT (.lf 15695535 15695535) (.lf 17640866 18224912)) (.spT (.lf 15609984 15609984) (.lf 17563456 18138901))) (.spC (.lf 26379631 27298784) (.lf 26379631 27298784))))) (.spC (.spC (.spT (.spC (.spT (.lf 15525680 15525680) (.lf 17477966 18061036)) (.spT (.lf 15442595 15442595) (.lf 17401457 17967526))) (.spC (.lf 26285623 27193063) (.lf 26285623 27193063))) (.spT (.spC (.spT (.lf 15360703 15360703) (.lf 17325180 17898671)) (.spT (.lf 15279979 15279979) (.lf 17240749 17814240))) (.spC (.lf 26106635 27002287) (.lf 26106635 27002287)))) (.spC (.spT (.spC (.spT (.lf 15200397 15200397) (.lf 17173712 17729374)) (.spT (.lf 15121934 15121934) (.lf 17089856 17653903))) (.spC (.lf 25928937 26812953) (.lf 25928937 26812953))) (.spT (.spC (.spT (.lf 15044566 15044566) (.lf 17031687 17580029)) (.spT (.lf 14968270 14968270) (.lf 16948362 17496704))) (.spC (.lf 25764830 26647780) (.lf 25764830 26647780)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208943041767868492872524234752, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208923698954754658805728935936, 0, true⟩) (by decide +kernel) c4_B0c_sub_35_p0 c4_B0c_sub_35_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208962384580982326939319533568, 0, true⟩) (by decide +kernel) c4_B0c_sub_35_p2 c4_B0c_sub_35_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209020413020323829139705430016, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209001070207209995072910131200, 0, true⟩) (by decide +kernel) c4_B0c_sub_35_p4 c4_B0c_sub_35_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209039755833437663206500728832, 0, true⟩) (by decide +kernel) c4_B0c_sub_35_p6 c4_B0c_sub_35_p7)))

private theorem c4_B0c_sub_36_p0 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423209078441459665331340091326464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14893025 14893025) (.lf 16891031 17440582)) (.spT (.lf 14818808 14818808) (.lf 16809036 17350387))) (.spC (.lf 25770878 26652956) (.lf 25682794 26564872))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_36_p1 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209078441459665331340091326464, 0, true⟩ ⟨6277101735386680763835789423209097784272779165406886625280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14745598 14745598) (.lf 16727136 17273239)) (.spT (.lf 14673376 14673376) (.lf 16678227 17208026))) (.spC (.lf 25620318 26480702) (.spT (.lf 23730520 23730520) (.lf 25545259 26430663)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_36_p2 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209097784272779165406886625280, 0, true⟩ ⟨6277101735386680763835789423209117127085892999473681924096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14602120 14602120) (.lf 19134651 19134651)) (.spT (.lf 14531813 14531813) (.lf 19068290 19068290))) (.spC (.lf 25445930 26315420) (.spT (.lf 23604768 23604768) (.lf 25433506 26302995)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_36_p3 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209117127085892999473681924096, 0, true⟩ ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14462435 14462435) (.lf 19002847 19002847)) (.spT (.lf 14393967 14393967) (.lf 18938304 18938304))) (.spC (.spT (.lf 23543260 23543260) (.lf 25383867 26241728)) (.spT (.lf 23482640 23482640) (.lf 25322046 26179907)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_36_p4 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423209155812712120667607272521728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14326393 14326393) (.lf 18874642 18874642)) (.spT (.lf 14259694 14259694) (.lf 18811845 18811845))) (.spC (.spT (.lf 23422891 23422891) (.lf 25267443 26124926)) (.spT (.lf 23363995 23363995) (.lf 25205845 26063328)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_36_p5 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209155812712120667607272521728, 0, true⟩ ⟨6277101735386680763835789423209175155525234501674067820544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14193854 14193854) (.lf 18749895 18749895)) (.spT (.lf 14128856 14128856) (.lf 18688776 18688776))) (.spC (.spT (.lf 23305936 23305936) (.lf 25156567 26017536)) (.spT (.lf 23248696 23248696) (.lf 25107529 25956239)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_36_p6 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209175155525234501674067820544, 0, true⟩ ⟨6277101735386680763835789423209194498338348335740863119360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14064685 14064685) (.lf 18628473 18628473)) (.spT (.lf 14001323 14001323) (.lf 18568970 18568970))) (.spC (.spT (.lf 23192262 23192262) (.lf 25053783 25901441)) (.spT (.lf 23136616 23136616) (.lf 24992646 25840305)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_36_p7 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209194498338348335740863119360, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13938757 13938757) (.lf 18510251 18510251)) (.spT (.lf 13876972 13876972) (.lf 18452301 18452301))) (.spC (.spT (.lf 23081744 23081744) (.lf 24943802 25780522)) (.spT (.lf 23027631 23027631) (.lf 24895155 25731875)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_36 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14893025 14893025) (.lf 16891031 17440582)) (.spT (.lf 14818808 14818808) (.lf 16809036 17350387))) (.spC (.lf 25770878 26652956) (.lf 25682794 26564872))) (.spT (.spC (.spT (.lf 14745598 14745598) (.lf 16727136 17273239)) (.spT (.lf 14673376 14673376) (.lf 16678227 17208026))) (.spC (.lf 25620318 26480702) (.spT (.lf 23730520 23730520) (.lf 25545259 26430663))))) (.spC (.spT (.spC (.spT (.lf 14602120 14602120) (.lf 19134651 19134651)) (.spT (.lf 14531813 14531813) (.lf 19068290 19068290))) (.spC (.lf 25445930 26315420) (.spT (.lf 23604768 23604768) (.lf 25433506 26302995)))) (.spT (.spC (.spT (.lf 14462435 14462435) (.lf 19002847 19002847)) (.spT (.lf 14393967 14393967) (.lf 18938304 18938304))) (.spC (.spT (.lf 23543260 23543260) (.lf 25383867 26241728)) (.spT (.lf 23482640 23482640) (.lf 25322046 26179907)))))) (.spC (.spC (.spT (.spC (.spT (.lf 14326393 14326393) (.lf 18874642 18874642)) (.spT (.lf 14259694 14259694) (.lf 18811845 18811845))) (.spC (.spT (.lf 23422891 23422891) (.lf 25267443 26124926)) (.spT (.lf 23363995 23363995) (.lf 25205845 26063328)))) (.spT (.spC (.spT (.lf 14193854 14193854) (.lf 18749895 18749895)) (.spT (.lf 14128856 14128856) (.lf 18688776 18688776))) (.spC (.spT (.lf 23305936 23305936) (.lf 25156567 26017536)) (.spT (.lf 23248696 23248696) (.lf 25107529 25956239))))) (.spC (.spT (.spC (.spT (.lf 14064685 14064685) (.lf 18628473 18628473)) (.spT (.lf 14001323 14001323) (.lf 18568970 18568970))) (.spC (.spT (.lf 23192262 23192262) (.lf 25053783 25901441)) (.spT (.lf 23136616 23136616) (.lf 24992646 25840305)))) (.spT (.spC (.spT (.lf 13938757 13938757) (.lf 18510251 18510251)) (.spT (.lf 13876972 13876972) (.lf 18452301 18452301))) (.spC (.spT (.lf 23081744 23081744) (.lf 24943802 25780522)) (.spT (.lf 23027631 23027631) (.lf 24895155 25731875))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209097784272779165406886625280, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209078441459665331340091326464, 0, true⟩) (by decide +kernel) c4_B0c_sub_36_p0 c4_B0c_sub_36_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209117127085892999473681924096, 0, true⟩) (by decide +kernel) c4_B0c_sub_36_p2 c4_B0c_sub_36_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209175155525234501674067820544, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209155812712120667607272521728, 0, true⟩) (by decide +kernel) c4_B0c_sub_36_p4 c4_B0c_sub_36_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209194498338348335740863119360, 0, true⟩) (by decide +kernel) c4_B0c_sub_36_p6 c4_B0c_sub_36_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 1061458163 1513068244) (.lf 1061458163 1513068244)) (.lf 1166237295 1722626508)) (.spT (.lf 1095088520 1544614747) (.lf 1203187387 1756112529))) (.spC (.lf 1583769103 2692238038) (.lf 1583769103 2692238038))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 64)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 64)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 16260286 16260286) (.lf 18173781 18784535)) (.spT (.lf 16213099 16213099) (.lf 18138320 18749074))) (.spT (.lf 16142999 16142999) (.lf 18076535 18678454))) (.lf 27322498 27322498)) (.spT (.spC (.spT (.lf 16050778 16050778) (.lf 17979693 18574401)) (.spT (.lf 15959952 15959952) (.lf 17900797 18486738))) (.lf 26668635 27611952))) (.spC (.spT (.spC (.spT (.lf 15870490 15870490) (.lf 17805172 18398875)) (.spT (.lf 15782361 15782361) (.lf 17727231 18312274))) (.lf 26474063 27491688)) (.spT (.spC (.spT (.lf 15695535 15695535) (.lf 17640866 18224912)) (.spT (.lf 15609984 15609984) (.lf 17563456 18138901))) (.spC (.lf 26379631 27298784) (.lf 26379631 27298784))))) (.spC (.spC (.spT (.spC (.spT (.lf 15525680 15525680) (.lf 17477966 18061036)) (.spT (.lf 15442595 15442595) (.lf 17401457 17967526))) (.spC (.lf 26285623 27193063) (.lf 26285623 27193063))) (.spT (.spC (.spT (.lf 15360703 15360703) (.lf 17325180 17898671)) (.spT (.lf 15279979 15279979) (.lf 17240749 17814240))) (.spC (.lf 26106635 27002287) (.lf 26106635 27002287)))) (.spC (.spT (.spC (.spT (.lf 15200397 15200397) (.lf 17173712 17729374)) (.spT (.lf 15121934 15121934) (.lf 17089856 17653903))) (.spC (.lf 25928937 26812953) (.lf 25928937 26812953))) (.spT (.spC (.spT (.lf 15044566 15044566) (.lf 17031687 17580029)) (.spT (.lf 14968270 14968270) (.lf 16948362 17496704))) (.spC (.lf 25764830 26647780) (.lf 25764830 26647780)))))) = true) ∧
    (evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14893025 14893025) (.lf 16891031 17440582)) (.spT (.lf 14818808 14818808) (.lf 16809036 17350387))) (.spC (.lf 25770878 26652956) (.lf 25682794 26564872))) (.spT (.spC (.spT (.lf 14745598 14745598) (.lf 16727136 17273239)) (.spT (.lf 14673376 14673376) (.lf 16678227 17208026))) (.spC (.lf 25620318 26480702) (.spT (.lf 23730520 23730520) (.lf 25545259 26430663))))) (.spC (.spT (.spC (.spT (.lf 14602120 14602120) (.lf 19134651 19134651)) (.spT (.lf 14531813 14531813) (.lf 19068290 19068290))) (.spC (.lf 25445930 26315420) (.spT (.lf 23604768 23604768) (.lf 25433506 26302995)))) (.spT (.spC (.spT (.lf 14462435 14462435) (.lf 19002847 19002847)) (.spT (.lf 14393967 14393967) (.lf 18938304 18938304))) (.spC (.spT (.lf 23543260 23543260) (.lf 25383867 26241728)) (.spT (.lf 23482640 23482640) (.lf 25322046 26179907)))))) (.spC (.spC (.spT (.spC (.spT (.lf 14326393 14326393) (.lf 18874642 18874642)) (.spT (.lf 14259694 14259694) (.lf 18811845 18811845))) (.spC (.spT (.lf 23422891 23422891) (.lf 25267443 26124926)) (.spT (.lf 23363995 23363995) (.lf 25205845 26063328)))) (.spT (.spC (.spT (.lf 14193854 14193854) (.lf 18749895 18749895)) (.spT (.lf 14128856 14128856) (.lf 18688776 18688776))) (.spC (.spT (.lf 23305936 23305936) (.lf 25156567 26017536)) (.spT (.lf 23248696 23248696) (.lf 25107529 25956239))))) (.spC (.spT (.spC (.spT (.lf 14064685 14064685) (.lf 18628473 18628473)) (.spT (.lf 14001323 14001323) (.lf 18568970 18568970))) (.spC (.spT (.lf 23192262 23192262) (.lf 25053783 25901441)) (.spT (.lf 23136616 23136616) (.lf 24992646 25840305)))) (.spT (.spC (.spT (.lf 13938757 13938757) (.lf 18510251 18510251)) (.spT (.lf 13876972 13876972) (.lf 18452301 18452301))) (.spC (.spT (.lf 23081744 23081744) (.lf 24943802 25780522)) (.spT (.lf 23027631 23027631) (.lf 24895155 25731875))))))) = true) :=
  ⟨c4_B0c_sub_33, c4_B0c_bot_s0_3, c4_B0c_sub_35, c4_B0c_sub_36⟩

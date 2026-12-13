-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2b_P05_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:05:12.50965+00:00
-- url     : https://prove2.me/submissions/1516c982-7d3f-4883-9bc8-dac627e7f4bf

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
import Definitions.hex_d1.hex_bf.Def_YuHalf_Cert_Data_C4_B2b_Base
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

theorem c4_B2b_sub_113 :
    evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 761083988 860259527) (.lf 839816814 953754758)) (.spT (.lf 796403754 883259282) (.lf 875018717 975546412))) (.spC (.lf 1162798324 1337267782) (.lf 1162798324 1337267782))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_114 :
    evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1446368919 1698558332) (.lf 1718335724 2044697902)) (.spT (.lf 1956453847 2380577748) (.spC (.lf 2179238446 2696526816) (.lf 2179238446 2696526816)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_bot_s2_0 :
    (let xBot := (B.mul (SValPt (B.ofRat 5 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 5 16)) (B.ofRat 3 8)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B2b_sub_116_p0 :
    evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17769911 17769911) (.lf 19981377 21088983)) (.spT (.lf 17746135 17746135) (.lf 19981377 21050033))) (.lf 31625869 33461329)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_116_p1 :
    evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩ ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17722557 17722557) (.lf 19942389 21025473)) (.spT (.lf 17699175 17699175) (.lf 19922952 21006036))) (.lf 31564160 33172633)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_116_p2 :
    evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩ ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17675988 17675988) (.lf 19893768 20959147)) (.spT (.lf 17652994 17652994) (.lf 19893768 20939757))) (.lf 31487204 33270587)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_116_p3 :
    evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17630192 17630192) (.lf 19854932 20915224)) (.spT (.lf 17607581 17607581) (.lf 19835580 20876520))) (.lf 31425736 32983115)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_116_p4 :
    evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17585158 17585158) (.lf 19806669 20842869)) (.spT (.lf 17562923 17562923) (.lf 19787364 20823565))) (.lf 31349347 33081103)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_116_p5 :
    evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩ ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17540874 17540874) (.lf 19768022 20785533)) (.spT (.lf 17519009 17519009) (.lf 19748755 20766266))) (.lf 31288178 32819867)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_116_p6 :
    evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩ ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17497329 17497329) (.lf 19739074 20732490)) (.spT (.lf 17475830 17475830) (.lf 19700634 20713270))) (.lf 31211939 32718280)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_116_p7 :
    evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17454513 17454513) (.lf 19671780 20672728)) (.spT (.lf 17433375 17433375) (.lf 19671780 20653555))) (.lf 31135849 32629299)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_116_p8 :
    evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17412415 17412415) (.lf 19633391 20622696)) (.spT (.lf 17391632 17391632) (.lf 19614255 20584424))) (.lf 31075088 32654899)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_116_p9 :
    evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩ ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17371026 17371026) (.lf 19614180 20563703)) (.spT (.lf 17350593 17350593) (.lf 19575983 20544605))) (.lf 31014454 32457837)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_116_p10 :
    evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩ ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17330335 17330335) (.lf 19556848 20501365)) (.spT (.lf 17310248 17310248) (.lf 19537786 20482304))) (.lf 30953938 32372291)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_116_p11 :
    evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17290333 17290333) (.lf 19518688 20457500)) (.spT (.lf 17270587 17270587) (.lf 19499664 20428964))) (.lf 30893540 32409895)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_116_p12 :
    evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17251010 17251010) (.lf 19480602 20411538)) (.spT (.lf 17231601 17231601) (.lf 19461615 20373564))) (.lf 30833259 32213936)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_116_p13 :
    evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩ ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17212358 17212358) (.lf 19442591 20351817)) (.spT (.lf 17193281 17193281) (.lf 19423641 20332867))) (.lf 30773096 32153390)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_116_p14 :
    evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩ ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17174368 17174368) (.lf 19404654 20299862)) (.spT (.lf 17155618 17155618) (.lf 19385741 20280949))) (.lf 30713051 32154059)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_116_p15 :
    evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17137030 17137030) (.lf 19366791 20259251)) (.spT (.lf 17118604 17118604) (.lf 19347915 20221499))) (.lf 30653123 31995937)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_116 :
    evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17769911 17769911) (.lf 19981377 21088983)) (.spT (.lf 17746135 17746135) (.lf 19981377 21050033))) (.lf 31625869 33461329)) (.spT (.spC (.spT (.lf 17722557 17722557) (.lf 19942389 21025473)) (.spT (.lf 17699175 17699175) (.lf 19922952 21006036))) (.lf 31564160 33172633))) (.spC (.spT (.spC (.spT (.lf 17675988 17675988) (.lf 19893768 20959147)) (.spT (.lf 17652994 17652994) (.lf 19893768 20939757))) (.lf 31487204 33270587)) (.spT (.spC (.spT (.lf 17630192 17630192) (.lf 19854932 20915224)) (.spT (.lf 17607581 17607581) (.lf 19835580 20876520))) (.lf 31425736 32983115)))) (.spC (.spC (.spT (.spC (.spT (.lf 17585158 17585158) (.lf 19806669 20842869)) (.spT (.lf 17562923 17562923) (.lf 19787364 20823565))) (.lf 31349347 33081103)) (.spT (.spC (.spT (.lf 17540874 17540874) (.lf 19768022 20785533)) (.spT (.lf 17519009 17519009) (.lf 19748755 20766266))) (.lf 31288178 32819867))) (.spC (.spT (.spC (.spT (.lf 17497329 17497329) (.lf 19739074 20732490)) (.spT (.lf 17475830 17475830) (.lf 19700634 20713270))) (.lf 31211939 32718280)) (.spT (.spC (.spT (.lf 17454513 17454513) (.lf 19671780 20672728)) (.spT (.lf 17433375 17433375) (.lf 19671780 20653555))) (.lf 31135849 32629299))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17412415 17412415) (.lf 19633391 20622696)) (.spT (.lf 17391632 17391632) (.lf 19614255 20584424))) (.lf 31075088 32654899)) (.spT (.spC (.spT (.lf 17371026 17371026) (.lf 19614180 20563703)) (.spT (.lf 17350593 17350593) (.lf 19575983 20544605))) (.lf 31014454 32457837))) (.spC (.spT (.spC (.spT (.lf 17330335 17330335) (.lf 19556848 20501365)) (.spT (.lf 17310248 17310248) (.lf 19537786 20482304))) (.lf 30953938 32372291)) (.spT (.spC (.spT (.lf 17290333 17290333) (.lf 19518688 20457500)) (.spT (.lf 17270587 17270587) (.lf 19499664 20428964))) (.lf 30893540 32409895)))) (.spC (.spC (.spT (.spC (.spT (.lf 17251010 17251010) (.lf 19480602 20411538)) (.spT (.lf 17231601 17231601) (.lf 19461615 20373564))) (.lf 30833259 32213936)) (.spT (.spC (.spT (.lf 17212358 17212358) (.lf 19442591 20351817)) (.spT (.lf 17193281 17193281) (.lf 19423641 20332867))) (.lf 30773096 32153390))) (.spC (.spT (.spC (.spT (.lf 17174368 17174368) (.lf 19404654 20299862)) (.spT (.lf 17155618 17155618) (.lf 19385741 20280949))) (.lf 30713051 32154059)) (.spT (.spC (.spT (.lf 17137030 17137030) (.lf 19366791 20259251)) (.spT (.lf 17118604 17118604) (.lf 19347915 20221499))) (.lf 30653123 31995937)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩) (by decide +kernel) c4_B2b_sub_116_p0 c4_B2b_sub_116_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩) (by decide +kernel) c4_B2b_sub_116_p2 c4_B2b_sub_116_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩) (by decide +kernel) c4_B2b_sub_116_p4 c4_B2b_sub_116_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩) (by decide +kernel) c4_B2b_sub_116_p6 c4_B2b_sub_116_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩) (by decide +kernel) c4_B2b_sub_116_p8 c4_B2b_sub_116_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩) (by decide +kernel) c4_B2b_sub_116_p10 c4_B2b_sub_116_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩) (by decide +kernel) c4_B2b_sub_116_p12 c4_B2b_sub_116_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩) (by decide +kernel) c4_B2b_sub_116_p14 c4_B2b_sub_116_p15))))

private theorem c4_B2b_sub_117_p0 :
    evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17100337 17100337) (.lf 19329778 20200801)) (.spT (.lf 17082229 17082229) (.lf 19310938 20181961))) (.lf 30594539 31911822)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_117_p1 :
    evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩ ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17064280 17064280) (.lf 19301491 20148547)) (.spT (.lf 17046487 17046487) (.lf 19282678 20129734))) (.lf 30452475 31842429)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_117_p2 :
    evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩ ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17028850 17028850) (.lf 19263811 20099261)) (.spT (.lf 17011369 17011369) (.lf 19245035 20080485))) (.lf 30490129 31770315)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_117_p3 :
    evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16994041 16994041) (.lf 19226241 20050059)) (.spT (.lf 16976867 16976867) (.lf 19207502 20031320))) (.lf 30430665 31698352)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_117_p4 :
    evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16959845 16959845) (.lf 19198228 20016989)) (.spT (.lf 16942974 16942974) (.lf 19179517 19998277))) (.lf 30386327 31629598)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_117_p5 :
    evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩ ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16926254 16926254) (.lf 19160768 19967895)) (.spT (.lf 16909682 16909682) (.lf 19142093 19949220))) (.lf 30327037 31557845)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_117_p6 :
    evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩ ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16893260 16893260) (.lf 19132673 19925316)) (.spT (.lf 16876985 16876985) (.lf 19114026 19897344))) (.lf 30282569 31488948)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_117_p7 :
    evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16860857 16860857) (.lf 19104674 19885597)) (.spT (.lf 16844875 16844875) (.lf 19086054 19857666))) (.lf 30238253 31432307)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_117_p8 :
    evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16829038 16829038) (.lf 19067390 19836804)) (.spT (.lf 16813345 16813345) (.lf 19058098 19818220))) (.lf 30179241 31360980)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_117_p9 :
    evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩ ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16797795 16797795) (.lf 19039487 19797221)) (.spT (.lf 16782388 16782388) (.lf 19020930 19769385))) (.lf 30135076 31304532)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_117_p10 :
    evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩ ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16767123 16767123) (.lf 19011583 19748349)) (.spT (.lf 16751999 16751999) (.lf 18993053 19729819))) (.lf 30090911 31248060)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_117_p11 :
    evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16737015 16737015) (.lf 18983761 19715430)) (.spT (.lf 16722171 16722171) (.lf 18965259 19687676))) (.lf 30046876 31179809)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_117_p12 :
    evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16707465 16707465) (.lf 18955994 19675990)) (.spT (.lf 16692897 16692897) (.lf 18937518 19648277))) (.lf 30002926 31123601)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_117_p13 :
    evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩ ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16678466 16678466) (.lf 18928253 19633916)) (.spT (.lf 16664171 16664171) (.lf 18919029 19615468))) (.lf 29959019 31055550)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_117_p14 :
    evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩ ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16650013 16650013) (.lf 18900535 19594565)) (.spT (.lf 16635989 16635989) (.lf 18882114 19576143))) (.lf 29915148 30999473)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_117_p15 :
    evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16622099 16622099) (.lf 18872862 19555281)) (.spT (.lf 16608343 16608343) (.lf 18854468 19536887))) (.lf 29871348 30943491)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_117 :
    evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17100337 17100337) (.lf 19329778 20200801)) (.spT (.lf 17082229 17082229) (.lf 19310938 20181961))) (.lf 30594539 31911822)) (.spT (.spC (.spT (.lf 17064280 17064280) (.lf 19301491 20148547)) (.spT (.lf 17046487 17046487) (.lf 19282678 20129734))) (.lf 30452475 31842429))) (.spC (.spT (.spC (.spT (.lf 17028850 17028850) (.lf 19263811 20099261)) (.spT (.lf 17011369 17011369) (.lf 19245035 20080485))) (.lf 30490129 31770315)) (.spT (.spC (.spT (.lf 16994041 16994041) (.lf 19226241 20050059)) (.spT (.lf 16976867 16976867) (.lf 19207502 20031320))) (.lf 30430665 31698352)))) (.spC (.spC (.spT (.spC (.spT (.lf 16959845 16959845) (.lf 19198228 20016989)) (.spT (.lf 16942974 16942974) (.lf 19179517 19998277))) (.lf 30386327 31629598)) (.spT (.spC (.spT (.lf 16926254 16926254) (.lf 19160768 19967895)) (.spT (.lf 16909682 16909682) (.lf 19142093 19949220))) (.lf 30327037 31557845))) (.spC (.spT (.spC (.spT (.lf 16893260 16893260) (.lf 19132673 19925316)) (.spT (.lf 16876985 16876985) (.lf 19114026 19897344))) (.lf 30282569 31488948)) (.spT (.spC (.spT (.lf 16860857 16860857) (.lf 19104674 19885597)) (.spT (.lf 16844875 16844875) (.lf 19086054 19857666))) (.lf 30238253 31432307))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16829038 16829038) (.lf 19067390 19836804)) (.spT (.lf 16813345 16813345) (.lf 19058098 19818220))) (.lf 30179241 31360980)) (.spT (.spC (.spT (.lf 16797795 16797795) (.lf 19039487 19797221)) (.spT (.lf 16782388 16782388) (.lf 19020930 19769385))) (.lf 30135076 31304532))) (.spC (.spT (.spC (.spT (.lf 16767123 16767123) (.lf 19011583 19748349)) (.spT (.lf 16751999 16751999) (.lf 18993053 19729819))) (.lf 30090911 31248060)) (.spT (.spC (.spT (.lf 16737015 16737015) (.lf 18983761 19715430)) (.spT (.lf 16722171 16722171) (.lf 18965259 19687676))) (.lf 30046876 31179809)))) (.spC (.spC (.spT (.spC (.spT (.lf 16707465 16707465) (.lf 18955994 19675990)) (.spT (.lf 16692897 16692897) (.lf 18937518 19648277))) (.lf 30002926 31123601)) (.spT (.spC (.spT (.lf 16678466 16678466) (.lf 18928253 19633916)) (.spT (.lf 16664171 16664171) (.lf 18919029 19615468))) (.lf 29959019 31055550))) (.spC (.spT (.spC (.spT (.lf 16650013 16650013) (.lf 18900535 19594565)) (.spT (.lf 16635989 16635989) (.lf 18882114 19576143))) (.lf 29915148 30999473)) (.spT (.spC (.spT (.lf 16622099 16622099) (.lf 18872862 19555281)) (.spT (.lf 16608343 16608343) (.lf 18854468 19536887))) (.lf 29871348 30943491)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩) (by decide +kernel) c4_B2b_sub_117_p0 c4_B2b_sub_117_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩) (by decide +kernel) c4_B2b_sub_117_p2 c4_B2b_sub_117_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩) (by decide +kernel) c4_B2b_sub_117_p4 c4_B2b_sub_117_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩) (by decide +kernel) c4_B2b_sub_117_p6 c4_B2b_sub_117_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩) (by decide +kernel) c4_B2b_sub_117_p8 c4_B2b_sub_117_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩) (by decide +kernel) c4_B2b_sub_117_p10 c4_B2b_sub_117_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩) (by decide +kernel) c4_B2b_sub_117_p12 c4_B2b_sub_117_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩) (by decide +kernel) c4_B2b_sub_117_p14 c4_B2b_sub_117_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 761083988 860259527) (.lf 839816814 953754758)) (.spT (.lf 796403754 883259282) (.lf 875018717 975546412))) (.spC (.lf 1162798324 1337267782) (.lf 1162798324 1337267782))) = true) ∧
    (evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1446368919 1698558332) (.lf 1718335724 2044697902)) (.spT (.lf 1956453847 2380577748) (.spC (.lf 2179238446 2696526816) (.lf 2179238446 2696526816)))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 5 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 5 16)) (B.ofRat 3 8)))) = true) ∧
    (evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17769911 17769911) (.lf 19981377 21088983)) (.spT (.lf 17746135 17746135) (.lf 19981377 21050033))) (.lf 31625869 33461329)) (.spT (.spC (.spT (.lf 17722557 17722557) (.lf 19942389 21025473)) (.spT (.lf 17699175 17699175) (.lf 19922952 21006036))) (.lf 31564160 33172633))) (.spC (.spT (.spC (.spT (.lf 17675988 17675988) (.lf 19893768 20959147)) (.spT (.lf 17652994 17652994) (.lf 19893768 20939757))) (.lf 31487204 33270587)) (.spT (.spC (.spT (.lf 17630192 17630192) (.lf 19854932 20915224)) (.spT (.lf 17607581 17607581) (.lf 19835580 20876520))) (.lf 31425736 32983115)))) (.spC (.spC (.spT (.spC (.spT (.lf 17585158 17585158) (.lf 19806669 20842869)) (.spT (.lf 17562923 17562923) (.lf 19787364 20823565))) (.lf 31349347 33081103)) (.spT (.spC (.spT (.lf 17540874 17540874) (.lf 19768022 20785533)) (.spT (.lf 17519009 17519009) (.lf 19748755 20766266))) (.lf 31288178 32819867))) (.spC (.spT (.spC (.spT (.lf 17497329 17497329) (.lf 19739074 20732490)) (.spT (.lf 17475830 17475830) (.lf 19700634 20713270))) (.lf 31211939 32718280)) (.spT (.spC (.spT (.lf 17454513 17454513) (.lf 19671780 20672728)) (.spT (.lf 17433375 17433375) (.lf 19671780 20653555))) (.lf 31135849 32629299))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17412415 17412415) (.lf 19633391 20622696)) (.spT (.lf 17391632 17391632) (.lf 19614255 20584424))) (.lf 31075088 32654899)) (.spT (.spC (.spT (.lf 17371026 17371026) (.lf 19614180 20563703)) (.spT (.lf 17350593 17350593) (.lf 19575983 20544605))) (.lf 31014454 32457837))) (.spC (.spT (.spC (.spT (.lf 17330335 17330335) (.lf 19556848 20501365)) (.spT (.lf 17310248 17310248) (.lf 19537786 20482304))) (.lf 30953938 32372291)) (.spT (.spC (.spT (.lf 17290333 17290333) (.lf 19518688 20457500)) (.spT (.lf 17270587 17270587) (.lf 19499664 20428964))) (.lf 30893540 32409895)))) (.spC (.spC (.spT (.spC (.spT (.lf 17251010 17251010) (.lf 19480602 20411538)) (.spT (.lf 17231601 17231601) (.lf 19461615 20373564))) (.lf 30833259 32213936)) (.spT (.spC (.spT (.lf 17212358 17212358) (.lf 19442591 20351817)) (.spT (.lf 17193281 17193281) (.lf 19423641 20332867))) (.lf 30773096 32153390))) (.spC (.spT (.spC (.spT (.lf 17174368 17174368) (.lf 19404654 20299862)) (.spT (.lf 17155618 17155618) (.lf 19385741 20280949))) (.lf 30713051 32154059)) (.spT (.spC (.spT (.lf 17137030 17137030) (.lf 19366791 20259251)) (.spT (.lf 17118604 17118604) (.lf 19347915 20221499))) (.lf 30653123 31995937)))))) = true) ∧
    (evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17100337 17100337) (.lf 19329778 20200801)) (.spT (.lf 17082229 17082229) (.lf 19310938 20181961))) (.lf 30594539 31911822)) (.spT (.spC (.spT (.lf 17064280 17064280) (.lf 19301491 20148547)) (.spT (.lf 17046487 17046487) (.lf 19282678 20129734))) (.lf 30452475 31842429))) (.spC (.spT (.spC (.spT (.lf 17028850 17028850) (.lf 19263811 20099261)) (.spT (.lf 17011369 17011369) (.lf 19245035 20080485))) (.lf 30490129 31770315)) (.spT (.spC (.spT (.lf 16994041 16994041) (.lf 19226241 20050059)) (.spT (.lf 16976867 16976867) (.lf 19207502 20031320))) (.lf 30430665 31698352)))) (.spC (.spC (.spT (.spC (.spT (.lf 16959845 16959845) (.lf 19198228 20016989)) (.spT (.lf 16942974 16942974) (.lf 19179517 19998277))) (.lf 30386327 31629598)) (.spT (.spC (.spT (.lf 16926254 16926254) (.lf 19160768 19967895)) (.spT (.lf 16909682 16909682) (.lf 19142093 19949220))) (.lf 30327037 31557845))) (.spC (.spT (.spC (.spT (.lf 16893260 16893260) (.lf 19132673 19925316)) (.spT (.lf 16876985 16876985) (.lf 19114026 19897344))) (.lf 30282569 31488948)) (.spT (.spC (.spT (.lf 16860857 16860857) (.lf 19104674 19885597)) (.spT (.lf 16844875 16844875) (.lf 19086054 19857666))) (.lf 30238253 31432307))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16829038 16829038) (.lf 19067390 19836804)) (.spT (.lf 16813345 16813345) (.lf 19058098 19818220))) (.lf 30179241 31360980)) (.spT (.spC (.spT (.lf 16797795 16797795) (.lf 19039487 19797221)) (.spT (.lf 16782388 16782388) (.lf 19020930 19769385))) (.lf 30135076 31304532))) (.spC (.spT (.spC (.spT (.lf 16767123 16767123) (.lf 19011583 19748349)) (.spT (.lf 16751999 16751999) (.lf 18993053 19729819))) (.lf 30090911 31248060)) (.spT (.spC (.spT (.lf 16737015 16737015) (.lf 18983761 19715430)) (.spT (.lf 16722171 16722171) (.lf 18965259 19687676))) (.lf 30046876 31179809)))) (.spC (.spC (.spT (.spC (.spT (.lf 16707465 16707465) (.lf 18955994 19675990)) (.spT (.lf 16692897 16692897) (.lf 18937518 19648277))) (.lf 30002926 31123601)) (.spT (.spC (.spT (.lf 16678466 16678466) (.lf 18928253 19633916)) (.spT (.lf 16664171 16664171) (.lf 18919029 19615468))) (.lf 29959019 31055550))) (.spC (.spT (.spC (.spT (.lf 16650013 16650013) (.lf 18900535 19594565)) (.spT (.lf 16635989 16635989) (.lf 18882114 19576143))) (.lf 29915148 30999473)) (.spT (.spC (.spT (.lf 16622099 16622099) (.lf 18872862 19555281)) (.spT (.lf 16608343 16608343) (.lf 18854468 19536887))) (.lf 29871348 30943491)))))) = true) :=
  ⟨c4_B2b_sub_113, c4_B2b_sub_114, c4_B2b_bot_s2_0, c4_B2b_sub_116, c4_B2b_sub_117⟩

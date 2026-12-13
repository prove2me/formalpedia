-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B7_P02_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:23:27.344788+00:00
-- url     : https://prove2.me/submissions/b8c8eea9-2bf0-48f2-875f-7790106a48eb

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

private theorem c4_B7_sub_56_p0 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 385408045 585141333) (.lf 385408045 585141333)) (.lf 457839720 700495481)) (.spT (.spC (.lf 358494095 553386501) (.lf 358494095 553386501)) (.lf 426858085 661768437))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_56_p1 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 354755252 530648113) (.lf 354755252 530648113)) (.lf 422406254 634599652)) (.spT (.lf 355709173 516406984) (.lf 421581242 616861890))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_56 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 385408045 585141333) (.lf 385408045 585141333)) (.lf 457839720 700495481)) (.spT (.spC (.lf 358494095 553386501) (.lf 358494095 553386501)) (.lf 426858085 661768437))) (.spC (.spT (.spC (.lf 354755252 530648113) (.lf 354755252 530648113)) (.lf 422406254 634599652)) (.spT (.lf 355709173 516406984) (.lf 421581242 616861890)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) c4_B7_sub_56_p0 c4_B7_sub_56_p1)

theorem c4_B7_sub_57 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 720512461 1120045711) (.lf 720512461 1120045711)) (.spC (.lf 985258900 1565758070) (.lf 985258900 1565758070))) (.spT (.spC (.lf 681126342 1035139875) (.lf 681126342 1035139875)) (.lf 807260850 1240108450))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_58 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1318352374 2113712631) (.lf 1272004048 2041615236)) (.spC (.lf 1777748851 3066924297) (.lf 1753771507 2905933553))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_bot_s1_1 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 8)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B7_sub_60_p0 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217647307669093822930408701952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14799305 20629102) (.lf 17027515 23721991)) (.spT (.lf 14737376 20552321) (.lf 16994452 23672396))) (.lf 21453720 29906925)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_60_p1 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423217647307669093822930408701952, 0, true⟩ ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14708579 20500636) (.lf 16961244 23614615)) (.spT (.lf 14694285 20454213) (.lf 16944761 23565165))) (.lf 21390990 29781465)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_60_p2 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩ ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14665515 20402532) (.lf 16911585 23507393)) (.spT (.lf 14637011 20342827) (.lf 16878715 23441653))) (.lf 21328361 29656188)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_60_p3 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩ ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14608451 20297966) (.lf 16845781 23390746)) (.spT (.lf 14594226 20259970) (.lf 16829378 23349738))) (.lf 21286745 29552147)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_60_p4 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14565888 20200846) (.lf 16796699 23284615)) (.spT (.lf 14537522 20149609) (.lf 16763989 23227372))) (.lf 21224724 29428064)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_60_p5 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩ ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14523311 20110150) (.lf 16747602 23184905)) (.spT (.lf 14495001 20059013) (.lf 16714956 23127774))) (.lf 21183310 29324529)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_60_p6 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14466718 20004165) (.lf 16682341 23066939)) (.spT (.lf 14452604 19974602) (.lf 16666065 23034388))) (.lf 21121350 29221155)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_60_p7 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14424376 19922018) (.lf 16633515 22975827)) (.spT (.lf 14396203 19879251) (.lf 16601027 22927096))) (.lf 21080098 29118024)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_60_p8 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14381905 19823486) (.lf 16584540 22868304)) (.spT (.lf 14303127 19713108) (.lf 16568328 22819669))) (.lf 21038576 29014614)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_60_p9 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩ ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14275218 19677170) (.lf 16535999 22777670)) (.spT (.lf 14247282 19634697) (.lf 16503639 22729130))) (.lf 20997525 28911987)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_60_p10 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14233491 19599640) (.lf 16487664 22691077)) (.spT (.lf 14205637 19541159) (.lf 16455399 22626546))) (.lf 20936148 28809700)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_60_p11 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩ ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14188929 19502232) (.lf 16436044 22583990)) (.spT (.lf 14175166 19457395) (.lf 16420102 22536164))) (.lf 20895297 28707572)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_60_p12 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14147507 19405336) (.lf 16388062 22478098)) (.spT (.lf 14133772 19376498) (.lf 16372152 22446276))) (.lf 20854525 28605642)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_60_p13 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩ ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14087957 19321558) (.lf 16356086 22388324)) (.spT (.lf 14092485 19279874) (.lf 16324326 22340685))) (.lf 20813834 28503913)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_60_p14 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14064987 19248305) (.lf 16292474 22303144)) (.spT (.lf 14019515 19171940) (.lf 16276625 22255598))) (.lf 20773221 28422648)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_60_p15 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14030682 19137605) (.lf 16252736 22216737)) (.spT (.lf 13971704 19080356) (.lf 16221116 22153497))) (.lf 20722555 28321315)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_60 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14799305 20629102) (.lf 17027515 23721991)) (.spT (.lf 14737376 20552321) (.lf 16994452 23672396))) (.lf 21453720 29906925)) (.spT (.spC (.spT (.lf 14708579 20500636) (.lf 16961244 23614615)) (.spT (.lf 14694285 20454213) (.lf 16944761 23565165))) (.lf 21390990 29781465))) (.spC (.spT (.spC (.spT (.lf 14665515 20402532) (.lf 16911585 23507393)) (.spT (.lf 14637011 20342827) (.lf 16878715 23441653))) (.lf 21328361 29656188)) (.spT (.spC (.spT (.lf 14608451 20297966) (.lf 16845781 23390746)) (.spT (.lf 14594226 20259970) (.lf 16829378 23349738))) (.lf 21286745 29552147)))) (.spC (.spC (.spT (.spC (.spT (.lf 14565888 20200846) (.lf 16796699 23284615)) (.spT (.lf 14537522 20149609) (.lf 16763989 23227372))) (.lf 21224724 29428064)) (.spT (.spC (.spT (.lf 14523311 20110150) (.lf 16747602 23184905)) (.spT (.lf 14495001 20059013) (.lf 16714956 23127774))) (.lf 21183310 29324529))) (.spC (.spT (.spC (.spT (.lf 14466718 20004165) (.lf 16682341 23066939)) (.spT (.lf 14452604 19974602) (.lf 16666065 23034388))) (.lf 21121350 29221155)) (.spT (.spC (.spT (.lf 14424376 19922018) (.lf 16633515 22975827)) (.spT (.lf 14396203 19879251) (.lf 16601027 22927096))) (.lf 21080098 29118024))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14381905 19823486) (.lf 16584540 22868304)) (.spT (.lf 14303127 19713108) (.lf 16568328 22819669))) (.lf 21038576 29014614)) (.spT (.spC (.spT (.lf 14275218 19677170) (.lf 16535999 22777670)) (.spT (.lf 14247282 19634697) (.lf 16503639 22729130))) (.lf 20997525 28911987))) (.spC (.spT (.spC (.spT (.lf 14233491 19599640) (.lf 16487664 22691077)) (.spT (.lf 14205637 19541159) (.lf 16455399 22626546))) (.lf 20936148 28809700)) (.spT (.spC (.spT (.lf 14188929 19502232) (.lf 16436044 22583990)) (.spT (.lf 14175166 19457395) (.lf 16420102 22536164))) (.lf 20895297 28707572)))) (.spC (.spC (.spT (.spC (.spT (.lf 14147507 19405336) (.lf 16388062 22478098)) (.spT (.lf 14133772 19376498) (.lf 16372152 22446276))) (.lf 20854525 28605642)) (.spT (.spC (.spT (.lf 14087957 19321558) (.lf 16356086 22388324)) (.spT (.lf 14092485 19279874) (.lf 16324326 22340685))) (.lf 20813834 28503913))) (.spC (.spT (.spC (.spT (.lf 14064987 19248305) (.lf 16292474 22303144)) (.spT (.lf 14019515 19171940) (.lf 16276625 22255598))) (.lf 20773221 28422648)) (.spT (.spC (.spT (.lf 14030682 19137605) (.lf 16252736 22216737)) (.spT (.lf 13971704 19080356) (.lf 16221116 22153497))) (.lf 20722555 28321315)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217647307669093822930408701952, 0, true⟩) (by decide +kernel) c4_B7_sub_60_p0 c4_B7_sub_60_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩) (by decide +kernel) c4_B7_sub_60_p2 c4_B7_sub_60_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩) (by decide +kernel) c4_B7_sub_60_p4 c4_B7_sub_60_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩) (by decide +kernel) c4_B7_sub_60_p6 c4_B7_sub_60_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩) (by decide +kernel) c4_B7_sub_60_p8 c4_B7_sub_60_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩) (by decide +kernel) c4_B7_sub_60_p10 c4_B7_sub_60_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩) (by decide +kernel) c4_B7_sub_60_p12 c4_B7_sub_60_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩) (by decide +kernel) c4_B7_sub_60_p14 c4_B7_sub_60_p15))))

private theorem c4_B7_sub_61_p0 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13984470 19050079) (.lf 16199206 22119069)) (.spT (.lf 13939245 19005747) (.lf 16183432 22071749))) (.lf 20674414 28225239)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_61_p1 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩ ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13918847 18967849) (.lf 16159749 22029364)) (.spT (.lf 13873749 18931458) (.lf 16143999 21989989))) (.lf 20644158 28134473)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_61_p2 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13884918 18891749) (.lf 16120358 21945801)) (.spT (.lf 13833179 18849079) (.lf 16096790 21898666))) (.lf 20593836 28043885)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_61_p3 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩ ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13812926 18782120) (.lf 16073223 21858635)) (.spT (.lf 13792702 18739558) (.lf 16049689 21811569))) (.lf 20563684 27963479)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_61_p4 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13779206 18704036) (.lf 16033985 21773041)) (.spT (.lf 13759031 18661578) (.lf 16010509 21726089))) (.lf 20513484 27862981)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_61_p5 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩ ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13738896 18626246) (.lf 15987079 21686273)) (.spT (.lf 13725466 18597982) (.lf 15971451 21655017))) (.lf 20483465 27782929)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_61_p6 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13705367 18557806) (.lf 15948063 21610365)) (.spT (.lf 13685261 18523291) (.lf 15924668 21571372))) (.lf 20443468 27702915)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_61_p7 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13671916 18478784) (.lf 15909139 21523893)) (.spT (.lf 13651840 18444320) (.lf 15885778 21484957))) (.lf 20413536 27623097)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_61_p8 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13576706 18410945) (.lf 15870488 21448656)) (.spT (.lf 13563409 18367288) (.lf 15854944 21402024))) (.lf 20373913 27543794)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_61_p9 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩ ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13543579 18281143) (.lf 15831764 21373284)) (.spT (.lf 13536944 18243873) (.lf 15824007 21334500))) (.lf 20334159 27464286)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_61_p10 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13565562 18263799) (.lf 15785382 21285220)) (.spT (.lf 13490649 18174181) (.lf 15769891 21254238))) (.lf 20304431 27375062)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_61_p11 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13467191 18145428) (.lf 15742470 21220130)) (.spT (.lf 13460641 18100983) (.lf 15734813 21174189))) (.lf 20274703 27305696)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_61_p12 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13392555 18065854) (.lf 15727037 21137541)) (.spT (.lf 13427839 18041257) (.lf 15696469 21106973))) (.lf 20235142 27226517)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_61_p13 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩ ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13359960 18003274) (.lf 15688760 21067485)) (.spT (.lf 13333968 17971082) (.lf 15658237 21029332))) (.lf 24783345 33303923)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_61_p14 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13327403 17940724) (.lf 15650528 20997468)) (.spT (.lf 13301449 17900960) (.lf 15620050 20951751))) (.lf 24747024 33215972)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_61_p15 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13294941 17872944) (.lf 15612408 20922242)) (.spT (.lf 13281983 17837874) (.lf 15597192 20884200))) (.lf 24710808 33138083)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_61 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13984470 19050079) (.lf 16199206 22119069)) (.spT (.lf 13939245 19005747) (.lf 16183432 22071749))) (.lf 20674414 28225239)) (.spT (.spC (.spT (.lf 13918847 18967849) (.lf 16159749 22029364)) (.spT (.lf 13873749 18931458) (.lf 16143999 21989989))) (.lf 20644158 28134473))) (.spC (.spT (.spC (.spT (.lf 13884918 18891749) (.lf 16120358 21945801)) (.spT (.lf 13833179 18849079) (.lf 16096790 21898666))) (.lf 20593836 28043885)) (.spT (.spC (.spT (.lf 13812926 18782120) (.lf 16073223 21858635)) (.spT (.lf 13792702 18739558) (.lf 16049689 21811569))) (.lf 20563684 27963479)))) (.spC (.spC (.spT (.spC (.spT (.lf 13779206 18704036) (.lf 16033985 21773041)) (.spT (.lf 13759031 18661578) (.lf 16010509 21726089))) (.lf 20513484 27862981)) (.spT (.spC (.spT (.lf 13738896 18626246) (.lf 15987079 21686273)) (.spT (.lf 13725466 18597982) (.lf 15971451 21655017))) (.lf 20483465 27782929))) (.spC (.spT (.spC (.spT (.lf 13705367 18557806) (.lf 15948063 21610365)) (.spT (.lf 13685261 18523291) (.lf 15924668 21571372))) (.lf 20443468 27702915)) (.spT (.spC (.spT (.lf 13671916 18478784) (.lf 15909139 21523893)) (.spT (.lf 13651840 18444320) (.lf 15885778 21484957))) (.lf 20413536 27623097))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13576706 18410945) (.lf 15870488 21448656)) (.spT (.lf 13563409 18367288) (.lf 15854944 21402024))) (.lf 20373913 27543794)) (.spT (.spC (.spT (.lf 13543579 18281143) (.lf 15831764 21373284)) (.spT (.lf 13536944 18243873) (.lf 15824007 21334500))) (.lf 20334159 27464286))) (.spC (.spT (.spC (.spT (.lf 13565562 18263799) (.lf 15785382 21285220)) (.spT (.lf 13490649 18174181) (.lf 15769891 21254238))) (.lf 20304431 27375062)) (.spT (.spC (.spT (.lf 13467191 18145428) (.lf 15742470 21220130)) (.spT (.lf 13460641 18100983) (.lf 15734813 21174189))) (.lf 20274703 27305696)))) (.spC (.spC (.spT (.spC (.spT (.lf 13392555 18065854) (.lf 15727037 21137541)) (.spT (.lf 13427839 18041257) (.lf 15696469 21106973))) (.lf 20235142 27226517)) (.spT (.spC (.spT (.lf 13359960 18003274) (.lf 15688760 21067485)) (.spT (.lf 13333968 17971082) (.lf 15658237 21029332))) (.lf 24783345 33303923))) (.spC (.spT (.spC (.spT (.lf 13327403 17940724) (.lf 15650528 20997468)) (.spT (.lf 13301449 17900960) (.lf 15620050 20951751))) (.lf 24747024 33215972)) (.spT (.spC (.spT (.lf 13294941 17872944) (.lf 15612408 20922242)) (.spT (.lf 13281983 17837874) (.lf 15597192 20884200))) (.lf 24710808 33138083)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩) (by decide +kernel) c4_B7_sub_61_p0 c4_B7_sub_61_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩) (by decide +kernel) c4_B7_sub_61_p2 c4_B7_sub_61_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩) (by decide +kernel) c4_B7_sub_61_p4 c4_B7_sub_61_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩) (by decide +kernel) c4_B7_sub_61_p6 c4_B7_sub_61_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩) (by decide +kernel) c4_B7_sub_61_p8 c4_B7_sub_61_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩) (by decide +kernel) c4_B7_sub_61_p10 c4_B7_sub_61_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩) (by decide +kernel) c4_B7_sub_61_p12 c4_B7_sub_61_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩) (by decide +kernel) c4_B7_sub_61_p14 c4_B7_sub_61_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 385408045 585141333) (.lf 385408045 585141333)) (.lf 457839720 700495481)) (.spT (.spC (.lf 358494095 553386501) (.lf 358494095 553386501)) (.lf 426858085 661768437))) (.spC (.spT (.spC (.lf 354755252 530648113) (.lf 354755252 530648113)) (.lf 422406254 634599652)) (.spT (.lf 355709173 516406984) (.lf 421581242 616861890)))) = true) ∧
    (evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 720512461 1120045711) (.lf 720512461 1120045711)) (.spC (.lf 985258900 1565758070) (.lf 985258900 1565758070))) (.spT (.spC (.lf 681126342 1035139875) (.lf 681126342 1035139875)) (.lf 807260850 1240108450))) = true) ∧
    (evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1318352374 2113712631) (.lf 1272004048 2041615236)) (.spC (.lf 1777748851 3066924297) (.lf 1753771507 2905933553))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 8)) (B.ofRat 1 16)))) = true) ∧
    (evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14799305 20629102) (.lf 17027515 23721991)) (.spT (.lf 14737376 20552321) (.lf 16994452 23672396))) (.lf 21453720 29906925)) (.spT (.spC (.spT (.lf 14708579 20500636) (.lf 16961244 23614615)) (.spT (.lf 14694285 20454213) (.lf 16944761 23565165))) (.lf 21390990 29781465))) (.spC (.spT (.spC (.spT (.lf 14665515 20402532) (.lf 16911585 23507393)) (.spT (.lf 14637011 20342827) (.lf 16878715 23441653))) (.lf 21328361 29656188)) (.spT (.spC (.spT (.lf 14608451 20297966) (.lf 16845781 23390746)) (.spT (.lf 14594226 20259970) (.lf 16829378 23349738))) (.lf 21286745 29552147)))) (.spC (.spC (.spT (.spC (.spT (.lf 14565888 20200846) (.lf 16796699 23284615)) (.spT (.lf 14537522 20149609) (.lf 16763989 23227372))) (.lf 21224724 29428064)) (.spT (.spC (.spT (.lf 14523311 20110150) (.lf 16747602 23184905)) (.spT (.lf 14495001 20059013) (.lf 16714956 23127774))) (.lf 21183310 29324529))) (.spC (.spT (.spC (.spT (.lf 14466718 20004165) (.lf 16682341 23066939)) (.spT (.lf 14452604 19974602) (.lf 16666065 23034388))) (.lf 21121350 29221155)) (.spT (.spC (.spT (.lf 14424376 19922018) (.lf 16633515 22975827)) (.spT (.lf 14396203 19879251) (.lf 16601027 22927096))) (.lf 21080098 29118024))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14381905 19823486) (.lf 16584540 22868304)) (.spT (.lf 14303127 19713108) (.lf 16568328 22819669))) (.lf 21038576 29014614)) (.spT (.spC (.spT (.lf 14275218 19677170) (.lf 16535999 22777670)) (.spT (.lf 14247282 19634697) (.lf 16503639 22729130))) (.lf 20997525 28911987))) (.spC (.spT (.spC (.spT (.lf 14233491 19599640) (.lf 16487664 22691077)) (.spT (.lf 14205637 19541159) (.lf 16455399 22626546))) (.lf 20936148 28809700)) (.spT (.spC (.spT (.lf 14188929 19502232) (.lf 16436044 22583990)) (.spT (.lf 14175166 19457395) (.lf 16420102 22536164))) (.lf 20895297 28707572)))) (.spC (.spC (.spT (.spC (.spT (.lf 14147507 19405336) (.lf 16388062 22478098)) (.spT (.lf 14133772 19376498) (.lf 16372152 22446276))) (.lf 20854525 28605642)) (.spT (.spC (.spT (.lf 14087957 19321558) (.lf 16356086 22388324)) (.spT (.lf 14092485 19279874) (.lf 16324326 22340685))) (.lf 20813834 28503913))) (.spC (.spT (.spC (.spT (.lf 14064987 19248305) (.lf 16292474 22303144)) (.spT (.lf 14019515 19171940) (.lf 16276625 22255598))) (.lf 20773221 28422648)) (.spT (.spC (.spT (.lf 14030682 19137605) (.lf 16252736 22216737)) (.spT (.lf 13971704 19080356) (.lf 16221116 22153497))) (.lf 20722555 28321315)))))) = true) ∧
    (evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13984470 19050079) (.lf 16199206 22119069)) (.spT (.lf 13939245 19005747) (.lf 16183432 22071749))) (.lf 20674414 28225239)) (.spT (.spC (.spT (.lf 13918847 18967849) (.lf 16159749 22029364)) (.spT (.lf 13873749 18931458) (.lf 16143999 21989989))) (.lf 20644158 28134473))) (.spC (.spT (.spC (.spT (.lf 13884918 18891749) (.lf 16120358 21945801)) (.spT (.lf 13833179 18849079) (.lf 16096790 21898666))) (.lf 20593836 28043885)) (.spT (.spC (.spT (.lf 13812926 18782120) (.lf 16073223 21858635)) (.spT (.lf 13792702 18739558) (.lf 16049689 21811569))) (.lf 20563684 27963479)))) (.spC (.spC (.spT (.spC (.spT (.lf 13779206 18704036) (.lf 16033985 21773041)) (.spT (.lf 13759031 18661578) (.lf 16010509 21726089))) (.lf 20513484 27862981)) (.spT (.spC (.spT (.lf 13738896 18626246) (.lf 15987079 21686273)) (.spT (.lf 13725466 18597982) (.lf 15971451 21655017))) (.lf 20483465 27782929))) (.spC (.spT (.spC (.spT (.lf 13705367 18557806) (.lf 15948063 21610365)) (.spT (.lf 13685261 18523291) (.lf 15924668 21571372))) (.lf 20443468 27702915)) (.spT (.spC (.spT (.lf 13671916 18478784) (.lf 15909139 21523893)) (.spT (.lf 13651840 18444320) (.lf 15885778 21484957))) (.lf 20413536 27623097))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13576706 18410945) (.lf 15870488 21448656)) (.spT (.lf 13563409 18367288) (.lf 15854944 21402024))) (.lf 20373913 27543794)) (.spT (.spC (.spT (.lf 13543579 18281143) (.lf 15831764 21373284)) (.spT (.lf 13536944 18243873) (.lf 15824007 21334500))) (.lf 20334159 27464286))) (.spC (.spT (.spC (.spT (.lf 13565562 18263799) (.lf 15785382 21285220)) (.spT (.lf 13490649 18174181) (.lf 15769891 21254238))) (.lf 20304431 27375062)) (.spT (.spC (.spT (.lf 13467191 18145428) (.lf 15742470 21220130)) (.spT (.lf 13460641 18100983) (.lf 15734813 21174189))) (.lf 20274703 27305696)))) (.spC (.spC (.spT (.spC (.spT (.lf 13392555 18065854) (.lf 15727037 21137541)) (.spT (.lf 13427839 18041257) (.lf 15696469 21106973))) (.lf 20235142 27226517)) (.spT (.spC (.spT (.lf 13359960 18003274) (.lf 15688760 21067485)) (.spT (.lf 13333968 17971082) (.lf 15658237 21029332))) (.lf 24783345 33303923))) (.spC (.spT (.spC (.spT (.lf 13327403 17940724) (.lf 15650528 20997468)) (.spT (.lf 13301449 17900960) (.lf 15620050 20951751))) (.lf 24747024 33215972)) (.spT (.spC (.spT (.lf 13294941 17872944) (.lf 15612408 20922242)) (.spT (.lf 13281983 17837874) (.lf 15597192 20884200))) (.lf 24710808 33138083)))))) = true) :=
  ⟨c4_B7_sub_56, c4_B7_sub_57, c4_B7_sub_58, c4_B7_bot_s1_1, c4_B7_sub_60, c4_B7_sub_61⟩

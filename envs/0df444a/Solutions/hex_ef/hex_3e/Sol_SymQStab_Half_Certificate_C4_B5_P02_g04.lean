-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B5_P02_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:51:32.04403+00:00
-- url     : https://prove2.me/submissions/9cd7976f-08a5-4ad8-a781-7abcb2eb9bcd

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
import Definitions.hex_35.hex_95.Def_YuHalf_Cert_Data_C4_B5_Base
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

private theorem c4_B5_sub_60_p0 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 414704022 562120864) (.lf 414704022 562120864)) (.lf 493787114 673994507)) (.spT (.spC (.lf 388638032 536715754) (.lf 388638032 536715754)) (.lf 462750400 641557641))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_60_p1 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 378329226 517006136) (.lf 378329226 517006136)) (.lf 450475730 619067044)) (.spT (.spC (.lf 376854259 503789739) (.lf 376854259 503789739)) (.lf 448719489 603699938))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_60 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 414704022 562120864) (.lf 414704022 562120864)) (.lf 493787114 673994507)) (.spT (.spC (.lf 388638032 536715754) (.lf 388638032 536715754)) (.lf 462750400 641557641))) (.spC (.spT (.spC (.lf 378329226 517006136) (.lf 378329226 517006136)) (.lf 450475730 619067044)) (.spT (.spC (.lf 376854259 503789739) (.lf 376854259 503789739)) (.lf 448719489 603699938)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) c4_B5_sub_60_p0 c4_B5_sub_60_p1)

theorem c4_B5_sub_61 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 779455887 1088345201) (.lf 755097891 1061703642)) (.spC (.lf 1056037008 1519380714) (.lf 1056037008 1519380714))) (.spT (.spC (.lf 727104372 1013610934) (.lf 727104372 1013610934)) (.lf 988459861 1415696301))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_62 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1314514700 1954673518) (.lf 1441180998 2171413629)) (.spT (.lf 1233349049 1811398782) (.lf 1363876270 2008521524))) (.spC (.spT (.lf 1781573575 2803533511) (.spC (.lf 1995953797 3221205324) (.lf 1995953797 3221205324))) (.lf 1863345129 2850390090))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_bot_s1_1 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 8)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B5_sub_64_p0 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217647307669093822930408701952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18665107 18665107) (.lf 18101105 23149373)) (.spT (.lf 18621580 18621580) (.lf 18065957 23096652))) (.lf 27617105 35230117)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_64_p1 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423217647307669093822930408701952, 0, true⟩ ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18578394 18578394) (.lf 18048126 23055750)) (.spT (.lf 18535545 18535545) (.lf 18013081 23003183))) (.lf 27536274 35101136)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_64_p2 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩ ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18493029 18493029) (.lf 17977831 22943569)) (.spT (.lf 18450843 18450843) (.lf 17942855 22891104))) (.lf 27482387 35000358)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_64_p3 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩ ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18408983 18408983) (.lf 17907827 22841877)) (.spT (.lf 18367446 18367446) (.lf 17890390 22798284))) (.lf 27402029 34872131)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_64_p4 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18326227 18326227) (.lf 17855497 22740471)) (.spT (.lf 18285324 18285324) (.lf 17820725 22688313))) (.lf 27321956 34744264)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_64_p5 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩ ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15423756 19589837) (.lf 17785953 22646798)) (.spT (.lf 15408708 19540763) (.lf 17768601 22594742))) (.lf 27268645 34644521)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_64_p6 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15378672 19489360) (.lf 17733964 22537385)) (.spT (.lf 15348665 19443403) (.lf 17699361 22485481))) (.lf 27188938 34517339)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_64_p7 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15333661 19406363) (.lf 17682060 22445467)) (.spT (.lf 15288782 19363505) (.lf 17630307 22393714))) (.lf 27109360 34390358)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_64_p8 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15281000 19323733) (.lf 17621334 22352400)) (.spT (.lf 15258605 19276522) (.lf 17595508 22300750))) (.lf 27055851 34290931)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_64_p9 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩ ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15228832 19242655) (.lf 17561176 22260982)) (.spT (.lf 15213946 19194106) (.lf 17544009 22209483))) (.lf 26976664 34338614)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_64_p10 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15184318 19173929) (.lf 17509844 22183434)) (.spT (.lf 15154603 19111287) (.lf 17475578 22114902))) (.lf 26924129 34239920)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_64_p11 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩ ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15136778 19073370) (.lf 17455023 22073452)) (.spT (.lf 15122097 19042420) (.lf 17438093 22039592))) (.lf 26871594 34141290)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_64_p12 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15092690 18991988) (.lf 17404183 21983332)) (.spT (.lf 15010132 18961128) (.lf 17387303 21949570))) (.lf 26879757 34016021)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_64_p13 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩ ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14980844 18926048) (.lf 17353376 21908660)) (.spT (.lf 14951755 18881296) (.lf 17319680 21858116))) (.lf 26827309 33917870)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_64_p14 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14931552 18847687) (.lf 17296277 21820485)) (.spT (.lf 14902389 18802821) (.lf 17262495 21769812))) (.lf 26761902 33816971)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_64_p15 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14887850 18765181) (.lf 17245654 21729278)) (.spT (.lf 14858743 18720403) (.lf 17211938 21678704))) (.lf 26709658 33719202)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_64 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 18665107 18665107) (.lf 18101105 23149373)) (.spT (.lf 18621580 18621580) (.lf 18065957 23096652))) (.lf 27617105 35230117)) (.spT (.spC (.spT (.lf 18578394 18578394) (.lf 18048126 23055750)) (.spT (.lf 18535545 18535545) (.lf 18013081 23003183))) (.lf 27536274 35101136))) (.spC (.spT (.spC (.spT (.lf 18493029 18493029) (.lf 17977831 22943569)) (.spT (.lf 18450843 18450843) (.lf 17942855 22891104))) (.lf 27482387 35000358)) (.spT (.spC (.spT (.lf 18408983 18408983) (.lf 17907827 22841877)) (.spT (.lf 18367446 18367446) (.lf 17890390 22798284))) (.lf 27402029 34872131)))) (.spC (.spC (.spT (.spC (.spT (.lf 18326227 18326227) (.lf 17855497 22740471)) (.spT (.lf 18285324 18285324) (.lf 17820725 22688313))) (.lf 27321956 34744264)) (.spT (.spC (.spT (.lf 15423756 19589837) (.lf 17785953 22646798)) (.spT (.lf 15408708 19540763) (.lf 17768601 22594742))) (.lf 27268645 34644521))) (.spC (.spT (.spC (.spT (.lf 15378672 19489360) (.lf 17733964 22537385)) (.spT (.lf 15348665 19443403) (.lf 17699361 22485481))) (.lf 27188938 34517339)) (.spT (.spC (.spT (.lf 15333661 19406363) (.lf 17682060 22445467)) (.spT (.lf 15288782 19363505) (.lf 17630307 22393714))) (.lf 27109360 34390358))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15281000 19323733) (.lf 17621334 22352400)) (.spT (.lf 15258605 19276522) (.lf 17595508 22300750))) (.lf 27055851 34290931)) (.spT (.spC (.spT (.lf 15228832 19242655) (.lf 17561176 22260982)) (.spT (.lf 15213946 19194106) (.lf 17544009 22209483))) (.lf 26976664 34338614))) (.spC (.spT (.spC (.spT (.lf 15184318 19173929) (.lf 17509844 22183434)) (.spT (.lf 15154603 19111287) (.lf 17475578 22114902))) (.lf 26924129 34239920)) (.spT (.spC (.spT (.lf 15136778 19073370) (.lf 17455023 22073452)) (.spT (.lf 15122097 19042420) (.lf 17438093 22039592))) (.lf 26871594 34141290)))) (.spC (.spC (.spT (.spC (.spT (.lf 15092690 18991988) (.lf 17404183 21983332)) (.spT (.lf 15010132 18961128) (.lf 17387303 21949570))) (.lf 26879757 34016021)) (.spT (.spC (.spT (.lf 14980844 18926048) (.lf 17353376 21908660)) (.spT (.lf 14951755 18881296) (.lf 17319680 21858116))) (.lf 26827309 33917870))) (.spC (.spT (.spC (.spT (.lf 14931552 18847687) (.lf 17296277 21820485)) (.spT (.lf 14902389 18802821) (.lf 17262495 21769812))) (.lf 26761902 33816971)) (.spT (.spC (.spT (.lf 14887850 18765181) (.lf 17245654 21729278)) (.spT (.lf 14858743 18720403) (.lf 17211938 21678704))) (.lf 26709658 33719202)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217647307669093822930408701952, 0, true⟩) (by decide +kernel) c4_B5_sub_64_p0 c4_B5_sub_64_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩) (by decide +kernel) c4_B5_sub_64_p2 c4_B5_sub_64_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩) (by decide +kernel) c4_B5_sub_64_p4 c4_B5_sub_64_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩) (by decide +kernel) c4_B5_sub_64_p6 c4_B5_sub_64_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩) (by decide +kernel) c4_B5_sub_64_p8 c4_B5_sub_64_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩) (by decide +kernel) c4_B5_sub_64_p10 c4_B5_sub_64_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩) (by decide +kernel) c4_B5_sub_64_p12 c4_B5_sub_64_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩) (by decide +kernel) c4_B5_sub_64_p14 c4_B5_sub_64_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 414704022 562120864) (.lf 414704022 562120864)) (.lf 493787114 673994507)) (.spT (.spC (.lf 388638032 536715754) (.lf 388638032 536715754)) (.lf 462750400 641557641))) (.spC (.spT (.spC (.lf 378329226 517006136) (.lf 378329226 517006136)) (.lf 450475730 619067044)) (.spT (.spC (.lf 376854259 503789739) (.lf 376854259 503789739)) (.lf 448719489 603699938)))) = true) ∧
    (evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 779455887 1088345201) (.lf 755097891 1061703642)) (.spC (.lf 1056037008 1519380714) (.lf 1056037008 1519380714))) (.spT (.spC (.lf 727104372 1013610934) (.lf 727104372 1013610934)) (.lf 988459861 1415696301))) = true) ∧
    (evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1314514700 1954673518) (.lf 1441180998 2171413629)) (.spT (.lf 1233349049 1811398782) (.lf 1363876270 2008521524))) (.spC (.spT (.lf 1781573575 2803533511) (.spC (.lf 1995953797 3221205324) (.lf 1995953797 3221205324))) (.lf 1863345129 2850390090))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 8)) (B.ofRat 1 16)))) = true) ∧
    (evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 18665107 18665107) (.lf 18101105 23149373)) (.spT (.lf 18621580 18621580) (.lf 18065957 23096652))) (.lf 27617105 35230117)) (.spT (.spC (.spT (.lf 18578394 18578394) (.lf 18048126 23055750)) (.spT (.lf 18535545 18535545) (.lf 18013081 23003183))) (.lf 27536274 35101136))) (.spC (.spT (.spC (.spT (.lf 18493029 18493029) (.lf 17977831 22943569)) (.spT (.lf 18450843 18450843) (.lf 17942855 22891104))) (.lf 27482387 35000358)) (.spT (.spC (.spT (.lf 18408983 18408983) (.lf 17907827 22841877)) (.spT (.lf 18367446 18367446) (.lf 17890390 22798284))) (.lf 27402029 34872131)))) (.spC (.spC (.spT (.spC (.spT (.lf 18326227 18326227) (.lf 17855497 22740471)) (.spT (.lf 18285324 18285324) (.lf 17820725 22688313))) (.lf 27321956 34744264)) (.spT (.spC (.spT (.lf 15423756 19589837) (.lf 17785953 22646798)) (.spT (.lf 15408708 19540763) (.lf 17768601 22594742))) (.lf 27268645 34644521))) (.spC (.spT (.spC (.spT (.lf 15378672 19489360) (.lf 17733964 22537385)) (.spT (.lf 15348665 19443403) (.lf 17699361 22485481))) (.lf 27188938 34517339)) (.spT (.spC (.spT (.lf 15333661 19406363) (.lf 17682060 22445467)) (.spT (.lf 15288782 19363505) (.lf 17630307 22393714))) (.lf 27109360 34390358))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15281000 19323733) (.lf 17621334 22352400)) (.spT (.lf 15258605 19276522) (.lf 17595508 22300750))) (.lf 27055851 34290931)) (.spT (.spC (.spT (.lf 15228832 19242655) (.lf 17561176 22260982)) (.spT (.lf 15213946 19194106) (.lf 17544009 22209483))) (.lf 26976664 34338614))) (.spC (.spT (.spC (.spT (.lf 15184318 19173929) (.lf 17509844 22183434)) (.spT (.lf 15154603 19111287) (.lf 17475578 22114902))) (.lf 26924129 34239920)) (.spT (.spC (.spT (.lf 15136778 19073370) (.lf 17455023 22073452)) (.spT (.lf 15122097 19042420) (.lf 17438093 22039592))) (.lf 26871594 34141290)))) (.spC (.spC (.spT (.spC (.spT (.lf 15092690 18991988) (.lf 17404183 21983332)) (.spT (.lf 15010132 18961128) (.lf 17387303 21949570))) (.lf 26879757 34016021)) (.spT (.spC (.spT (.lf 14980844 18926048) (.lf 17353376 21908660)) (.spT (.lf 14951755 18881296) (.lf 17319680 21858116))) (.lf 26827309 33917870))) (.spC (.spT (.spC (.spT (.lf 14931552 18847687) (.lf 17296277 21820485)) (.spT (.lf 14902389 18802821) (.lf 17262495 21769812))) (.lf 26761902 33816971)) (.spT (.spC (.spT (.lf 14887850 18765181) (.lf 17245654 21729278)) (.spT (.lf 14858743 18720403) (.lf 17211938 21678704))) (.lf 26709658 33719202)))))) = true) :=
  ⟨c4_B5_sub_60, c4_B5_sub_61, c4_B5_sub_62, c4_B5_bot_s1_1, c4_B5_sub_64⟩

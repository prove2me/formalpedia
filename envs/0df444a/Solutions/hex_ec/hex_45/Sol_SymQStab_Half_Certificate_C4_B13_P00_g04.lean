-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B13_P00_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:48:51.048121+00:00
-- url     : https://prove2.me/submissions/18c9c6c8-5972-46d9-87a9-ee97d56c137d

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
import Definitions.hex_fe.hex_77.Def_YuHalf_Cert_Data_C4_B13_Base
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

private theorem c4_B13_sub_25_p0 :
    evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7808467 16431684) (.lf 9518893 20001269)) (.spT (.lf 7793276 16383071) (.lf 9500374 19945711))) (.lf 12911462 27135317)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_25_p1 :
    evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩ ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7778077 16310523) (.lf 9481846 19903254)) (.spT (.lf 7766705 16264947) (.lf 9467983 19852426))) (.lf 12886281 27040888)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_25_p2 :
    evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7751545 16218272) (.lf 9449503 19798748)) (.spT (.lf 7736420 16179164) (.lf 9431065 19752653))) (.lf 12854854 26946632)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_25_p3 :
    evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩ ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7721325 16133716) (.lf 9412662 19700233)) (.spT (.lf 7710003 16056226) (.lf 9398861 19654228))) (.lf 12829772 26852572)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_25_p4 :
    evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7698725 16018353) (.lf 9385113 19611091)) (.spT (.lf 7683659 15974877) (.lf 9366747 19560584))) (.lf 12804737 26758658)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_25_p5 :
    evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩ ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7668667 15931384) (.lf 9348470 19510095)) (.spT (.lf 7653630 15892575) (.lf 9330140 19464270))) (.lf 12779753 26671211)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_25_p6 :
    evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7609790 15850271) (.lf 9321082 19418497)) (.spT (.lf 7594854 15775199) (.lf 9302787 19372761))) (.lf 12754816 26583934)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_25_p7 :
    evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7551184 15733041) (.lf 9293765 19327114)) (.spT (.lf 7536349 15694454) (.lf 9275506 19281467))) (.lf 12729929 26496828)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_25_p8 :
    evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7525300 15656981) (.lf 9261908 19238734)) (.spT (.lf 7510486 15582343) (.lf 9243676 19193154))) (.lf 12711266 26416169)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_25_p9 :
    evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩ ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7499490 15553968) (.lf 9230142 19159493)) (.spT (.lf 7484698 15506464) (.lf 9211936 19104876))) (.lf 12692655 26335522)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_25_p10 :
    evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7470122 15477368) (.lf 9193997 19068772)) (.spT (.lf 7462741 15435491) (.lf 9184912 19023348))) (.lf 12667937 26248997)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_25_p11 :
    evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7455546 15405325) (.lf 9176057 18989723)) (.spT (.lf 7441126 15363450) (.lf 9158309 18940914))) (.lf 12643219 26174843)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_25_p12 :
    evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7426649 15329487) (.lf 9140491 18899992)) (.spT (.lf 7419452 15293090) (.lf 9131634 18860135))) (.lf 12618622 26088847)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_25_p13 :
    evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩ ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7333822 15184133) (.lf 9113876 18815443)) (.spT (.lf 7397835 15152265) (.lf 9105028 18780049))) (.lf 12606311 26014982)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_25_p14 :
    evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7319499 15113796) (.lf 9096076 18738013)) (.spT (.lf 7305286 15081093) (.lf 9078414 18698273))) (.lf 12581689 25941153)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_25_p15 :
    evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7294595 15045382) (.lf 9065128 18657269)) (.spT (.lf 7280403 15008318) (.lf 9047492 18613178))) (.lf 12563277 25867504)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_25 :
    evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 7808467 16431684) (.lf 9518893 20001269)) (.spT (.lf 7793276 16383071) (.lf 9500374 19945711))) (.lf 12911462 27135317)) (.spT (.spC (.spT (.lf 7778077 16310523) (.lf 9481846 19903254)) (.spT (.lf 7766705 16264947) (.lf 9467983 19852426))) (.lf 12886281 27040888))) (.spC (.spT (.spC (.spT (.lf 7751545 16218272) (.lf 9449503 19798748)) (.spT (.lf 7736420 16179164) (.lf 9431065 19752653))) (.lf 12854854 26946632)) (.spT (.spC (.spT (.lf 7721325 16133716) (.lf 9412662 19700233)) (.spT (.lf 7710003 16056226) (.lf 9398861 19654228))) (.lf 12829772 26852572)))) (.spC (.spC (.spT (.spC (.spT (.lf 7698725 16018353) (.lf 9385113 19611091)) (.spT (.lf 7683659 15974877) (.lf 9366747 19560584))) (.lf 12804737 26758658)) (.spT (.spC (.spT (.lf 7668667 15931384) (.lf 9348470 19510095)) (.spT (.lf 7653630 15892575) (.lf 9330140 19464270))) (.lf 12779753 26671211))) (.spC (.spT (.spC (.spT (.lf 7609790 15850271) (.lf 9321082 19418497)) (.spT (.lf 7594854 15775199) (.lf 9302787 19372761))) (.lf 12754816 26583934)) (.spT (.spC (.spT (.lf 7551184 15733041) (.lf 9293765 19327114)) (.spT (.lf 7536349 15694454) (.lf 9275506 19281467))) (.lf 12729929 26496828))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 7525300 15656981) (.lf 9261908 19238734)) (.spT (.lf 7510486 15582343) (.lf 9243676 19193154))) (.lf 12711266 26416169)) (.spT (.spC (.spT (.lf 7499490 15553968) (.lf 9230142 19159493)) (.spT (.lf 7484698 15506464) (.lf 9211936 19104876))) (.lf 12692655 26335522))) (.spC (.spT (.spC (.spT (.lf 7470122 15477368) (.lf 9193997 19068772)) (.spT (.lf 7462741 15435491) (.lf 9184912 19023348))) (.lf 12667937 26248997)) (.spT (.spC (.spT (.lf 7455546 15405325) (.lf 9176057 18989723)) (.spT (.lf 7441126 15363450) (.lf 9158309 18940914))) (.lf 12643219 26174843)))) (.spC (.spC (.spT (.spC (.spT (.lf 7426649 15329487) (.lf 9140491 18899992)) (.spT (.lf 7419452 15293090) (.lf 9131634 18860135))) (.lf 12618622 26088847)) (.spT (.spC (.spT (.lf 7333822 15184133) (.lf 9113876 18815443)) (.spT (.lf 7397835 15152265) (.lf 9105028 18780049))) (.lf 12606311 26014982))) (.spC (.spT (.spC (.spT (.lf 7319499 15113796) (.lf 9096076 18738013)) (.spT (.lf 7305286 15081093) (.lf 9078414 18698273))) (.lf 12581689 25941153)) (.spT (.spC (.spT (.lf 7294595 15045382) (.lf 9065128 18657269)) (.spT (.lf 7280403 15008318) (.lf 9047492 18613178))) (.lf 12563277 25867504)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩) (by decide +kernel) c4_B13_sub_25_p0 c4_B13_sub_25_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩) (by decide +kernel) c4_B13_sub_25_p2 c4_B13_sub_25_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩) (by decide +kernel) c4_B13_sub_25_p4 c4_B13_sub_25_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩) (by decide +kernel) c4_B13_sub_25_p6 c4_B13_sub_25_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩) (by decide +kernel) c4_B13_sub_25_p8 c4_B13_sub_25_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩) (by decide +kernel) c4_B13_sub_25_p10 c4_B13_sub_25_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩) (by decide +kernel) c4_B13_sub_25_p12 c4_B13_sub_25_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩) (by decide +kernel) c4_B13_sub_25_p14 c4_B13_sub_25_p15))))

private theorem c4_B13_sub_26_p0 :
    evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 27348227 62307876) (.lf 27348227 62307876)) (.spC (.lf 27029607 60475811) (.lf 27029607 60475811))) (.spC (.spC (.lf 26768191 59037612) (.lf 26768191 59037612)) (.spC (.lf 26611956 57891892) (.lf 26611956 57891892)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_26_p1 :
    evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 26536715 56946498) (.lf 26536715 56946498)) (.spC (.lf 26510826 56169814) (.lf 26510826 56169814))) (.spC (.spC (.lf 26510826 55522577) (.lf 26510826 55522577)) (.spC (.lf 26562605 55004787) (.lf 26562605 55004787)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_26 :
    evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 27348227 62307876) (.lf 27348227 62307876)) (.spC (.lf 27029607 60475811) (.lf 27029607 60475811))) (.spC (.spC (.lf 26768191 59037612) (.lf 26768191 59037612)) (.spC (.lf 26611956 57891892) (.lf 26611956 57891892)))) (.spC (.spC (.spC (.lf 26536715 56946498) (.lf 26536715 56946498)) (.spC (.lf 26510826 56169814) (.lf 26510826 56169814))) (.spC (.spC (.lf 26510826 55522577) (.lf 26510826 55522577)) (.spC (.lf 26562605 55004787) (.lf 26562605 55004787))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) c4_B13_sub_26_p0 c4_B13_sub_26_p1)

private theorem c4_B13_sub_27_p0 :
    evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.lf 45615984 104146349) (.lf 45615984 104146349)) (.spC (.lf 45660531 102542662) (.lf 45660531 102542662))) (.spC (.spC (.lf 45839068 101356493) (.lf 45839068 101356493)) (.spC (.lf 46063549 100413672) (.lf 46063549 100413672)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_27_p1 :
    evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.lf 46330663 99689816) (.lf 46330663 99689816)) (.spC (.lf 46603196 99144750) (.lf 46603196 99144750))) (.spC (.spC (.lf 46990579 98733072) (.lf 46990579 98733072)) (.spC (.lf 47359133 98456657) (.lf 47359133 98456657)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_27 :
    evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 45615984 104146349) (.lf 45615984 104146349)) (.spC (.lf 45660531 102542662) (.lf 45660531 102542662))) (.spC (.spC (.lf 45839068 101356493) (.lf 45839068 101356493)) (.spC (.lf 46063549 100413672) (.lf 46063549 100413672)))) (.spC (.spC (.spC (.lf 46330663 99689816) (.lf 46330663 99689816)) (.spC (.lf 46603196 99144750) (.lf 46603196 99144750))) (.spC (.spC (.lf 46990579 98733072) (.lf 46990579 98733072)) (.spC (.lf 47359133 98456657) (.lf 47359133 98456657))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) c4_B13_sub_27_p0 c4_B13_sub_27_p1)

private theorem c4_B13_sub_28_p0 :
    evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.lf 81922409 188198524) (.lf 81922409 188198524)) (.spC (.lf 82888096 187071890) (.lf 82888096 187071890))) (.spC (.spC (.lf 83780610 186419528) (.lf 83780610 186419528)) (.lf 84274405 186090331))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_28_p1 :
    evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.lf 86275537 185575420) (.lf 86275537 185575420)) (.spC (.lf 88276993 185575420) (.lf 88276993 185575420))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_28 :
    evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 81922409 188198524) (.lf 81922409 188198524)) (.spC (.lf 82888096 187071890) (.lf 82888096 187071890))) (.spC (.spC (.lf 83780610 186419528) (.lf 83780610 186419528)) (.lf 84274405 186090331))) (.spC (.spC (.lf 86275537 185575420) (.lf 86275537 185575420)) (.spC (.lf 88276993 185575420) (.lf 88276993 185575420)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) c4_B13_sub_28_p0 c4_B13_sub_28_p1)

theorem c4_B13_sub_29 :
    evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.lf 155220909 357793477) (.lf 155220909 357793477)) (.spC (.lf 160153450 358101761) (.lf 160153450 358101761))) (.spC (.spC (.lf 165080719 359353505) (.lf 165080719 359353505)) (.spC (.lf 169657214 360824522) (.lf 169657214 360824522)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_30 :
    evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 251627450 587149953) (.lf 298225126 703644143)) (.spT (.lf 259923319 589933771) (.lf 309490091 707201501))) (.spC (.spT (.lf 269747965 594110257) (.lf 319701291 711500574)) (.spT (.lf 276482257 597627783) (.lf 329206781 715936469)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_31 :
    evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 493907647 1175558829) (.lf 585372026 1413366214)) (.spT (.lf 527333720 1191851499) (.lf 624988113 1431104761))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_32 :
    evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 968892917 2374251484) (.lf 968892917 2374251484)) (.lf 1137782508 2836475628)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_bot_s0_4 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 32)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 32)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 7808467 16431684) (.lf 9518893 20001269)) (.spT (.lf 7793276 16383071) (.lf 9500374 19945711))) (.lf 12911462 27135317)) (.spT (.spC (.spT (.lf 7778077 16310523) (.lf 9481846 19903254)) (.spT (.lf 7766705 16264947) (.lf 9467983 19852426))) (.lf 12886281 27040888))) (.spC (.spT (.spC (.spT (.lf 7751545 16218272) (.lf 9449503 19798748)) (.spT (.lf 7736420 16179164) (.lf 9431065 19752653))) (.lf 12854854 26946632)) (.spT (.spC (.spT (.lf 7721325 16133716) (.lf 9412662 19700233)) (.spT (.lf 7710003 16056226) (.lf 9398861 19654228))) (.lf 12829772 26852572)))) (.spC (.spC (.spT (.spC (.spT (.lf 7698725 16018353) (.lf 9385113 19611091)) (.spT (.lf 7683659 15974877) (.lf 9366747 19560584))) (.lf 12804737 26758658)) (.spT (.spC (.spT (.lf 7668667 15931384) (.lf 9348470 19510095)) (.spT (.lf 7653630 15892575) (.lf 9330140 19464270))) (.lf 12779753 26671211))) (.spC (.spT (.spC (.spT (.lf 7609790 15850271) (.lf 9321082 19418497)) (.spT (.lf 7594854 15775199) (.lf 9302787 19372761))) (.lf 12754816 26583934)) (.spT (.spC (.spT (.lf 7551184 15733041) (.lf 9293765 19327114)) (.spT (.lf 7536349 15694454) (.lf 9275506 19281467))) (.lf 12729929 26496828))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 7525300 15656981) (.lf 9261908 19238734)) (.spT (.lf 7510486 15582343) (.lf 9243676 19193154))) (.lf 12711266 26416169)) (.spT (.spC (.spT (.lf 7499490 15553968) (.lf 9230142 19159493)) (.spT (.lf 7484698 15506464) (.lf 9211936 19104876))) (.lf 12692655 26335522))) (.spC (.spT (.spC (.spT (.lf 7470122 15477368) (.lf 9193997 19068772)) (.spT (.lf 7462741 15435491) (.lf 9184912 19023348))) (.lf 12667937 26248997)) (.spT (.spC (.spT (.lf 7455546 15405325) (.lf 9176057 18989723)) (.spT (.lf 7441126 15363450) (.lf 9158309 18940914))) (.lf 12643219 26174843)))) (.spC (.spC (.spT (.spC (.spT (.lf 7426649 15329487) (.lf 9140491 18899992)) (.spT (.lf 7419452 15293090) (.lf 9131634 18860135))) (.lf 12618622 26088847)) (.spT (.spC (.spT (.lf 7333822 15184133) (.lf 9113876 18815443)) (.spT (.lf 7397835 15152265) (.lf 9105028 18780049))) (.lf 12606311 26014982))) (.spC (.spT (.spC (.spT (.lf 7319499 15113796) (.lf 9096076 18738013)) (.spT (.lf 7305286 15081093) (.lf 9078414 18698273))) (.lf 12581689 25941153)) (.spT (.spC (.spT (.lf 7294595 15045382) (.lf 9065128 18657269)) (.spT (.lf 7280403 15008318) (.lf 9047492 18613178))) (.lf 12563277 25867504)))))) = true) ∧
    (evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 27348227 62307876) (.lf 27348227 62307876)) (.spC (.lf 27029607 60475811) (.lf 27029607 60475811))) (.spC (.spC (.lf 26768191 59037612) (.lf 26768191 59037612)) (.spC (.lf 26611956 57891892) (.lf 26611956 57891892)))) (.spC (.spC (.spC (.lf 26536715 56946498) (.lf 26536715 56946498)) (.spC (.lf 26510826 56169814) (.lf 26510826 56169814))) (.spC (.spC (.lf 26510826 55522577) (.lf 26510826 55522577)) (.spC (.lf 26562605 55004787) (.lf 26562605 55004787))))) = true) ∧
    (evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 45615984 104146349) (.lf 45615984 104146349)) (.spC (.lf 45660531 102542662) (.lf 45660531 102542662))) (.spC (.spC (.lf 45839068 101356493) (.lf 45839068 101356493)) (.spC (.lf 46063549 100413672) (.lf 46063549 100413672)))) (.spC (.spC (.spC (.lf 46330663 99689816) (.lf 46330663 99689816)) (.spC (.lf 46603196 99144750) (.lf 46603196 99144750))) (.spC (.spC (.lf 46990579 98733072) (.lf 46990579 98733072)) (.spC (.lf 47359133 98456657) (.lf 47359133 98456657))))) = true) ∧
    (evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 81922409 188198524) (.lf 81922409 188198524)) (.spC (.lf 82888096 187071890) (.lf 82888096 187071890))) (.spC (.spC (.lf 83780610 186419528) (.lf 83780610 186419528)) (.lf 84274405 186090331))) (.spC (.spC (.lf 86275537 185575420) (.lf 86275537 185575420)) (.spC (.lf 88276993 185575420) (.lf 88276993 185575420)))) = true) ∧
    (evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.lf 155220909 357793477) (.lf 155220909 357793477)) (.spC (.lf 160153450 358101761) (.lf 160153450 358101761))) (.spC (.spC (.lf 165080719 359353505) (.lf 165080719 359353505)) (.spC (.lf 169657214 360824522) (.lf 169657214 360824522)))) = true) ∧
    (evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 251627450 587149953) (.lf 298225126 703644143)) (.spT (.lf 259923319 589933771) (.lf 309490091 707201501))) (.spC (.spT (.lf 269747965 594110257) (.lf 319701291 711500574)) (.spT (.lf 276482257 597627783) (.lf 329206781 715936469)))) = true) ∧
    (evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 493907647 1175558829) (.lf 585372026 1413366214)) (.spT (.lf 527333720 1191851499) (.lf 624988113 1431104761))) = true) ∧
    (evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 968892917 2374251484) (.lf 968892917 2374251484)) (.lf 1137782508 2836475628)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 32)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 32)) (B.zero)))) = true) :=
  ⟨c4_B13_sub_25, c4_B13_sub_26, c4_B13_sub_27, c4_B13_sub_28, c4_B13_sub_29, c4_B13_sub_30, c4_B13_sub_31, c4_B13_sub_32, c4_B13_bot_s0_4⟩

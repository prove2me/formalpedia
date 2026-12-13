-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B6_P01_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:20:30.919026+00:00
-- url     : https://prove2.me/submissions/1c7ec756-2df8-4f21-93d6-2c74e0a8ff9c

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
import Definitions.hex_81.hex_f8.Def_YuHalf_Cert_Data_C4_B6_Base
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

private theorem c4_B6_sub_28_p0 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9914126 14903206) (.lf 12085792 18207914)) (.spT (.lf 9904482 14871150) (.lf 12074035 18172645))) (.lf 16393213 24704315)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_28_p1 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩ ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9875531 14873587) (.lf 12038743 18118404)) (.spT (.lf 9865906 14841549) (.lf 12027009 18083203))) (.lf 16361226 24624348)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_28_p2 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9837049 14795724) (.lf 11991831 18027897)) (.spT (.lf 9780645 14716951) (.lf 11980120 17992765))) (.lf 16329301 24544568)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_28_p3 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩ ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9761551 14686220) (.lf 11956733 17955639)) (.spT (.lf 9742486 14657576) (.lf 11933380 17920610))) (.lf 16281508 24464913)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_28_p4 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9718653 14575263) (.lf 11904188 17876815)) (.spT (.lf 9699634 14535133) (.lf 11880892 17830224))) (.lf 16241680 24393462)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_28_p5 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩ ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9690199 14499387) (.lf 11869335 17791273)) (.spT (.lf 9671217 14470960) (.lf 11846084 17756397))) (.lf 16209989 24330080)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_28_p6 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9647686 14431365) (.lf 11817262 17708809)) (.spT (.lf 9628751 14403007) (.lf 11794068 17674018))) (.lf 16170548 24243304)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_28_p7 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9596399 14367468) (.lf 11782629 17635306)) (.spT (.lf 9577546 14316197) (.lf 11759481 17600583))) (.lf 16138996 24180199)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_28_p8 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9535804 14281715) (.lf 11736375 17559648)) (.spT (.lf 9517033 14247737) (.lf 11713272 17519218))) (.lf 16107284 24109008)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_28_p9 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩ ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9498463 14204346) (.lf 11690416 17492276)) (.spT (.lf 9479729 14164715) (.lf 11667358 17446160))) (.lf 16075856 24046150)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_28_p10 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9461232 14113689) (.lf 11644593 17411474)) (.spT (.lf 9415745 14067933) (.lf 11644593 17388461))) (.lf 16044488 23975573)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_28_p11 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9411952 14050799) (.lf 11611854 17339312)) (.spT (.lf 9380085 13997274) (.lf 11600492 17305226))) (.lf 16013182 23912961)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_28_p12 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9360966 13968961) (.lf 11576847 17270172)) (.spT (.lf 9342825 13941705) (.lf 11554411 17236518))) (.lf 15982058 23842871)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_28_p13 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩ ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9333648 13910059) (.lf 11543062 17201635)) (.spT (.lf 9315542 13882856) (.lf 11520670 17168047))) (.lf 15950873 23772706)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_28_p14 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9306400 13847924) (.lf 11509365 17129892)) (.spT (.lf 9243459 13775903) (.lf 11487017 17096369))) (.lf 15919750 23710489)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_28_p15 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9225423 13744315) (.lf 11464603 17058301)) (.spT (.lf 9207474 13717305) (.lf 11442298 17024844))) (.lf 15888687 23648363)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_28 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9914126 14903206) (.lf 12085792 18207914)) (.spT (.lf 9904482 14871150) (.lf 12074035 18172645))) (.lf 16393213 24704315)) (.spT (.spC (.spT (.lf 9875531 14873587) (.lf 12038743 18118404)) (.spT (.lf 9865906 14841549) (.lf 12027009 18083203))) (.lf 16361226 24624348))) (.spC (.spT (.spC (.spT (.lf 9837049 14795724) (.lf 11991831 18027897)) (.spT (.lf 9780645 14716951) (.lf 11980120 17992765))) (.lf 16329301 24544568)) (.spT (.spC (.spT (.lf 9761551 14686220) (.lf 11956733 17955639)) (.spT (.lf 9742486 14657576) (.lf 11933380 17920610))) (.lf 16281508 24464913)))) (.spC (.spC (.spT (.spC (.spT (.lf 9718653 14575263) (.lf 11904188 17876815)) (.spT (.lf 9699634 14535133) (.lf 11880892 17830224))) (.lf 16241680 24393462)) (.spT (.spC (.spT (.lf 9690199 14499387) (.lf 11869335 17791273)) (.spT (.lf 9671217 14470960) (.lf 11846084 17756397))) (.lf 16209989 24330080))) (.spC (.spT (.spC (.spT (.lf 9647686 14431365) (.lf 11817262 17708809)) (.spT (.lf 9628751 14403007) (.lf 11794068 17674018))) (.lf 16170548 24243304)) (.spT (.spC (.spT (.lf 9596399 14367468) (.lf 11782629 17635306)) (.spT (.lf 9577546 14316197) (.lf 11759481 17600583))) (.lf 16138996 24180199))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9535804 14281715) (.lf 11736375 17559648)) (.spT (.lf 9517033 14247737) (.lf 11713272 17519218))) (.lf 16107284 24109008)) (.spT (.spC (.spT (.lf 9498463 14204346) (.lf 11690416 17492276)) (.spT (.lf 9479729 14164715) (.lf 11667358 17446160))) (.lf 16075856 24046150))) (.spC (.spT (.spC (.spT (.lf 9461232 14113689) (.lf 11644593 17411474)) (.spT (.lf 9415745 14067933) (.lf 11644593 17388461))) (.lf 16044488 23975573)) (.spT (.spC (.spT (.lf 9411952 14050799) (.lf 11611854 17339312)) (.spT (.lf 9380085 13997274) (.lf 11600492 17305226))) (.lf 16013182 23912961)))) (.spC (.spC (.spT (.spC (.spT (.lf 9360966 13968961) (.lf 11576847 17270172)) (.spT (.lf 9342825 13941705) (.lf 11554411 17236518))) (.lf 15982058 23842871)) (.spT (.spC (.spT (.lf 9333648 13910059) (.lf 11543062 17201635)) (.spT (.lf 9315542 13882856) (.lf 11520670 17168047))) (.lf 15950873 23772706))) (.spC (.spT (.spC (.spT (.lf 9306400 13847924) (.lf 11509365 17129892)) (.spT (.lf 9243459 13775903) (.lf 11487017 17096369))) (.lf 15919750 23710489)) (.spT (.spC (.spT (.lf 9225423 13744315) (.lf 11464603 17058301)) (.spT (.lf 9207474 13717305) (.lf 11442298 17024844))) (.lf 15888687 23648363)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩) (by decide +kernel) c4_B6_sub_28_p0 c4_B6_sub_28_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩) (by decide +kernel) c4_B6_sub_28_p2 c4_B6_sub_28_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩) (by decide +kernel) c4_B6_sub_28_p4 c4_B6_sub_28_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩) (by decide +kernel) c4_B6_sub_28_p6 c4_B6_sub_28_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩) (by decide +kernel) c4_B6_sub_28_p8 c4_B6_sub_28_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩) (by decide +kernel) c4_B6_sub_28_p10 c4_B6_sub_28_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩) (by decide +kernel) c4_B6_sub_28_p12 c4_B6_sub_28_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩) (by decide +kernel) c4_B6_sub_28_p14 c4_B6_sub_28_p15))))

private theorem c4_B6_sub_29_p0 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 35513957 56222463) (.lf 35513957 56222463)) (.spC (.lf 35202734 55461697) (.lf 35202734 55461697))) (.spC (.spC (.lf 34862272 54711879) (.lf 34862272 54711879)) (.spC (.lf 34658796 54101450) (.lf 34658796 54101450)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_29_p1 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 34423354 53494889) (.lf 34423354 53494889)) (.spC (.lf 34255762 52992113) (.lf 34255762 52992113))) (.spC (.spC (.lf 34122210 52558331) (.lf 34122210 52558331)) (.spC (.lf 33989180 52159241) (.lf 33989180 52159241)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_29_p2 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 33880966 51812892) (.lf 33880966 51812892)) (.spC (.lf 33798370 51515545) (.lf 33798370 51515545))) (.spC (.spC (.lf 33732422 51218843) (.lf 33732422 51218843)) (.spC (.lf 33683057 50972020) (.lf 33683057 50972020)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_29_p3 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 33633821 50725934) (.lf 33633821 50725934)) (.spC (.lf 33617382 50545107) (.lf 33617382 50545107))) (.spC (.spC (.lf 33601072 50364857) (.lf 33601072 50364857)) (.spC (.lf 33584665 50184382) (.lf 33584665 50184382)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_29 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 35513957 56222463) (.lf 35513957 56222463)) (.spC (.lf 35202734 55461697) (.lf 35202734 55461697))) (.spC (.spC (.lf 34862272 54711879) (.lf 34862272 54711879)) (.spC (.lf 34658796 54101450) (.lf 34658796 54101450)))) (.spC (.spC (.spC (.lf 34423354 53494889) (.lf 34423354 53494889)) (.spC (.lf 34255762 52992113) (.lf 34255762 52992113))) (.spC (.spC (.lf 34122210 52558331) (.lf 34122210 52558331)) (.spC (.lf 33989180 52159241) (.lf 33989180 52159241))))) (.spC (.spC (.spC (.spC (.lf 33880966 51812892) (.lf 33880966 51812892)) (.spC (.lf 33798370 51515545) (.lf 33798370 51515545))) (.spC (.spC (.lf 33732422 51218843) (.lf 33732422 51218843)) (.spC (.lf 33683057 50972020) (.lf 33683057 50972020)))) (.spC (.spC (.spC (.lf 33633821 50725934) (.lf 33633821 50725934)) (.spC (.lf 33617382 50545107) (.lf 33617382 50545107))) (.spC (.spC (.lf 33601072 50364857) (.lf 33601072 50364857)) (.spC (.lf 33584665 50184382) (.lf 33584665 50184382)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩) (by decide +kernel) c4_B6_sub_29_p0 c4_B6_sub_29_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩) (by decide +kernel) c4_B6_sub_29_p2 c4_B6_sub_29_p3))

private theorem c4_B6_sub_30_p0 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.lf 58946026 93712246) (.lf 58946026 93712246)) (.spC (.lf 58773501 92964638) (.lf 58773501 92964638))) (.spC (.spC (.lf 58773669 92505861) (.lf 58773669 92505861)) (.spC (.lf 58716329 92018469) (.lf 58716329 92018469)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_30_p1 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.lf 58716329 91589369) (.lf 58716329 91589369)) (.spC (.lf 58773725 91273690) (.lf 58773725 91273690))) (.spC (.spC (.lf 58831009 91015631) (.lf 58831009 91015631)) (.spC (.lf 58917271 90785598) (.lf 58917271 90785598)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_30_p2 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.lf 59001855 90553979) (.spT (.lf 50729477 77612212) (.lf 59030664 90525170))) (.spC (.spT (.lf 50779042 77541948) (.lf 59088339 90467522)) (.spT (.lf 50828655 77442722) (.lf 59146071 90380925)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_30_p3 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 50647052 77372236) (.lf 59203859 90323080)) (.spT (.lf 50696536 77070247) (.lf 59261704 90265236))) (.spC (.spT (.lf 50770859 77224832) (.lf 59348584 90207335)) (.spT (.lf 50820440 77154196) (.lf 59406541 90149377)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_30_p4 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 50869491 76880307) (.lf 59463879 90120312)) (.spT (.lf 50944079 76831830) (.lf 59551070 90091248))) (.spC (.spT (.lf 50785803 77016262) (.lf 59638374 90062156)) (.spT (.lf 50835398 76974402) (.lf 59696615 90033036)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_30_p5 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 50909889 76926004) (.lf 59784090 90003773)) (.spT (.lf 50984537 76906828) (.lf 59871750 90003773))) (.spC (.spT (.lf 51059307 76887650) (.lf 59959553 90003802)) (.spT (.lf 51134137 76839136) (.lf 60047427 89974510)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_30 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 58946026 93712246) (.lf 58946026 93712246)) (.spC (.lf 58773501 92964638) (.lf 58773501 92964638))) (.spC (.spC (.lf 58773669 92505861) (.lf 58773669 92505861)) (.spC (.lf 58716329 92018469) (.lf 58716329 92018469)))) (.spC (.spC (.spC (.lf 58716329 91589369) (.lf 58716329 91589369)) (.spC (.lf 58773725 91273690) (.lf 58773725 91273690))) (.spC (.spC (.lf 58831009 91015631) (.lf 58831009 91015631)) (.spC (.lf 58917271 90785598) (.lf 58917271 90785598))))) (.spC (.spC (.spC (.spC (.lf 59001855 90553979) (.spT (.lf 50729477 77612212) (.lf 59030664 90525170))) (.spC (.spT (.lf 50779042 77541948) (.lf 59088339 90467522)) (.spT (.lf 50828655 77442722) (.lf 59146071 90380925)))) (.spC (.spC (.spT (.lf 50647052 77372236) (.lf 59203859 90323080)) (.spT (.lf 50696536 77070247) (.lf 59261704 90265236))) (.spC (.spT (.lf 50770859 77224832) (.lf 59348584 90207335)) (.spT (.lf 50820440 77154196) (.lf 59406541 90149377))))) (.spC (.spC (.spC (.spT (.lf 50869491 76880307) (.lf 59463879 90120312)) (.spT (.lf 50944079 76831830) (.lf 59551070 90091248))) (.spC (.spT (.lf 50785803 77016262) (.lf 59638374 90062156)) (.spT (.lf 50835398 76974402) (.lf 59696615 90033036)))) (.spC (.spC (.spT (.lf 50909889 76926004) (.lf 59784090 90003773)) (.spT (.lf 50984537 76906828) (.lf 59871750 90003773))) (.spC (.spT (.lf 51059307 76887650) (.lf 59959553 90003802)) (.spT (.lf 51134137 76839136) (.lf 60047427 89974510))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩) (by decide +kernel) c4_B6_sub_30_p0 c4_B6_sub_30_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩) (by decide +kernel) c4_B6_sub_30_p2 c4_B6_sub_30_p3) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩) (by decide +kernel) c4_B6_sub_30_p4 c4_B6_sub_30_p5)))

private theorem c4_B6_sub_31_p0 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 89867455 143501671) (.lf 105532425 169060305)) (.spT (.lf 90130996 143117240) (.lf 105841904 168750826))) (.spC (.spT (.lf 90483762 142809784) (.lf 106256161 168543698)) (.spT (.lf 90837906 142553111) (.lf 106672037 168387744)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_31_p1 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 91192919 142346310) (.lf 107088932 168281910)) (.spT (.lf 91549839 142244800) (.lf 107508067 168281910))) (.spC (.spT (.lf 91997957 143013764) (.lf 108034298 168334302)) (.spT (.lf 92358027 142967516) (.lf 108457133 168387157)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_31_p2 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 91957161 142144065) (.lf 108986265 168539176)) (.spT (.lf 92316720 142147394) (.lf 109412409 168645712))) (.spC (.spT (.lf 92814822 142648603) (.lf 110002752 168860197)) (.spT (.lf 93178090 142761284) (.lf 110433291 169075466)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_31_p3 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 93678525 142836349) (.lf 111026400 169291859)) (.spT (.lf 94045173 142950078) (.lf 111460945 169509131))) (.spC (.spT (.lf 94504381 143037667) (.lf 112005193 169726404)) (.spT (.lf 94920904 143194291) (.lf 112498849 170000658)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_31 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 89867455 143501671) (.lf 105532425 169060305)) (.spT (.lf 90130996 143117240) (.lf 105841904 168750826))) (.spC (.spT (.lf 90483762 142809784) (.lf 106256161 168543698)) (.spT (.lf 90837906 142553111) (.lf 106672037 168387744)))) (.spC (.spC (.spT (.lf 91192919 142346310) (.lf 107088932 168281910)) (.spT (.lf 91549839 142244800) (.lf 107508067 168281910))) (.spC (.spT (.lf 91997957 143013764) (.lf 108034298 168334302)) (.spT (.lf 92358027 142967516) (.lf 108457133 168387157))))) (.spC (.spC (.spC (.spT (.lf 91957161 142144065) (.lf 108986265 168539176)) (.spT (.lf 92316720 142147394) (.lf 109412409 168645712))) (.spC (.spT (.lf 92814822 142648603) (.lf 110002752 168860197)) (.spT (.lf 93178090 142761284) (.lf 110433291 169075466)))) (.spC (.spC (.spT (.lf 93678525 142836349) (.lf 111026400 169291859)) (.spT (.lf 94045173 142950078) (.lf 111460945 169509131))) (.spC (.spT (.lf 94504381 143037667) (.lf 112005193 169726404)) (.spT (.lf 94920904 143194291) (.lf 112498849 170000658)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩) (by decide +kernel) c4_B6_sub_31_p0 c4_B6_sub_31_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩) (by decide +kernel) c4_B6_sub_31_p2 c4_B6_sub_31_p3))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9914126 14903206) (.lf 12085792 18207914)) (.spT (.lf 9904482 14871150) (.lf 12074035 18172645))) (.lf 16393213 24704315)) (.spT (.spC (.spT (.lf 9875531 14873587) (.lf 12038743 18118404)) (.spT (.lf 9865906 14841549) (.lf 12027009 18083203))) (.lf 16361226 24624348))) (.spC (.spT (.spC (.spT (.lf 9837049 14795724) (.lf 11991831 18027897)) (.spT (.lf 9780645 14716951) (.lf 11980120 17992765))) (.lf 16329301 24544568)) (.spT (.spC (.spT (.lf 9761551 14686220) (.lf 11956733 17955639)) (.spT (.lf 9742486 14657576) (.lf 11933380 17920610))) (.lf 16281508 24464913)))) (.spC (.spC (.spT (.spC (.spT (.lf 9718653 14575263) (.lf 11904188 17876815)) (.spT (.lf 9699634 14535133) (.lf 11880892 17830224))) (.lf 16241680 24393462)) (.spT (.spC (.spT (.lf 9690199 14499387) (.lf 11869335 17791273)) (.spT (.lf 9671217 14470960) (.lf 11846084 17756397))) (.lf 16209989 24330080))) (.spC (.spT (.spC (.spT (.lf 9647686 14431365) (.lf 11817262 17708809)) (.spT (.lf 9628751 14403007) (.lf 11794068 17674018))) (.lf 16170548 24243304)) (.spT (.spC (.spT (.lf 9596399 14367468) (.lf 11782629 17635306)) (.spT (.lf 9577546 14316197) (.lf 11759481 17600583))) (.lf 16138996 24180199))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9535804 14281715) (.lf 11736375 17559648)) (.spT (.lf 9517033 14247737) (.lf 11713272 17519218))) (.lf 16107284 24109008)) (.spT (.spC (.spT (.lf 9498463 14204346) (.lf 11690416 17492276)) (.spT (.lf 9479729 14164715) (.lf 11667358 17446160))) (.lf 16075856 24046150))) (.spC (.spT (.spC (.spT (.lf 9461232 14113689) (.lf 11644593 17411474)) (.spT (.lf 9415745 14067933) (.lf 11644593 17388461))) (.lf 16044488 23975573)) (.spT (.spC (.spT (.lf 9411952 14050799) (.lf 11611854 17339312)) (.spT (.lf 9380085 13997274) (.lf 11600492 17305226))) (.lf 16013182 23912961)))) (.spC (.spC (.spT (.spC (.spT (.lf 9360966 13968961) (.lf 11576847 17270172)) (.spT (.lf 9342825 13941705) (.lf 11554411 17236518))) (.lf 15982058 23842871)) (.spT (.spC (.spT (.lf 9333648 13910059) (.lf 11543062 17201635)) (.spT (.lf 9315542 13882856) (.lf 11520670 17168047))) (.lf 15950873 23772706))) (.spC (.spT (.spC (.spT (.lf 9306400 13847924) (.lf 11509365 17129892)) (.spT (.lf 9243459 13775903) (.lf 11487017 17096369))) (.lf 15919750 23710489)) (.spT (.spC (.spT (.lf 9225423 13744315) (.lf 11464603 17058301)) (.spT (.lf 9207474 13717305) (.lf 11442298 17024844))) (.lf 15888687 23648363)))))) = true) ∧
    (evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 35513957 56222463) (.lf 35513957 56222463)) (.spC (.lf 35202734 55461697) (.lf 35202734 55461697))) (.spC (.spC (.lf 34862272 54711879) (.lf 34862272 54711879)) (.spC (.lf 34658796 54101450) (.lf 34658796 54101450)))) (.spC (.spC (.spC (.lf 34423354 53494889) (.lf 34423354 53494889)) (.spC (.lf 34255762 52992113) (.lf 34255762 52992113))) (.spC (.spC (.lf 34122210 52558331) (.lf 34122210 52558331)) (.spC (.lf 33989180 52159241) (.lf 33989180 52159241))))) (.spC (.spC (.spC (.spC (.lf 33880966 51812892) (.lf 33880966 51812892)) (.spC (.lf 33798370 51515545) (.lf 33798370 51515545))) (.spC (.spC (.lf 33732422 51218843) (.lf 33732422 51218843)) (.spC (.lf 33683057 50972020) (.lf 33683057 50972020)))) (.spC (.spC (.spC (.lf 33633821 50725934) (.lf 33633821 50725934)) (.spC (.lf 33617382 50545107) (.lf 33617382 50545107))) (.spC (.spC (.lf 33601072 50364857) (.lf 33601072 50364857)) (.spC (.lf 33584665 50184382) (.lf 33584665 50184382)))))) = true) ∧
    (evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 58946026 93712246) (.lf 58946026 93712246)) (.spC (.lf 58773501 92964638) (.lf 58773501 92964638))) (.spC (.spC (.lf 58773669 92505861) (.lf 58773669 92505861)) (.spC (.lf 58716329 92018469) (.lf 58716329 92018469)))) (.spC (.spC (.spC (.lf 58716329 91589369) (.lf 58716329 91589369)) (.spC (.lf 58773725 91273690) (.lf 58773725 91273690))) (.spC (.spC (.lf 58831009 91015631) (.lf 58831009 91015631)) (.spC (.lf 58917271 90785598) (.lf 58917271 90785598))))) (.spC (.spC (.spC (.spC (.lf 59001855 90553979) (.spT (.lf 50729477 77612212) (.lf 59030664 90525170))) (.spC (.spT (.lf 50779042 77541948) (.lf 59088339 90467522)) (.spT (.lf 50828655 77442722) (.lf 59146071 90380925)))) (.spC (.spC (.spT (.lf 50647052 77372236) (.lf 59203859 90323080)) (.spT (.lf 50696536 77070247) (.lf 59261704 90265236))) (.spC (.spT (.lf 50770859 77224832) (.lf 59348584 90207335)) (.spT (.lf 50820440 77154196) (.lf 59406541 90149377))))) (.spC (.spC (.spC (.spT (.lf 50869491 76880307) (.lf 59463879 90120312)) (.spT (.lf 50944079 76831830) (.lf 59551070 90091248))) (.spC (.spT (.lf 50785803 77016262) (.lf 59638374 90062156)) (.spT (.lf 50835398 76974402) (.lf 59696615 90033036)))) (.spC (.spC (.spT (.lf 50909889 76926004) (.lf 59784090 90003773)) (.spT (.lf 50984537 76906828) (.lf 59871750 90003773))) (.spC (.spT (.lf 51059307 76887650) (.lf 59959553 90003802)) (.spT (.lf 51134137 76839136) (.lf 60047427 89974510))))))) = true) ∧
    (evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 89867455 143501671) (.lf 105532425 169060305)) (.spT (.lf 90130996 143117240) (.lf 105841904 168750826))) (.spC (.spT (.lf 90483762 142809784) (.lf 106256161 168543698)) (.spT (.lf 90837906 142553111) (.lf 106672037 168387744)))) (.spC (.spC (.spT (.lf 91192919 142346310) (.lf 107088932 168281910)) (.spT (.lf 91549839 142244800) (.lf 107508067 168281910))) (.spC (.spT (.lf 91997957 143013764) (.lf 108034298 168334302)) (.spT (.lf 92358027 142967516) (.lf 108457133 168387157))))) (.spC (.spC (.spC (.spT (.lf 91957161 142144065) (.lf 108986265 168539176)) (.spT (.lf 92316720 142147394) (.lf 109412409 168645712))) (.spC (.spT (.lf 92814822 142648603) (.lf 110002752 168860197)) (.spT (.lf 93178090 142761284) (.lf 110433291 169075466)))) (.spC (.spC (.spT (.lf 93678525 142836349) (.lf 111026400 169291859)) (.spT (.lf 94045173 142950078) (.lf 111460945 169509131))) (.spC (.spT (.lf 94504381 143037667) (.lf 112005193 169726404)) (.spT (.lf 94920904 143194291) (.lf 112498849 170000658)))))) = true) :=
  ⟨c4_B6_sub_28, c4_B6_sub_29, c4_B6_sub_30, c4_B6_sub_31⟩

-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2a_P01_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:24:13.488286+00:00
-- url     : https://prove2.me/submissions/30de5398-2fdf-4d2d-8ad9-2f51248ba1aa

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
import Definitions.hex_5b.hex_2f.Def_YuHalf_Cert_Data_C4_B2a_Base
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

private theorem c4_B2a_sub_36_p0 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423209997225082572449512868020224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9690280 9690280) (.lf 10247987 11590350)) (.spT (.lf 9675884 9675884) (.lf 10237975 11575331))) (.lf 15963950 15963950)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_36_p1 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209997225082572449512868020224, 0, true⟩ ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9661546 9661546) (.lf 10223441 11561419)) (.spT (.lf 9647267 9647267) (.lf 10213472 11546466))) (.lf 15939396 15939396)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_36_p2 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20988650 20988650) (.lf 21978317 24926734)) (.spT (.lf 20967394 20967394) (.lf 21956833 24894508))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_36_p3 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩ ⟨6277101735386680763835789423210016567895686283579663319040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9633045 9633045) (.lf 10198515 11530201)) (.spT (.lf 9618881 9618881) (.lf 10183584 11515269))) (.lf 15915068 15915068)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_36_p4 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423210016567895686283579663319040, 0, true⟩ ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9604775 9604775) (.lf 10178628 11505038)) (.spT (.lf 9590725 9590725) (.lf 10158748 11485158))) (.lf 15890962 15890962)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_36_p5 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩ ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20946358 20946358) (.lf 21946154 24878735)) (.spT (.lf 20925538 20925538) (.lf 21935433 24857293))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_36_p6 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423210035910708800117646458617856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9576732 9576732) (.lf 10153812 11476354)) (.spT (.lf 9562795 9562795) (.lf 10133980 11456522))) (.lf 15867076 15867076)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_36_p7 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423210035910708800117646458617856, 0, true⟩ ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9548914 9548914) (.lf 10124084 11447235)) (.spT (.lf 9535088 9535088) (.lf 10109239 11427442))) (.lf 15843406 15843406)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_36_p8 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20904931 20904931) (.lf 21914038 24834308)) (.spT (.lf 20884535 20884535) (.lf 21892648 24802223))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_36_p9 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩ ⟨6277101735386680763835789423210055253521913951713253916672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9521318 9521318) (.lf 10099996 11416094)) (.spT (.lf 9507603 9507603) (.lf 10085245 11396425))) (.lf 15819950 15819950)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_36_p10 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423210055253521913951713253916672, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9493942 9493942) (.lf 10080251 11387142)) (.spT (.lf 9480335 9480335) (.lf 10060620 11367512))) (.lf 15796706 15796706)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_36_p11 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20864347 20864347) (.lf 21881900 24792189)) (.spT (.lf 20844365 20844365) (.lf 21860563 24760182))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_36 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9690280 9690280) (.lf 10247987 11590350)) (.spT (.lf 9675884 9675884) (.lf 10237975 11575331))) (.lf 15963950 15963950)) (.spT (.spC (.spT (.lf 9661546 9661546) (.lf 10223441 11561419)) (.spT (.lf 9647267 9647267) (.lf 10213472 11546466))) (.lf 15939396 15939396))) (.spC (.spT (.lf 20988650 20988650) (.lf 21978317 24926734)) (.spT (.lf 20967394 20967394) (.lf 21956833 24894508)))) (.spT (.spC (.spT (.spC (.spT (.lf 9633045 9633045) (.lf 10198515 11530201)) (.spT (.lf 9618881 9618881) (.lf 10183584 11515269))) (.lf 15915068 15915068)) (.spT (.spC (.spT (.lf 9604775 9604775) (.lf 10178628 11505038)) (.spT (.lf 9590725 9590725) (.lf 10158748 11485158))) (.lf 15890962 15890962))) (.spC (.spT (.lf 20946358 20946358) (.lf 21946154 24878735)) (.spT (.lf 20925538 20925538) (.lf 21935433 24857293))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9576732 9576732) (.lf 10153812 11476354)) (.spT (.lf 9562795 9562795) (.lf 10133980 11456522))) (.lf 15867076 15867076)) (.spT (.spC (.spT (.lf 9548914 9548914) (.lf 10124084 11447235)) (.spT (.lf 9535088 9535088) (.lf 10109239 11427442))) (.lf 15843406 15843406))) (.spC (.spT (.lf 20904931 20904931) (.lf 21914038 24834308)) (.spT (.lf 20884535 20884535) (.lf 21892648 24802223)))) (.spT (.spC (.spT (.spC (.spT (.lf 9521318 9521318) (.lf 10099996 11416094)) (.spT (.lf 9507603 9507603) (.lf 10085245 11396425))) (.lf 15819950 15819950)) (.spT (.spC (.spT (.lf 9493942 9493942) (.lf 10080251 11387142)) (.spT (.lf 9480335 9480335) (.lf 10060620 11367512))) (.lf 15796706 15796706))) (.spC (.spT (.lf 20864347 20864347) (.lf 21881900 24792189)) (.spT (.lf 20844365 20844365) (.lf 21860563 24760182)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209997225082572449512868020224, 0, true⟩) (by decide +kernel) c4_B2a_sub_36_p0 c4_B2a_sub_36_p1) c4_B2a_sub_36_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210016567895686283579663319040, 0, true⟩) (by decide +kernel) c4_B2a_sub_36_p3 c4_B2a_sub_36_p4) c4_B2a_sub_36_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210035910708800117646458617856, 0, true⟩) (by decide +kernel) c4_B2a_sub_36_p6 c4_B2a_sub_36_p7) c4_B2a_sub_36_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210055253521913951713253916672, 0, true⟩) (by decide +kernel) c4_B2a_sub_36_p9 c4_B2a_sub_36_p10) c4_B2a_sub_36_p11)))

private theorem c4_B2a_sub_37_p0 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210074596335027785780049215488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9466782 9466782) (.lf 10050227 11356264)) (.spT (.lf 9453283 9453283) (.lf 10040407 11341535))) (.lf 15773671 15773671)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_37_p1 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423210074596335027785780049215488, 0, true⟩ ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9439837 9439837) (.lf 10026038 11326389)) (.spT (.lf 9426445 9426445) (.lf 10021150 11316613))) (.lf 15750842 15750842)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_37_p2 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20824587 20824587) (.lf 21852608 24750008)) (.spT (.lf 20805008 20805008) (.lf 21831257 24728658))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_37_p3 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩ ⟨6277101735386680763835789423210093939148141619846844514304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9413104 9413104) (.lf 10006492 11299245)) (.spT (.lf 9399816 9399816) (.lf 9991848 11284601))) (.lf 15728217 15728217)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_37_p4 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423210093939148141619846844514304, 0, true⟩ ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9386580 9386580) (.lf 9982100 11273006)) (.spT (.lf 9373396 9373396) (.lf 9972352 11258384))) (.lf 15705794 15705794)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_37_p5 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩ ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20785628 20785628) (.lf 21809984 24703215)) (.spT (.lf 20766444 20766444) (.lf 21809984 24692555))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_37_p6 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423210113281961255453913639813120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9360263 9360263) (.lf 9952889 11243554)) (.spT (.lf 9347182 9347182) (.lf 9948024 11228961))) (.lf 15683570 15683570)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_37_p7 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423210113281961255453913639813120, 0, true⟩ ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9334151 9334151) (.lf 9928602 11213705)) (.spT (.lf 9321170 9321170) (.lf 9918887 11203990))) (.lf 15661543 15661543)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_37_p8 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20747454 20747454) (.lf 21780689 24661069)) (.spT (.lf 20728654 20728654) (.lf 21770028 24639746))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_37_p9 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩ ⟨6277101735386680763835789423210132624774369287980435111936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9308240 9308240) (.lf 9908878 11188936)) (.spT (.lf 9295360 9295360) (.lf 9899201 11174421))) (.lf 15639710 15639710)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_37_p10 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423210132624774369287980435111936, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9282530 9282530) (.lf 9889618 11160607)) (.spT (.lf 9269748 9269748) (.lf 9879960 11150949))) (.lf 15618070 15618070)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_37_p11 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20710044 20710044) (.lf 21759471 24627937)) (.spT (.lf 20691620 20691620) (.lf 21748831 24606656))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_37 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9466782 9466782) (.lf 10050227 11356264)) (.spT (.lf 9453283 9453283) (.lf 10040407 11341535))) (.lf 15773671 15773671)) (.spT (.spC (.spT (.lf 9439837 9439837) (.lf 10026038 11326389)) (.spT (.lf 9426445 9426445) (.lf 10021150 11316613))) (.lf 15750842 15750842))) (.spC (.spT (.lf 20824587 20824587) (.lf 21852608 24750008)) (.spT (.lf 20805008 20805008) (.lf 21831257 24728658)))) (.spT (.spC (.spT (.spC (.spT (.lf 9413104 9413104) (.lf 10006492 11299245)) (.spT (.lf 9399816 9399816) (.lf 9991848 11284601))) (.lf 15728217 15728217)) (.spT (.spC (.spT (.lf 9386580 9386580) (.lf 9982100 11273006)) (.spT (.lf 9373396 9373396) (.lf 9972352 11258384))) (.lf 15705794 15705794))) (.spC (.spT (.lf 20785628 20785628) (.lf 21809984 24703215)) (.spT (.lf 20766444 20766444) (.lf 21809984 24692555))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9360263 9360263) (.lf 9952889 11243554)) (.spT (.lf 9347182 9347182) (.lf 9948024 11228961))) (.lf 15683570 15683570)) (.spT (.spC (.spT (.lf 9334151 9334151) (.lf 9928602 11213705)) (.spT (.lf 9321170 9321170) (.lf 9918887 11203990))) (.lf 15661543 15661543))) (.spC (.spT (.lf 20747454 20747454) (.lf 21780689 24661069)) (.spT (.lf 20728654 20728654) (.lf 21770028 24639746)))) (.spT (.spC (.spT (.spC (.spT (.lf 9308240 9308240) (.lf 9908878 11188936)) (.spT (.lf 9295360 9295360) (.lf 9899201 11174421))) (.lf 15639710 15639710)) (.spT (.spC (.spT (.lf 9282530 9282530) (.lf 9889618 11160607)) (.spT (.lf 9269748 9269748) (.lf 9879960 11150949))) (.lf 15618070 15618070))) (.spC (.spT (.lf 20710044 20710044) (.lf 21759471 24627937)) (.spT (.lf 20691620 20691620) (.lf 21748831 24606656)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210074596335027785780049215488, 0, true⟩) (by decide +kernel) c4_B2a_sub_37_p0 c4_B2a_sub_37_p1) c4_B2a_sub_37_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210093939148141619846844514304, 0, true⟩) (by decide +kernel) c4_B2a_sub_37_p3 c4_B2a_sub_37_p4) c4_B2a_sub_37_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210113281961255453913639813120, 0, true⟩) (by decide +kernel) c4_B2a_sub_37_p6 c4_B2a_sub_37_p7) c4_B2a_sub_37_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210132624774369287980435111936, 0, true⟩) (by decide +kernel) c4_B2a_sub_37_p9 c4_B2a_sub_37_p10) c4_B2a_sub_37_p11)))

private theorem c4_B2a_sub_38_p0 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37478157 37478157) (.lf 38926745 45106888)) (.spT (.lf 37326291 37326291) (.lf 38812813 44954978))) (.spC (.spT (.lf 37179886 37179886) (.lf 38699546 44803808)) (.spT (.lf 37038692 37038692) (.lf 38586279 44633908)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_38_p1 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36902475 36902475) (.lf 38473229 44502273)) (.spT (.lf 36771013 36771013) (.lf 38360625 44352133))) (.spC (.spT (.lf 36644099 36644099) (.lf 38267390 44221455)) (.spT (.lf 36521537 36521537) (.lf 38174055 44090786)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_38_p2 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36403142 36403142) (.lf 38063500 43961368)) (.spT (.lf 36288738 36288738) (.lf 37989230 43831395))) (.spC (.spT (.lf 36178160 36178160) (.lf 37896483 43720135)) (.spT (.lf 36071252 36071252) (.lf 37822574 43609272)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_38_p3 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 35967866 35967866) (.lf 37729935 43497975)) (.spT (.lf 35867862 35867862) (.lf 37656316 43369141))) (.spC (.spT (.lf 35771105 35771105) (.lf 37582840 43277332)) (.spT (.lf 35677471 35677471) (.lf 37509507 43185667)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_38_p4 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 35586838 35586838) (.lf 37439267 43080628)) (.spT (.lf 35499094 35499094) (.lf 37366214 43007576))) (.spC (.spT (.lf 35414129 35414129) (.lf 37293305 42879984)) (.spT (.lf 35331842 35331842) (.lf 37238729 42807216)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_38_p5 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 35252133 35252133) (.lf 37184180 42734493)) (.spT (.lf 35174909 35174909) (.lf 37111660 42643844))) (.spC (.spT (.lf 35100082 35100082) (.lf 37057342 42571395)) (.spT (.lf 35027566 35027566) (.lf 37021153 42499018)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_38_p6 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34957280 34957280) (.lf 36949405 42409323)) (.spT (.lf 34889148 34889148) (.lf 36913340 42355225))) (.spC (.spT (.lf 34823095 34823095) (.lf 36859285 42283128)) (.spT (.lf 34759051 34759051) (.lf 36805318 42211173)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_38_p7 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34696948 34696948) (.lf 36769515 42139374)) (.spT (.lf 34636721 34636721) (.lf 36733625 42085539))) (.spC (.spT (.lf 34578310 34578310) (.lf 36679834 42013837)) (.spT (.lf 34521655 34521655) (.lf 36644031 41960133)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_38 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 37478157 37478157) (.lf 38926745 45106888)) (.spT (.lf 37326291 37326291) (.lf 38812813 44954978))) (.spC (.spT (.lf 37179886 37179886) (.lf 38699546 44803808)) (.spT (.lf 37038692 37038692) (.lf 38586279 44633908)))) (.spC (.spC (.spT (.lf 36902475 36902475) (.lf 38473229 44502273)) (.spT (.lf 36771013 36771013) (.lf 38360625 44352133))) (.spC (.spT (.lf 36644099 36644099) (.lf 38267390 44221455)) (.spT (.lf 36521537 36521537) (.lf 38174055 44090786))))) (.spC (.spC (.spC (.spT (.lf 36403142 36403142) (.lf 38063500 43961368)) (.spT (.lf 36288738 36288738) (.lf 37989230 43831395))) (.spC (.spT (.lf 36178160 36178160) (.lf 37896483 43720135)) (.spT (.lf 36071252 36071252) (.lf 37822574 43609272)))) (.spC (.spC (.spT (.lf 35967866 35967866) (.lf 37729935 43497975)) (.spT (.lf 35867862 35867862) (.lf 37656316 43369141))) (.spC (.spT (.lf 35771105 35771105) (.lf 37582840 43277332)) (.spT (.lf 35677471 35677471) (.lf 37509507 43185667)))))) (.spC (.spC (.spC (.spC (.spT (.lf 35586838 35586838) (.lf 37439267 43080628)) (.spT (.lf 35499094 35499094) (.lf 37366214 43007576))) (.spC (.spT (.lf 35414129 35414129) (.lf 37293305 42879984)) (.spT (.lf 35331842 35331842) (.lf 37238729 42807216)))) (.spC (.spC (.spT (.lf 35252133 35252133) (.lf 37184180 42734493)) (.spT (.lf 35174909 35174909) (.lf 37111660 42643844))) (.spC (.spT (.lf 35100082 35100082) (.lf 37057342 42571395)) (.spT (.lf 35027566 35027566) (.lf 37021153 42499018))))) (.spC (.spC (.spC (.spT (.lf 34957280 34957280) (.lf 36949405 42409323)) (.spT (.lf 34889148 34889148) (.lf 36913340 42355225))) (.spC (.spT (.lf 34823095 34823095) (.lf 36859285 42283128)) (.spT (.lf 34759051 34759051) (.lf 36805318 42211173)))) (.spC (.spC (.spT (.lf 34696948 34696948) (.lf 36769515 42139374)) (.spT (.lf 34636721 34636721) (.lf 36733625 42085539))) (.spC (.spT (.lf 34578310 34578310) (.lf 36679834 42013837)) (.spT (.lf 34521655 34521655) (.lf 36644031 41960133))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩) (by decide +kernel) c4_B2a_sub_38_p0 c4_B2a_sub_38_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩) (by decide +kernel) c4_B2a_sub_38_p2 c4_B2a_sub_38_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩) (by decide +kernel) c4_B2a_sub_38_p4 c4_B2a_sub_38_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩) (by decide +kernel) c4_B2a_sub_38_p6 c4_B2a_sub_38_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9690280 9690280) (.lf 10247987 11590350)) (.spT (.lf 9675884 9675884) (.lf 10237975 11575331))) (.lf 15963950 15963950)) (.spT (.spC (.spT (.lf 9661546 9661546) (.lf 10223441 11561419)) (.spT (.lf 9647267 9647267) (.lf 10213472 11546466))) (.lf 15939396 15939396))) (.spC (.spT (.lf 20988650 20988650) (.lf 21978317 24926734)) (.spT (.lf 20967394 20967394) (.lf 21956833 24894508)))) (.spT (.spC (.spT (.spC (.spT (.lf 9633045 9633045) (.lf 10198515 11530201)) (.spT (.lf 9618881 9618881) (.lf 10183584 11515269))) (.lf 15915068 15915068)) (.spT (.spC (.spT (.lf 9604775 9604775) (.lf 10178628 11505038)) (.spT (.lf 9590725 9590725) (.lf 10158748 11485158))) (.lf 15890962 15890962))) (.spC (.spT (.lf 20946358 20946358) (.lf 21946154 24878735)) (.spT (.lf 20925538 20925538) (.lf 21935433 24857293))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9576732 9576732) (.lf 10153812 11476354)) (.spT (.lf 9562795 9562795) (.lf 10133980 11456522))) (.lf 15867076 15867076)) (.spT (.spC (.spT (.lf 9548914 9548914) (.lf 10124084 11447235)) (.spT (.lf 9535088 9535088) (.lf 10109239 11427442))) (.lf 15843406 15843406))) (.spC (.spT (.lf 20904931 20904931) (.lf 21914038 24834308)) (.spT (.lf 20884535 20884535) (.lf 21892648 24802223)))) (.spT (.spC (.spT (.spC (.spT (.lf 9521318 9521318) (.lf 10099996 11416094)) (.spT (.lf 9507603 9507603) (.lf 10085245 11396425))) (.lf 15819950 15819950)) (.spT (.spC (.spT (.lf 9493942 9493942) (.lf 10080251 11387142)) (.spT (.lf 9480335 9480335) (.lf 10060620 11367512))) (.lf 15796706 15796706))) (.spC (.spT (.lf 20864347 20864347) (.lf 21881900 24792189)) (.spT (.lf 20844365 20844365) (.lf 21860563 24760182)))))) = true) ∧
    (evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9466782 9466782) (.lf 10050227 11356264)) (.spT (.lf 9453283 9453283) (.lf 10040407 11341535))) (.lf 15773671 15773671)) (.spT (.spC (.spT (.lf 9439837 9439837) (.lf 10026038 11326389)) (.spT (.lf 9426445 9426445) (.lf 10021150 11316613))) (.lf 15750842 15750842))) (.spC (.spT (.lf 20824587 20824587) (.lf 21852608 24750008)) (.spT (.lf 20805008 20805008) (.lf 21831257 24728658)))) (.spT (.spC (.spT (.spC (.spT (.lf 9413104 9413104) (.lf 10006492 11299245)) (.spT (.lf 9399816 9399816) (.lf 9991848 11284601))) (.lf 15728217 15728217)) (.spT (.spC (.spT (.lf 9386580 9386580) (.lf 9982100 11273006)) (.spT (.lf 9373396 9373396) (.lf 9972352 11258384))) (.lf 15705794 15705794))) (.spC (.spT (.lf 20785628 20785628) (.lf 21809984 24703215)) (.spT (.lf 20766444 20766444) (.lf 21809984 24692555))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9360263 9360263) (.lf 9952889 11243554)) (.spT (.lf 9347182 9347182) (.lf 9948024 11228961))) (.lf 15683570 15683570)) (.spT (.spC (.spT (.lf 9334151 9334151) (.lf 9928602 11213705)) (.spT (.lf 9321170 9321170) (.lf 9918887 11203990))) (.lf 15661543 15661543))) (.spC (.spT (.lf 20747454 20747454) (.lf 21780689 24661069)) (.spT (.lf 20728654 20728654) (.lf 21770028 24639746)))) (.spT (.spC (.spT (.spC (.spT (.lf 9308240 9308240) (.lf 9908878 11188936)) (.spT (.lf 9295360 9295360) (.lf 9899201 11174421))) (.lf 15639710 15639710)) (.spT (.spC (.spT (.lf 9282530 9282530) (.lf 9889618 11160607)) (.spT (.lf 9269748 9269748) (.lf 9879960 11150949))) (.lf 15618070 15618070))) (.spC (.spT (.lf 20710044 20710044) (.lf 21759471 24627937)) (.spT (.lf 20691620 20691620) (.lf 21748831 24606656)))))) = true) ∧
    (evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 37478157 37478157) (.lf 38926745 45106888)) (.spT (.lf 37326291 37326291) (.lf 38812813 44954978))) (.spC (.spT (.lf 37179886 37179886) (.lf 38699546 44803808)) (.spT (.lf 37038692 37038692) (.lf 38586279 44633908)))) (.spC (.spC (.spT (.lf 36902475 36902475) (.lf 38473229 44502273)) (.spT (.lf 36771013 36771013) (.lf 38360625 44352133))) (.spC (.spT (.lf 36644099 36644099) (.lf 38267390 44221455)) (.spT (.lf 36521537 36521537) (.lf 38174055 44090786))))) (.spC (.spC (.spC (.spT (.lf 36403142 36403142) (.lf 38063500 43961368)) (.spT (.lf 36288738 36288738) (.lf 37989230 43831395))) (.spC (.spT (.lf 36178160 36178160) (.lf 37896483 43720135)) (.spT (.lf 36071252 36071252) (.lf 37822574 43609272)))) (.spC (.spC (.spT (.lf 35967866 35967866) (.lf 37729935 43497975)) (.spT (.lf 35867862 35867862) (.lf 37656316 43369141))) (.spC (.spT (.lf 35771105 35771105) (.lf 37582840 43277332)) (.spT (.lf 35677471 35677471) (.lf 37509507 43185667)))))) (.spC (.spC (.spC (.spC (.spT (.lf 35586838 35586838) (.lf 37439267 43080628)) (.spT (.lf 35499094 35499094) (.lf 37366214 43007576))) (.spC (.spT (.lf 35414129 35414129) (.lf 37293305 42879984)) (.spT (.lf 35331842 35331842) (.lf 37238729 42807216)))) (.spC (.spC (.spT (.lf 35252133 35252133) (.lf 37184180 42734493)) (.spT (.lf 35174909 35174909) (.lf 37111660 42643844))) (.spC (.spT (.lf 35100082 35100082) (.lf 37057342 42571395)) (.spT (.lf 35027566 35027566) (.lf 37021153 42499018))))) (.spC (.spC (.spC (.spT (.lf 34957280 34957280) (.lf 36949405 42409323)) (.spT (.lf 34889148 34889148) (.lf 36913340 42355225))) (.spC (.spT (.lf 34823095 34823095) (.lf 36859285 42283128)) (.spT (.lf 34759051 34759051) (.lf 36805318 42211173)))) (.spC (.spC (.spT (.lf 34696948 34696948) (.lf 36769515 42139374)) (.spT (.lf 34636721 34636721) (.lf 36733625 42085539))) (.spC (.spT (.lf 34578310 34578310) (.lf 36679834 42013837)) (.spT (.lf 34521655 34521655) (.lf 36644031 41960133))))))) = true) :=
  ⟨c4_B2a_sub_36, c4_B2a_sub_37, c4_B2a_sub_38⟩

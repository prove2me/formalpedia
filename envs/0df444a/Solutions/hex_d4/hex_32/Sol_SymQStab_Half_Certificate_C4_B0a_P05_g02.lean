-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P05_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:11:41.237672+00:00
-- url     : https://prove2.me/submissions/8d6414fa-c648-4036-bbd7-49bb8e55539e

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
import Definitions.hex_be.hex_ca.Def_YuHalf_Cert_Data_C4_B0a_Base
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

private theorem c4_B0a_sub_86_p0 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 32960235 32960235) (.lf 35523945 35763508)) (.spT (.lf 32951149 32951149) (.lf 35523945 35763508))) (.lf 46394888 46394888)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_86_p1 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 32942287 32942287) (.lf 35506599 35746162)) (.spT (.lf 32933647 32933647) (.lf 35506599 35746162))) (.lf 46401586 46401586)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_86_p2 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 32925225 32925225) (.lf 35501348 35728828)) (.spT (.lf 32917018 32917018) (.lf 35501348 35728828))) (.lf 46409079 46409079)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_86_p3 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 32909023 32909023) (.lf 35501340 35728856)) (.spT (.lf 32901238 32901238) (.lf 35484022 35711538))) (.lf 46417346 46417346)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_86_p4 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 32893659 32893659) (.lf 35484022 35711548)) (.spT (.lf 32886284 32886284) (.lf 35484022 35711548))) (.lf 46426365 46426365)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_86_p5 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 32879111 32879111) (.lf 35466696 35708890)) (.spT (.lf 32872136 32872136) (.lf 35466696 35708890))) (.lf 46436115 46436115)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_86_p6 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 32865357 32865357) (.lf 35461422 35691601)) (.spT (.lf 32858772 32858772) (.lf 35461422 35691601))) (.lf 46446577 46446577)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_86_p7 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 32852378 32852378) (.lf 35461422 35691601)) (.spT (.lf 32846172 32846172) (.lf 35461422 35691601))) (.lf 46457731 46457731)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_86_p8 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 32840152 32840152) (.lf 35444124 35686299)) (.spT (.lf 32834316 32834316) (.lf 35444124 35686299))) (.lf 46469559 46469559)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_86_p9 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 32828661 32828661) (.lf 35444124 35683648)) (.spT (.lf 32823185 32823185) (.lf 35444124 35683648))) (.lf 46482043 46482043)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_86_p10 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 32817886 32817886) (.lf 35426817 35666342)) (.spT (.lf 32812761 32812761) (.lf 35426817 35666342))) (.lf 46495165 46495165)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_86_p11 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 32807809 32807809) (.lf 35433391 35663652)) (.spT (.lf 32803026 32803026) (.lf 35433391 35663652))) (.lf 46508909 46508909)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_86_p12 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 32798412 32798412) (.lf 35426809 35666333)) (.spT (.lf 32793964 32793964) (.lf 35426809 35666333))) (.lf 46523259 46523259)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_86_p13 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 32789680 32789680) (.lf 35416115 35649057)) (.spT (.lf 32785557 32785557) (.lf 35416115 35649057))) (.lf 46538199 46538199)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_86_p14 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 32781595 32781595) (.lf 35416115 35649057)) (.spT (.lf 32777790 32777790) (.lf 35416115 35649057))) (.lf 46553714 46553714)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_86_p15 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 32774141 32774141) (.lf 35416115 35649057)) (.spT (.lf 32770647 32770647) (.lf 35416115 35649057))) (.lf 46569789 46569789)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_86 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 32960235 32960235) (.lf 35523945 35763508)) (.spT (.lf 32951149 32951149) (.lf 35523945 35763508))) (.lf 46394888 46394888)) (.spT (.spC (.spT (.lf 32942287 32942287) (.lf 35506599 35746162)) (.spT (.lf 32933647 32933647) (.lf 35506599 35746162))) (.lf 46401586 46401586))) (.spC (.spT (.spC (.spT (.lf 32925225 32925225) (.lf 35501348 35728828)) (.spT (.lf 32917018 32917018) (.lf 35501348 35728828))) (.lf 46409079 46409079)) (.spT (.spC (.spT (.lf 32909023 32909023) (.lf 35501340 35728856)) (.spT (.lf 32901238 32901238) (.lf 35484022 35711538))) (.lf 46417346 46417346)))) (.spC (.spC (.spT (.spC (.spT (.lf 32893659 32893659) (.lf 35484022 35711548)) (.spT (.lf 32886284 32886284) (.lf 35484022 35711548))) (.lf 46426365 46426365)) (.spT (.spC (.spT (.lf 32879111 32879111) (.lf 35466696 35708890)) (.spT (.lf 32872136 32872136) (.lf 35466696 35708890))) (.lf 46436115 46436115))) (.spC (.spT (.spC (.spT (.lf 32865357 32865357) (.lf 35461422 35691601)) (.spT (.lf 32858772 32858772) (.lf 35461422 35691601))) (.lf 46446577 46446577)) (.spT (.spC (.spT (.lf 32852378 32852378) (.lf 35461422 35691601)) (.spT (.lf 32846172 32846172) (.lf 35461422 35691601))) (.lf 46457731 46457731))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 32840152 32840152) (.lf 35444124 35686299)) (.spT (.lf 32834316 32834316) (.lf 35444124 35686299))) (.lf 46469559 46469559)) (.spT (.spC (.spT (.lf 32828661 32828661) (.lf 35444124 35683648)) (.spT (.lf 32823185 32823185) (.lf 35444124 35683648))) (.lf 46482043 46482043))) (.spC (.spT (.spC (.spT (.lf 32817886 32817886) (.lf 35426817 35666342)) (.spT (.lf 32812761 32812761) (.lf 35426817 35666342))) (.lf 46495165 46495165)) (.spT (.spC (.spT (.lf 32807809 32807809) (.lf 35433391 35663652)) (.spT (.lf 32803026 32803026) (.lf 35433391 35663652))) (.lf 46508909 46508909)))) (.spC (.spC (.spT (.spC (.spT (.lf 32798412 32798412) (.lf 35426809 35666333)) (.spT (.lf 32793964 32793964) (.lf 35426809 35666333))) (.lf 46523259 46523259)) (.spT (.spC (.spT (.lf 32789680 32789680) (.lf 35416115 35649057)) (.spT (.lf 32785557 32785557) (.lf 35416115 35649057))) (.lf 46538199 46538199))) (.spC (.spT (.spC (.spT (.lf 32781595 32781595) (.lf 35416115 35649057)) (.spT (.lf 32777790 32777790) (.lf 35416115 35649057))) (.lf 46553714 46553714)) (.spT (.spC (.spT (.lf 32774141 32774141) (.lf 35416115 35649057)) (.spT (.lf 32770647 32770647) (.lf 35416115 35649057))) (.lf 46569789 46569789)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩) (by decide +kernel) c4_B0a_sub_86_p0 c4_B0a_sub_86_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩) (by decide +kernel) c4_B0a_sub_86_p2 c4_B0a_sub_86_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩) (by decide +kernel) c4_B0a_sub_86_p4 c4_B0a_sub_86_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩) (by decide +kernel) c4_B0a_sub_86_p6 c4_B0a_sub_86_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩) (by decide +kernel) c4_B0a_sub_86_p8 c4_B0a_sub_86_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩) (by decide +kernel) c4_B0a_sub_86_p10 c4_B0a_sub_86_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩) (by decide +kernel) c4_B0a_sub_86_p12 c4_B0a_sub_86_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩) (by decide +kernel) c4_B0a_sub_86_p14 c4_B0a_sub_86_p15))))

private theorem c4_B0a_sub_87_p0 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210219667433381541281013956608, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57510819 57510819) (.lf 61957713 62769229)) (.spT (.lf 57444499 57444499) (.lf 61897148 62708664))) (.lf 81772917 81772917)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_87_p1 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210219667433381541281013956608, 0, true⟩ ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57382537 57382537) (.lf 61848382 62659952)) (.spT (.lf 57324727 57324727) (.lf 61818183 62599553))) (.lf 81771777 81771777)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_87_p2 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423210374409938292213815376347136, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57270879 57270879) (.lf 61769032 62580655)) (.spT (.lf 57220811 57220811) (.lf 61738916 62520422))) (.lf 81785210 81785210)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_87_p3 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210374409938292213815376347136, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57174352 57174352) (.lf 61708770 62490412)) (.spT (.lf 57131343 57131343) (.lf 61678668 62460311))) (.lf 81811846 81811846)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_87_p4 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210529152443202886349738737664, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57091631 57091631) (.lf 61648566 62430226)) (.spT (.lf 57055073 57055073) (.lf 61618464 62400124))) (.lf 81850471 81850471)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_87_p5 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210529152443202886349738737664, 0, true⟩ ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57021535 57021535) (.lf 61618435 62395206)) (.spT (.lf 56990888 56990888) (.lf 61618435 62365089))) (.lf 81900007 81900007)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_87_p6 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423210683894948113558884101128192, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56963012 56963012) (.lf 61569187 62345872)) (.spT (.lf 56937791 56937791) (.lf 61569187 62315824))) (.lf 81959495 81959495)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_87_p7 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210683894948113558884101128192, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56915119 56915119) (.lf 61569187 62315688)) (.spT (.lf 56894890 56894890) (.lf 61539123 62285624))) (.lf 82028077 82028077)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_87_p8 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56877009 56877009) (.lf 61549290 62310405)) (.spT (.lf 56861382 56861382) (.lf 61549290 62280395))) (.lf 82104984 82104984)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_87_p9 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩ ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56847921 56847921) (.lf 61549319 62260646)) (.spT (.lf 56836543 56836543) (.lf 61549319 62260646))) (.lf 82189528 82189528)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_87_p10 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56827167 56827167) (.lf 61549363 62295490)) (.spT (.lf 56819719 56819719) (.lf 61549363 62295490))) (.lf 82281086 82281086)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_87_p11 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56814126 56814126) (.lf 61549363 62290314)) (.spT (.lf 56810318 56810318) (.lf 61549363 62290314))) (.lf 82379100 82379100)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_87_p12 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56808232 56808232) (.lf 61579329 62320035)) (.spT (.lf 56807804 56807804) (.lf 61579329 62320035))) (.lf 82483062 82483062)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_87_p13 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩ ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56808975 56808975) (.lf 61609367 62319703)) (.spT (.lf 56811687 56811687) (.lf 61639494 62349830))) (.lf 82592514 82592514)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_87_p14 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56815887 56815887) (.lf 61639406 62349467)) (.spT (.lf 56821523 56821523) (.lf 61639406 62379624))) (.lf 82707039 82707039)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_87_p15 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56828544 56828544) (.lf 61659565 62369352)) (.spT (.lf 56836904 56836904) (.lf 61659565 62399401))) (.lf 82826258 82826258)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_87 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 57510819 57510819) (.lf 61957713 62769229)) (.spT (.lf 57444499 57444499) (.lf 61897148 62708664))) (.lf 81772917 81772917)) (.spT (.spC (.spT (.lf 57382537 57382537) (.lf 61848382 62659952)) (.spT (.lf 57324727 57324727) (.lf 61818183 62599553))) (.lf 81771777 81771777))) (.spC (.spT (.spC (.spT (.lf 57270879 57270879) (.lf 61769032 62580655)) (.spT (.lf 57220811 57220811) (.lf 61738916 62520422))) (.lf 81785210 81785210)) (.spT (.spC (.spT (.lf 57174352 57174352) (.lf 61708770 62490412)) (.spT (.lf 57131343 57131343) (.lf 61678668 62460311))) (.lf 81811846 81811846)))) (.spC (.spC (.spT (.spC (.spT (.lf 57091631 57091631) (.lf 61648566 62430226)) (.spT (.lf 57055073 57055073) (.lf 61618464 62400124))) (.lf 81850471 81850471)) (.spT (.spC (.spT (.lf 57021535 57021535) (.lf 61618435 62395206)) (.spT (.lf 56990888 56990888) (.lf 61618435 62365089))) (.lf 81900007 81900007))) (.spC (.spT (.spC (.spT (.lf 56963012 56963012) (.lf 61569187 62345872)) (.spT (.lf 56937791 56937791) (.lf 61569187 62315824))) (.lf 81959495 81959495)) (.spT (.spC (.spT (.lf 56915119 56915119) (.lf 61569187 62315688)) (.spT (.lf 56894890 56894890) (.lf 61539123 62285624))) (.lf 82028077 82028077))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 56877009 56877009) (.lf 61549290 62310405)) (.spT (.lf 56861382 56861382) (.lf 61549290 62280395))) (.lf 82104984 82104984)) (.spT (.spC (.spT (.lf 56847921 56847921) (.lf 61549319 62260646)) (.spT (.lf 56836543 56836543) (.lf 61549319 62260646))) (.lf 82189528 82189528))) (.spC (.spT (.spC (.spT (.lf 56827167 56827167) (.lf 61549363 62295490)) (.spT (.lf 56819719 56819719) (.lf 61549363 62295490))) (.lf 82281086 82281086)) (.spT (.spC (.spT (.lf 56814126 56814126) (.lf 61549363 62290314)) (.spT (.lf 56810318 56810318) (.lf 61549363 62290314))) (.lf 82379100 82379100)))) (.spC (.spC (.spT (.spC (.spT (.lf 56808232 56808232) (.lf 61579329 62320035)) (.spT (.lf 56807804 56807804) (.lf 61579329 62320035))) (.lf 82483062 82483062)) (.spT (.spC (.spT (.lf 56808975 56808975) (.lf 61609367 62319703)) (.spT (.lf 56811687 56811687) (.lf 61639494 62349830))) (.lf 82592514 82592514))) (.spC (.spT (.spC (.spT (.lf 56815887 56815887) (.lf 61639406 62349467)) (.spT (.lf 56821523 56821523) (.lf 61639406 62379624))) (.lf 82707039 82707039)) (.spT (.spC (.spT (.lf 56828544 56828544) (.lf 61659565 62369352)) (.spT (.lf 56836904 56836904) (.lf 61659565 62399401))) (.lf 82826258 82826258)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210219667433381541281013956608, 0, true⟩) (by decide +kernel) c4_B0a_sub_87_p0 c4_B0a_sub_87_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210374409938292213815376347136, 0, true⟩) (by decide +kernel) c4_B0a_sub_87_p2 c4_B0a_sub_87_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210529152443202886349738737664, 0, true⟩) (by decide +kernel) c4_B0a_sub_87_p4 c4_B0a_sub_87_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210683894948113558884101128192, 0, true⟩) (by decide +kernel) c4_B0a_sub_87_p6 c4_B0a_sub_87_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩) (by decide +kernel) c4_B0a_sub_87_p8 c4_B0a_sub_87_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩) (by decide +kernel) c4_B0a_sub_87_p10 c4_B0a_sub_87_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩) (by decide +kernel) c4_B0a_sub_87_p12 c4_B0a_sub_87_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩) (by decide +kernel) c4_B0a_sub_87_p14 c4_B0a_sub_87_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 32960235 32960235) (.lf 35523945 35763508)) (.spT (.lf 32951149 32951149) (.lf 35523945 35763508))) (.lf 46394888 46394888)) (.spT (.spC (.spT (.lf 32942287 32942287) (.lf 35506599 35746162)) (.spT (.lf 32933647 32933647) (.lf 35506599 35746162))) (.lf 46401586 46401586))) (.spC (.spT (.spC (.spT (.lf 32925225 32925225) (.lf 35501348 35728828)) (.spT (.lf 32917018 32917018) (.lf 35501348 35728828))) (.lf 46409079 46409079)) (.spT (.spC (.spT (.lf 32909023 32909023) (.lf 35501340 35728856)) (.spT (.lf 32901238 32901238) (.lf 35484022 35711538))) (.lf 46417346 46417346)))) (.spC (.spC (.spT (.spC (.spT (.lf 32893659 32893659) (.lf 35484022 35711548)) (.spT (.lf 32886284 32886284) (.lf 35484022 35711548))) (.lf 46426365 46426365)) (.spT (.spC (.spT (.lf 32879111 32879111) (.lf 35466696 35708890)) (.spT (.lf 32872136 32872136) (.lf 35466696 35708890))) (.lf 46436115 46436115))) (.spC (.spT (.spC (.spT (.lf 32865357 32865357) (.lf 35461422 35691601)) (.spT (.lf 32858772 32858772) (.lf 35461422 35691601))) (.lf 46446577 46446577)) (.spT (.spC (.spT (.lf 32852378 32852378) (.lf 35461422 35691601)) (.spT (.lf 32846172 32846172) (.lf 35461422 35691601))) (.lf 46457731 46457731))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 32840152 32840152) (.lf 35444124 35686299)) (.spT (.lf 32834316 32834316) (.lf 35444124 35686299))) (.lf 46469559 46469559)) (.spT (.spC (.spT (.lf 32828661 32828661) (.lf 35444124 35683648)) (.spT (.lf 32823185 32823185) (.lf 35444124 35683648))) (.lf 46482043 46482043))) (.spC (.spT (.spC (.spT (.lf 32817886 32817886) (.lf 35426817 35666342)) (.spT (.lf 32812761 32812761) (.lf 35426817 35666342))) (.lf 46495165 46495165)) (.spT (.spC (.spT (.lf 32807809 32807809) (.lf 35433391 35663652)) (.spT (.lf 32803026 32803026) (.lf 35433391 35663652))) (.lf 46508909 46508909)))) (.spC (.spC (.spT (.spC (.spT (.lf 32798412 32798412) (.lf 35426809 35666333)) (.spT (.lf 32793964 32793964) (.lf 35426809 35666333))) (.lf 46523259 46523259)) (.spT (.spC (.spT (.lf 32789680 32789680) (.lf 35416115 35649057)) (.spT (.lf 32785557 32785557) (.lf 35416115 35649057))) (.lf 46538199 46538199))) (.spC (.spT (.spC (.spT (.lf 32781595 32781595) (.lf 35416115 35649057)) (.spT (.lf 32777790 32777790) (.lf 35416115 35649057))) (.lf 46553714 46553714)) (.spT (.spC (.spT (.lf 32774141 32774141) (.lf 35416115 35649057)) (.spT (.lf 32770647 32770647) (.lf 35416115 35649057))) (.lf 46569789 46569789)))))) = true) ∧
    (evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 57510819 57510819) (.lf 61957713 62769229)) (.spT (.lf 57444499 57444499) (.lf 61897148 62708664))) (.lf 81772917 81772917)) (.spT (.spC (.spT (.lf 57382537 57382537) (.lf 61848382 62659952)) (.spT (.lf 57324727 57324727) (.lf 61818183 62599553))) (.lf 81771777 81771777))) (.spC (.spT (.spC (.spT (.lf 57270879 57270879) (.lf 61769032 62580655)) (.spT (.lf 57220811 57220811) (.lf 61738916 62520422))) (.lf 81785210 81785210)) (.spT (.spC (.spT (.lf 57174352 57174352) (.lf 61708770 62490412)) (.spT (.lf 57131343 57131343) (.lf 61678668 62460311))) (.lf 81811846 81811846)))) (.spC (.spC (.spT (.spC (.spT (.lf 57091631 57091631) (.lf 61648566 62430226)) (.spT (.lf 57055073 57055073) (.lf 61618464 62400124))) (.lf 81850471 81850471)) (.spT (.spC (.spT (.lf 57021535 57021535) (.lf 61618435 62395206)) (.spT (.lf 56990888 56990888) (.lf 61618435 62365089))) (.lf 81900007 81900007))) (.spC (.spT (.spC (.spT (.lf 56963012 56963012) (.lf 61569187 62345872)) (.spT (.lf 56937791 56937791) (.lf 61569187 62315824))) (.lf 81959495 81959495)) (.spT (.spC (.spT (.lf 56915119 56915119) (.lf 61569187 62315688)) (.spT (.lf 56894890 56894890) (.lf 61539123 62285624))) (.lf 82028077 82028077))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 56877009 56877009) (.lf 61549290 62310405)) (.spT (.lf 56861382 56861382) (.lf 61549290 62280395))) (.lf 82104984 82104984)) (.spT (.spC (.spT (.lf 56847921 56847921) (.lf 61549319 62260646)) (.spT (.lf 56836543 56836543) (.lf 61549319 62260646))) (.lf 82189528 82189528))) (.spC (.spT (.spC (.spT (.lf 56827167 56827167) (.lf 61549363 62295490)) (.spT (.lf 56819719 56819719) (.lf 61549363 62295490))) (.lf 82281086 82281086)) (.spT (.spC (.spT (.lf 56814126 56814126) (.lf 61549363 62290314)) (.spT (.lf 56810318 56810318) (.lf 61549363 62290314))) (.lf 82379100 82379100)))) (.spC (.spC (.spT (.spC (.spT (.lf 56808232 56808232) (.lf 61579329 62320035)) (.spT (.lf 56807804 56807804) (.lf 61579329 62320035))) (.lf 82483062 82483062)) (.spT (.spC (.spT (.lf 56808975 56808975) (.lf 61609367 62319703)) (.spT (.lf 56811687 56811687) (.lf 61639494 62349830))) (.lf 82592514 82592514))) (.spC (.spT (.spC (.spT (.lf 56815887 56815887) (.lf 61639406 62349467)) (.spT (.lf 56821523 56821523) (.lf 61639406 62379624))) (.lf 82707039 82707039)) (.spT (.spC (.spT (.lf 56828544 56828544) (.lf 61659565 62369352)) (.spT (.lf 56836904 56836904) (.lf 61659565 62399401))) (.lf 82826258 82826258)))))) = true) :=
  ⟨c4_B0a_sub_86, c4_B0a_sub_87⟩
